#!/usr/bin/env python3
"""Primitive genus-two τ₁ at the ordered fixed-point projectors.

Sage localizes the equivariant point class e_i δ_i. Division by the
tangent Euler class e_i gives the projector δ_i in QQ(x,y). This checks
the scalar moment. Identifying the CohFT classes and the geometric
normalization of the R-matrix requires further comparisons.
"""

import argparse
from functools import cache
import importlib.metadata
import json
from math import prod
import os
from pathlib import Path
import sys
import tempfile

from check_gkm_inputs import RationalFunction as RF, check_report, integer, require
from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, producer_source, target_specifications
from gkm_novikov_action import same
import gkm_semisimple_action as jet
from gkm_stable_locus_class import encode
from gkm_stable_locus_factors import wall_factors


KIND = "gkm_localization.primitive_cubic_moment"


def _frames():
    raw = jet.INPUT.read_bytes()
    bundle = jet.decode(raw)
    check_report(bundle)
    meta = {"schema_version": 1, "kind": KIND, "proof_status": "candidate_data",
            "source": bundle["source"], "input_sha256": jet.sha(raw),
            "environment": bundle["environment"], "online_lookup": False, "cache_ephemeral": True,
            "insertion": "fixed_point_class_divided_by_tangent_euler"}
    return bundle["targets"], meta


def _directions(frame):
    rank = len(frame["energy_weights"])
    return [[int(j == d) for j in range(rank)] for d in range(rank)]


def _query(frame, beta, i):
    return {"target": frame["target"], "class": beta, "genus": 2, "powers": [1],
            "projector": i, "point": frame["points"][i]}


def _expected(frame, beta, i):
    """Compute the three genus allocations independently of producer values.

    Let w be the tangent at the marked end. With Euler normalization
    the unmarked one-flag integrals are −1/24 and 1/(1152 w) in genera
    one and two (GenusTwoClassicalAncestors.weight summed over the flag).
    The dilaton factors are 1 and 3. A marked rational tip contributes
    −w and an unmarked opposite tip also contributes −w.
    """
    for edge, wall in enumerate(frame["edges"]):
        ends = (wall["source"], wall["target"])
        if wall["class"] != beta or i not in ends:
            continue
        request = {"vertices": [{"image": p} for p in ends], "edges": [[0, 1, 1]]}
        (_, _, moving), = wall_factors(request, frame)
        for genus, mass in enumerate((1, 2, -3)):
            yield edge, genus, moving * mass / 1152


def _validate_case(case, frame, beta, i):
    query = _query(frame, beta, i)
    require(isinstance(case, dict) and set(case) == {*query, "euler", "point_integral", "equivariant", "loci"}
            and same({k: case[k] for k in query}, query), "Changed primitive projector request")
    euler = RF.from_json(case["euler"])
    require(euler != 0 and euler == RF.from_json(frame["euler"][i]), "Wrong signed tangent Euler class")
    expected = list(_expected(frame, beta, i))
    loci = case["loci"]
    require(isinstance(loci, list) and len(loci) == len(expected), "Missing or repeated projector locus")
    total = RF.constant(0)
    for row, (edge, genus, value) in zip(loci, expected):
        require(isinstance(row, dict) and set(row) == {"edge", "marked_genus", "equivariant"}
                and (integer(row["edge"]), integer(row["marked_genus"])) == (edge, genus),
                "Changed wall or marked genus")
        term = RF.from_json(row["equivariant"])
        require(term == value, "Wrong signed projector contribution")
        total += term
    require(total == 0 and RF.from_json(case["equivariant"]) == total
            and RF.from_json(case["point_integral"]) == euler * total, "Wrong fixed-point integral")


def validate(raw):
    """Verify full ordered coverage, character fractions and every signed wall contribution offline."""
    data = jet.decode(raw)
    frames, meta = _frames()
    require(isinstance(data, dict) and set(data) == {*meta, "cases"}
            and same({k: data[k] for k in meta}, meta), "Changed moment schema or provenance")
    requests = [(f, b, i) for f in frames for b in _directions(f) for i in range(len(f["points"]))]
    cases = data["cases"]
    require(isinstance(cases, list) and len(cases) == len(requests), "Incomplete primitive projector frame")
    for case, request in zip(cases, requests):
        _validate_case(case, *request)
    return data


def _native(producer, frames):
    from sage.all import Fan, LaurentPolynomialRing, PolynomialRing, QQ, ZZ, vector
    from sage.version import version
    from admcycles.admcycles import set_online_lookup, set_online_lookup_default

    require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
            "Changed Sage or admcycles version")
    set_online_lookup(False)
    set_online_lookup_default(False)
    sys.path.insert(0, str(producer))
    try:
        import gkm_localization
        from gkm_localization import StableMapsGKM, toric_target_from_fan
    finally:
        sys.path.pop(0)
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()

    def fraction(value):
        result = encode(field, value)
        return {**result, "denominator_nonzero_term": result["denominator"][0]}

    specs = {s["id"]: s for s in target_specifications()}
    for frame in frames:
        spec = specs[frame["target"]]
        target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                      curve_basis=spec["curves"], name=spec["id"])
        points = sorted(target.fixed_points())
        require(points == list(map(tuple, frame["points"])), "Changed fixed-point indexing")
        walls = {frozenset((e["source"], e["target"])): k for k, e in enumerate(frame["edges"])}
        maps = StableMapsGKM(target)
        for beta in _directions(frame):
            degree = vector(ZZ, beta)
            loci = [[] for _ in points]
            for locus in maps.fixed_loci(2, 1, degree):
                edge, = locus.edges()
                require(locus.edge_degree(edge) == 1 and locus.degree() == degree and locus.genus() == 2
                        and locus.marked_points() == 1 and locus.automorphism_group_size() == 1,
                        "Unexpected primitive cover")
                ends = locus.edge_vertices(edge)
                (mark,) = (v for v in ends if 1 in locus.marked_points(v))
                wall = walls[frozenset(points.index(locus.image(v)) for v in ends)]
                i = points.index(locus.marked_point_image(1))
                loci[i].append((wall, int(locus.genus(mark)), locus))
            for i, point in enumerate(points):
                euler = prod(target.tangent_space_cohom(point))
                state = target.cohomology_class({p: euler if p == point else ring.zero() for p in points})
                integral = field(maps.integrate(2, 1, degree, [(1, state)]))
                rows = [{"edge": wall, "marked_genus": genus,
                         "equivariant": fraction(field(locus.localization_contribution([(1, state)])) / field(euler))}
                        for wall, genus, locus in sorted(loci[i], key=lambda entry: entry[:2])]
                yield {**_query(frame, beta, i), "euler": fraction(euler), "point_integral": fraction(integral),
                       "equivariant": fraction(integral / field(euler)), "loci": rows}


@cache
def _workspace():
    # Sage resolves cache paths at its first import, including on repeated exports.
    return tempfile.TemporaryDirectory(prefix="gkm-cubic-moment-")


def export(producer):
    """Generate and cross-check the exact native projector moments."""
    checkout, pin = producer_source(Path(producer))
    frames, meta = _frames()
    require(same(pin, meta["source"]), "Frame differs from the native source pin")
    tmp = Path(_workspace().name)
    keys = ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")
    old = {k: os.environ.get(k) for k in keys}
    try:
        for key in keys:
            (tmp / key).mkdir(exist_ok=True)
            os.environ[key] = str(tmp / key)
        (tmp / "DOT_SAGE" / "admcycles").mkdir(exist_ok=True)
        rows = list(_native(checkout, frames))
    finally:
        for key, value in old.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
    raw = (json.dumps({**meta, "cases": rows}, sort_keys=True, indent=2) + "\n").encode()
    validate(raw)
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("export", "check"):
        sub = commands.add_parser(command)
        sub.add_argument("report", type=Path)
        sub.add_argument("--producer", type=Path, required=command == "export")
    args = parser.parse_args()
    try:
        if args.command == "export":
            raw = export(args.producer)
            args.report.write_bytes(raw)
        else:
            raw = args.report.read_bytes()
            validate(raw)
            if args.producer:
                require(export(args.producer) == raw, "Native regeneration differs from held moments")
    except (ValueError, TypeError, KeyError, OSError) as exc:
        parser.error(str(exc))
    print(f"Checked primitive genus-two projector moments. SHA-256 {jet.sha(raw)}")


if __name__ == "__main__":
    main()
