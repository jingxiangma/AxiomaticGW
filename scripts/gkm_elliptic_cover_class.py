#!/usr/bin/env python3
"""Export the complete genus-one, one-marked class of a generator cover.

The elliptic endpoint carries the smoothing flag. If it also carries the old
mark, flag 2 is forgotten from Mbar(1,2). Otherwise the flag becomes mark 1
and the old descendant is evaluated on the moving tip. Coefficients multiply
1 and psi on Mbar(1,1). The geometric localization comparison remains external.
"""
import argparse
from functools import cache
import hashlib
import importlib.metadata
import os
from pathlib import Path
import sys
import tempfile

from check_gkm_inputs import require
from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, digest, producer_source, target_specifications
import gkm_locus_inventory as native
import gkm_locus_inventory_replay as inventory
from gkm_stable_locus_class import encode, field_value
from gkm_stable_locus_replay import read


SCHEMA = "gkm_localization.elliptic_cover_class"


def _pushforwards(power):
    """Check the complete basis reductions independently in the admcycles quotient."""
    from admcycles import TautologicalRing

    base = TautologicalRing(1, 1)
    line = base.psi(1)
    require(line.evaluate() == 1 / line.base_ring()(24), "Unexpected elliptic volume")
    table = {}
    for n, old in ((1, 0), (2, power)):
        ring = TautologicalRing(1, n)
        hodge = ring.lambdaclass(1)
        require((hodge**2).is_zero(), "Nonzero elliptic lambda square")
        table[n] = []
        for h in (0, 1):
            for k in range(n - old - h + 1):
                upstairs = ring.psi(1)**old * ring.psi(n)**k * hodge**h
                pushed = upstairs.forgetful_pushforward([2]) if n == 2 else upstairs
                # The pullback lambda alone has zero pushforward. Both psi
                # classes push to 1, and each surviving top monomial to psi.
                degree = old + h + k - (n - 1)
                constant = int(degree == 0 and h == 0)
                psi = int(degree == 1)
                expected = constant * base.fundamental_class() + psi * line
                require((pushed - expected).is_zero() and pushed.evaluate() == upstairs.evaluate(),
                        f"admcycles disagrees at arity {n}, old power {old}, lambda {h}, flag {k}")
                table[n].append((h, k, constant, psi))
    return table


def _row(field, locus, record, state, power, table):
    """Recover signed factors even when the submitted insertion kills the locus."""
    vertices = record["request"]["vertices"]
    require(record["request"]["edges"] == [[0, 1, 1]] and len(vertices) == 2
            and sorted(v["genus"] for v in vertices) == [0, 1], "Expected a single elliptic cover")
    elliptic = next(i for i, v in enumerate(vertices) if v["genus"] == 1)
    marked = next(i for i, v in enumerate(vertices) if v["marks"] == [1])
    arity = 2 if marked == elliptic else 1
    actual = locus._localization_factors([(power, state)])
    # A zero restriction or excess old degree makes the native evaluator
    # return early. Use a unit diagnostic to retrieve the remaining factors.
    diagnostic = locus._localization_factors()
    symmetry = int(locus.automorphism_group_size())
    require(symmetry == diagnostic["automorphism_denominator"] == 1, "Unexpected cover symmetry")
    source = {int(row["genus"]): row for row in diagnostic["source_vertices"]}
    weight, = map(field, source[1]["incident_edge_weights"])
    opposite, = map(field, source[0]["incident_edge_weights"])
    u, v = map(field, source[1]["target_weights"])
    r, s = map(field, source[0]["target_weights"])
    require(weight != 0 and opposite == -weight and weight in (u, v) and opposite in (r, s),
            "Wrong oriented wall characters")
    euler = u * v
    tangent_sum = u + v
    require(euler * r * s != 0 and field(diagnostic["tangent_normalization"]) == euler * r * s,
            "Wrong tangent normalization")
    moving = field(diagnostic["edge_contribution"])
    insertion = field(actual["insertion_factor"])
    require(insertion == field(state(locus.marked_point_image(1))), "Wrong marked restriction")
    # The rational Euler denominator cancels its normalization. At genus
    # one the remaining tangent numerator is uv - (u+v) lambda_1.
    tip = -weight if marked == elliptic else weight**power
    scale = moving * insertion * tip / symmetry
    constant = psi = field.zero()
    terms = []
    for h, k, c, p in table[arity]:
        value = scale * (euler if h == 0 else -tangent_sum) / weight**(k + 1)
        terms.append({"hodge": h, "flag": k, "coefficient": encode(field, value)})
        constant += c * value
        psi += p * value
    integral = field(actual["total"])
    require(psi / 24 == integral, "Stabilized class integral differs from native localization")
    values = {"weight": weight, "euler": euler, "tangent_sum": tangent_sum,
              "moving_edge": moving, "insertion": insertion,
              "constant": constant, "psi": psi, "native_integral": integral}
    return {"id": record["id"], "elliptic_vertex": elliptic, "marked_vertex": marked,
            "automorphism_denominator": symmetry, "terms": terms,
            **{key: encode(field, value) for key, value in values.items()}}, (constant, psi, integral)


def _export(query, data, producer, frame):
    from sage.all import Fan, LaurentPolynomialRing, PolynomialRing, QQ, ZZ, vector
    from sage.version import version
    from admcycles.admcycles import set_online_lookup

    require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
            "Review Sage/admcycles version")
    set_online_lookup(False)
    sys.path.insert(0, str(producer))
    try:
        import gkm_localization
        from gkm_localization import StableMapsGKM, toric_target_from_fan
    finally:
        sys.path.pop(0)
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")
    spec, = (s for s in target_specifications() if s["id"] == query["target"])
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=spec["id"])
    points = sorted(target.fixed_points())
    require(points == list(map(tuple, frame["points"])), "Changed native fixed-point indexing")
    (label, power), = query["insertions"]
    index = frame["basis"].index(label)
    state = target.cohomology_class({
        pt: ring(field_value(field, frame["basis_to_fixedpoint"][j][index])) for j, pt in enumerate(points)
    })
    # Independently reproduce the entire native enumeration, including zero
    # insertions and all ordered choices of elliptic and marked endpoints.
    beta = vector(ZZ, query["class"])
    by_id = {}
    for locus in StableMapsGKM(target).fixed_loci(1, 1, beta):
        require(locus.genus() == 1 and locus.marked_points() == 1 and locus.degree() == beta,
                "Wrong native genus, marking count or curve")
        vertices, edges = native.canonical_incidence(locus, points)
        key = digest({"target": query["target"], "vertices": vertices, "edges": edges})
        require(key not in by_id, "Duplicate native cover")
        by_id[key] = locus
    require(sorted(by_id) == [row["id"] for row in data["loci"]], "Native coverage differs from inventory")
    table = _pushforwards(power)
    rows = []
    totals = [field.zero()] * 3
    for record in data["loci"]:
        row, values = _row(field, by_id[record["id"]], record, state, power, table)
        rows.append(row)
        totals = [a + b for a, b in zip(totals, values)]
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "query": query, "source": data["source"], "sage": version, "admcycles": ADMCYCLES_VERSION,
            "frame_sha256": data["frame_sha256"],
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), "loci": rows,
            **{key: encode(field, value) for key, value in zip(("constant", "psi", "native_integral"), totals)}}


@cache
def _sage_workspace():
    # Sage and admcycles resolve their cache directories at first import.
    # Keep this private workspace alive for repeated calls in one process.
    return tempfile.TemporaryDirectory(prefix="gkm-elliptic-cover-")


def export(query, data, checkout):
    """Bind the class packet to the independently supplied query, inventory and producer."""
    frame = inventory.validate(query, data)
    require(query["genus"] == 1 and len(query["insertions"]) == 1 and sum(query["class"]) == 1,
            "Expected a one-marked elliptic generator class")
    producer, pin = producer_source(Path(checkout))
    require(inventory.equal(pin, data["source"]), "Native revision differs from the inventory")
    tmp = Path(_sage_workspace().name)
    keys = ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")
    old = {key: os.environ.get(key) for key in keys}
    try:
        for key in keys:
            (tmp / key).mkdir(exist_ok=True)
            os.environ[key] = str(tmp / key)
        (tmp / "DOT_SAGE" / "admcycles").mkdir(exist_ok=True)
        return _export(query, data, producer, frame)
    finally:
        for key, value in old.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", type=Path)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("--producer", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--check", action="store_true", help="Compare native recomputation with the held packet")
    args = parser.parse_args()
    try:
        packet = export(read(args.query.read_bytes()), read(args.inventory.read_bytes()), args.producer)
        native.record_json(args.output, packet, args.check)
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
