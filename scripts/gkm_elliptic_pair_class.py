#!/usr/bin/env python3
"""Export two labelled insertions on a primitive genus-one GKM cover.

The old marks at the elliptic vertex keep their original order. Its last
local marking is the smoothing flag. At the opposite end both marks form
a three-pointed bubble, one mark lies at a moving tip, or the tip is empty.
The recorded terms are upstairs Hodge and cotangent monomials. Their
integrals check the native numbers, leaving the geometric identification
with the virtual stabilization pushforward as a separate obligation.
"""

import argparse
from functools import cache
import hashlib
import importlib.metadata
from itertools import product
from math import prod
import os
from pathlib import Path
import sys

from export_gkm_inputs import ADMCYCLES_VERSION, SAGE_VERSION, digest, producer_source, require, target_specifications
from gkm_elliptic_cover_class import _sage_workspace
import gkm_locus_inventory as native
import gkm_locus_inventory_replay as inventory
from gkm_stable_locus_class import encode, field_value
from gkm_stable_locus_replay import read


SCHEMA = "gkm_localization.elliptic_pair_class"


@cache
def _profiles(old):
    """Evaluate each allowed elliptic monomial independently in admcycles."""
    from admcycles import StableGraph, TautologicalRing
    from gkm_localization.hodge_integral import hodge_integral

    n = len(old) + 1
    if sum(old) > n:
        return ()
    ring = TautologicalRing(1, n)
    hodge = ring.lambdaclass(1)
    require((hodge**2).is_zero(), "Nonzero elliptic lambda square")
    insertion = ring.fundamental_class()
    for i, power in enumerate(old, 1):
        insertion *= ring.psi(i)**power
    if n == 1:
        bubble = TautologicalRing(0, 3)
        require(bubble.fundamental_class().evaluate() == 1 and
                all(bubble.psi(i).is_zero() for i in (1, 2, 3)), "Unexpected three-point tail")
        graph = StableGraph([0, 1], [[1, 2, 3], [4]], [(3, 4)])
    profiles = []
    for h in (0, 1):
        for k in range(n - sum(old) - h + 1):
            upstairs = insertion * hodge**h * ring.psi(n)**k
            degree = upstairs.evaluate()
            if n == 1:
                pushed = graph.boundary_pushforward([bubble.fundamental_class(), upstairs])
            elif n == 3:
                pushed = upstairs.forgetful_pushforward([3])
            else:
                # Relabelling the flag as the moving mark preserves the integral.
                pushed = upstairs
            require(degree == pushed.evaluate(), "Elliptic stabilization changed the integral")
            native_degree = hodge_integral(1, [h, 0], [*old, k]) if sum(old) + h + k == n else 0
            require(degree == native_degree, f"Elliptic integral mismatch at {old}, lambda {h}, flag {k}")
            profiles.append((h, k, degree))
    return tuple(profiles)


def _row(field, locus, record, descendants):
    """Keep all assignments, including terms with zero insertion product."""
    request = record["request"]
    vertices = request["vertices"]
    require(request["edges"] == [[0, 1, 1]] and [v["genus"] for v in vertices] == [0, 1],
            "Expected one unramified cover from the rational to the elliptic vertex")
    marked = [int(i in vertices[1]["marks"]) for i in (1, 2)]
    old = tuple(descendants[i-1][0] for i in vertices[1]["marks"])
    rational = tuple(descendants[i-1][0] for i in vertices[0]["marks"])

    actual = locus._localization_factors(descendants)
    # The native calculation can stop at a zero insertion or excessive degree.
    # Unit insertions recover the same tangent and moving factors in those cases.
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
    euler, tangent_sum = u*v, u+v
    require(euler*r*s != 0 and field(diagnostic["tangent_normalization"]) == euler*r*s,
            "Wrong tangent normalization")
    insertion = prod(field(state(locus.marked_point_image(i))) for i, (_, state) in enumerate(descendants, 1))
    require(insertion == field(actual["insertion_factor"]), "Wrong ordered restriction product")
    moving = field(diagnostic["edge_contribution"])

    # Cancel the rational Euler denominator against the tangent normalization.
    # On the three-pointed bubble every positive cotangent power vanishes.
    if not rational:
        tip = opposite
    elif len(rational) == 1:
        tip = weight**rational[0]
    else:
        tip = 1 / opposite
    scale = moving * insertion * tip / symmetry
    profiles = () if len(rational) == 2 and any(rational) else _profiles(old)
    terms = []
    integral = field.zero()
    for h, k, degree in profiles:
        coefficient = scale * (euler if h == 0 else -tangent_sum) / weight**(k + 1)
        terms.append({"hodge": h, "flag": k, "coefficient": encode(field, coefficient)})
        integral += coefficient * degree
    require(integral == field(actual["total"]), f"Native integral mismatch at locus {record['id']}")
    values = {"weight": weight, "euler": euler, "tangent_sum": tangent_sum,
              "moving_edge": moving, "insertion": insertion, "native_integral": integral}
    return {"id": record["id"], "elliptic_vertex": 1, "marked_vertices": marked,
            "automorphism_denominator": symmetry, "terms": terms,
            **{key: encode(field, value) for key, value in values.items()}}, integral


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
    descendants = []
    for label, power in query["insertions"]:
        index = frame["basis"].index(label)
        state = target.cohomology_class({
            pt: ring(field_value(field, frame["basis_to_fixedpoint"][j][index])) for j, pt in enumerate(points)
        })
        descendants.append((power, state))

    beta = vector(ZZ, query["class"])
    maps = StableMapsGKM(target)
    by_id = {}
    for locus in maps.fixed_loci(1, 2, beta):
        require(locus.genus() == 1 and locus.marked_points() == 2 and locus.degree() == beta,
                "Wrong native genus, marking count or curve")
        vertices, edges = native.canonical_incidence(locus, points)
        key = digest({"target": query["target"], "vertices": vertices, "edges": edges})
        require(key not in by_id, "Duplicate native cover")
        by_id[key] = locus
    require(sorted(by_id) == [row["id"] for row in data["loci"]], "Native coverage differs from inventory")

    rows, addresses = [], []
    total = field.zero()
    for record in data["loci"]:
        row, value = _row(field, by_id[record["id"]], record, descendants)
        rational, elliptic = record["request"]["vertices"]
        addresses.append((rational["image"], elliptic["image"], tuple(row["marked_vertices"])))
        rows.append(row)
        total += value
    expected = sorted((i, j, marks) for wall in frame["edges"] if wall["class"] == query["class"]
                      for i, j in ((wall["source"], wall["target"]), (wall["target"], wall["source"]))
                      for marks in product((0, 1), repeat=2))
    require(sorted(addresses) == expected, "Missing oriented wall or ordered marking assignment")
    require(total == field(maps.integrate(1, 2, beta, descendants, orbit_sum=False)),
            "Total differs from native labelled integration")
    return {"schema_version": 1, "kind": SCHEMA, "proof_status": "candidate_data",
            "query": query, "source": data["source"], "sage": version, "admcycles": ADMCYCLES_VERSION,
            "frame_sha256": data["frame_sha256"],
            "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), "loci": rows,
            "native_integral": encode(field, total)}


def export(query, data, checkout):
    """Bind an ordered genus-one pair to a pinned native enumeration."""
    frame = inventory.validate(query, data)
    require(query["genus"] == 1 and len(query["insertions"]) == 2 and sum(query["class"]) == 1,
            "Expected a two-marked elliptic generator class")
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
    parser.add_argument("--check", action="store_true", help="Recompute and compare the paired class packet")
    args = parser.parse_args()
    try:
        packet = export(read(args.query.read_bytes()), read(args.inventory.read_bytes()), args.producer)
        native.record_json(args.output, packet, args.check)
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.exit(1, str(error) + "\n")


if __name__ == "__main__":
    main()
