"""Check the labelled elliptic pair packet against the audited fan without Sage."""

import hashlib
from itertools import product
from pathlib import Path

from check_gkm_inputs import RationalFunction as RF, character, integer, require
import gkm_elliptic_pair_class as exporter
import gkm_locus_inventory_replay as inventory
from gkm_semisimple_action import power
from gkm_stable_locus_factors import wall_factors
from gkm_stable_locus_replay import fraction


VALUES = ("native_integral",)
ROW_FIELDS = {"id", "elliptic_vertex", "marked_vertices", "automorphism_denominator",
              "weight", "euler", "tangent_sum", "moving_edge", "insertion", "terms", *VALUES}


def _moment(powers, h):
    """EllipticPairVolumes.moment in units of 1/24, including the smoothing flag."""
    n = len(powers)
    if h not in (0, 1) or sum(powers) + h != n:
        return 0
    return 2 if n == 3 and all(d + h < 3 for d in powers) else 1


def _row(frame, record, row):
    request = record["request"]
    vertices = request["vertices"]
    require(request["edges"] == [[0, 1, 1]] and [v["genus"] for v in vertices] == [0, 1],
            "Noncanonical elliptic single cover")
    # The inventory checked that both labels occur exactly once. Reconstruct
    # their ordered images even if a zero restriction kills the whole row.
    marked = [int(i in vertices[1]["marks"]) for i in (1, 2)]
    require(isinstance(row, dict) and set(row) == ROW_FIELDS and row["id"] == record["id"]
            and integer(row["elliptic_vertex"]) == 1 and integer(row["automorphism_denominator"]) == 1
            and isinstance(row["marked_vertices"], list) and list(map(integer, row["marked_vertices"])) == marked,
            "Changed elliptic pair locus, ordered markings or symmetry")

    p, q = vertices[1]["image"], vertices[0]["image"]
    (edge, _, moving), = wall_factors(request, frame)
    wall = frame["edges"][edge]
    w = character(wall["weight"]) * (1 if p == wall["source"] else -1)
    euler = RF.from_json(frame["euler"][p])
    tangent_sum = sum(map(character, frame["tangent_characters"][p]))
    insertion = RF.constant(1)
    old, rational = [], []
    for vertex, (label, exponent) in zip(marked, request["insertions"]):
        point = vertices[vertex]["image"]
        insertion *= RF.from_json(frame["basis_to_fixedpoint"][point][frame["basis"].index(label)])
        (old if vertex else rational).append(exponent)
    for key, value in (("weight", w), ("euler", euler), ("tangent_sum", tangent_sum),
                       ("moving_edge", moving), ("insertion", insertion)):
        require(fraction(row[key]) == value, f"Incorrect elliptic pair {key}")

    # Old cotangents on the elliptic component consume its dimension. A
    # split marking is instead evaluated against the moving character w.
    n = len(old) + 1
    profiles = [(h, k) for h in (0, 1) for k in range(n - sum(old) - h + 1)]
    if len(rational) == 2 and any(rational):
        # A stable three-pointed rational component has dimension zero.
        profiles = []
    terms = row["terms"]
    require(isinstance(terms, list) and len(terms) == len(profiles), "Incomplete elliptic pair monomial table")
    scale = moving * insertion
    if not rational:
        scale *= w * -1
    elif len(rational) == 2:
        scale = scale / (w * -1)
    elif profiles:
        scale *= power(w, rational[0])

    numerator = RF.constant(0)
    for term, (h, k) in zip(terms, profiles):
        require(isinstance(term, dict) and set(term) == {"hodge", "flag", "coefficient"}
                and (integer(term["hodge"]), integer(term["flag"])) == (h, k),
                "Changed elliptic pair Hodge or flag profile")
        coefficient = scale * (tangent_sum * -1 if h else euler) / power(w, k + 1)
        require(fraction(term["coefficient"]) == coefficient, "Incorrect elliptic pair smoothing coefficient")
        numerator += coefficient * _moment([*old, k], h)
    require(fraction(row["native_integral"]) == numerator / 24, "Incorrect elliptic pair locus integral")
    return p, q, tuple(marked)


def validate(query, data, packet):
    """Verify every distribution and upstairs monomial, then compare the integrated sum."""
    require(isinstance(data, dict), "Malformed elliptic pair inventory")
    frame = inventory.validate(query, data)
    require(query["genus"] == 1 and len(query["insertions"]) == 2 and sum(query["class"]) == 1,
            "Expected a two-marked elliptic generator class")
    shared = ("query", "source", "sage", "admcycles", "frame_sha256")
    require(isinstance(packet, dict) and set(packet) == {"schema_version", "kind", "proof_status",
            "exporter_sha256", "loci", *shared, *VALUES} and integer(packet["schema_version"]) == 1
            and packet["kind"] == exporter.SCHEMA and packet["proof_status"] == "candidate_data",
            "Unknown elliptic pair exchange")
    require(all(inventory.equal(packet[key], data[key]) for key in shared)
            and packet["exporter_sha256"] == hashlib.sha256(Path(exporter.__file__).read_bytes()).hexdigest(),
            "Changed elliptic pair query, producer, frame or exporter")
    rows = packet["loci"]
    require(isinstance(rows, list) and len(rows) == data["native_count"], "Changed elliptic pair locus count")
    expected = sorted((p, q, marks) for wall in frame["edges"] if wall["class"] == query["class"]
                      for p, q in ((wall["source"], wall["target"]), (wall["target"], wall["source"]))
                      for marks in product((0, 1), repeat=2))
    actual = sorted(_row(frame, record, row) for record, row in zip(data["loci"], rows))
    require(actual == expected, "Incomplete or repeated elliptic pair wall or marking distribution")
    require(fraction(packet["native_integral"]) == sum(fraction(row["native_integral"]) for row in rows),
            "Incorrect elliptic pair total integral")
    return frame
