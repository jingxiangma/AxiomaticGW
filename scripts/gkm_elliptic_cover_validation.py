"""Offline diagnostics for the elliptic single-cover packet before Lean replay."""
import hashlib
from pathlib import Path

from check_gkm_inputs import RationalFunction as RF, character, integer, require
import gkm_elliptic_cover_class as exporter
import gkm_locus_inventory_replay as inventory
from gkm_semisimple_action import power
from gkm_stable_locus_factors import wall_factors
from gkm_stable_locus_replay import fraction


VALUES = ("constant", "psi", "native_integral")
ROW_FIELDS = {"id", "elliptic_vertex", "marked_vertex", "automorphism_denominator",
              "weight", "euler", "tangent_sum", "moving_edge", "insertion", "terms", *VALUES}


def _check_values(record, expected):
    for key, value in expected.items():
        require(fraction(record[key]) == value, f"Incorrect elliptic {key}")


def _row(frame, record, row):
    request = record["request"]
    vertices = request["vertices"]
    # The producer's vertex partition sorts first by genus. The degree-one
    # edge has no deck group, and its endpoints cannot be interchanged.
    require(request["edges"] == [[0, 1, 1]] and [v["genus"] for v in vertices] == [0, 1],
            "Noncanonical elliptic single cover")
    marked = 1 if vertices[1]["marks"] else 0
    require(isinstance(row, dict) and set(row) == ROW_FIELDS and row["id"] == record["id"]
            and integer(row["elliptic_vertex"]) == 1 and integer(row["marked_vertex"]) == marked
            and integer(row["automorphism_denominator"]) == 1, "Changed elliptic locus or symmetry")
    p, q = vertices[1]["image"], vertices[0]["image"]
    (edge, _, moving), = wall_factors(request, frame)
    wall = frame["edges"][edge]
    w = character(wall["weight"]) * (1 if p == wall["source"] else -1)
    euler = RF.from_json(frame["euler"][p])
    tangent_sum = sum(map(character, frame["tangent_characters"][p]))
    (state, m), = request["insertions"]
    insertion = RF.from_json(frame["basis_to_fixedpoint"][vertices[marked]["image"]][frame["basis"].index(state)])
    _check_values(row, {"weight": w, "euler": euler, "tangent_sum": tangent_sum,
                        "moving_edge": moving, "insertion": insertion})

    # When the mark is at the rational tip its descendant is (-(-w))^m.
    # Otherwise forget the unmarked tip after keeping every upstairs degree.
    n, old = (2, m) if marked else (1, 0)
    scale = moving * insertion * (w * -1 if marked else power(w, m))
    profiles = [(h, k) for h in (0, 1) for k in range(n - old - h + 1)]
    require(isinstance(row["terms"], list) and len(row["terms"]) == len(profiles),
            "Incomplete elliptic monomial table")
    coefficients = {}
    for term, (h, k) in zip(row["terms"], profiles):
        require(isinstance(term, dict) and set(term) == {"hodge", "flag", "coefficient"}
                and (integer(term["hodge"]), integer(term["flag"])) == (h, k),
                "Changed elliptic Hodge or flag profile")
        value = scale * (tangent_sum * -1 if h else euler) / power(w, k + 1)
        require(fraction(term["coefficient"]) == value, "Incorrect elliptic smoothing coefficient")
        coefficients[h, k] = value
    # A lone pulled-back lambda on Mbar(1,2) pushes to zero. The surviving
    # top terms with zero or one Hodge factor all give psi on Mbar(1,1).
    zero = RF.constant(0)
    constant = coefficients.get((0, n - 1 - old), zero)
    psi = coefficients.get((0, n - old), zero) + coefficients.get((1, n - 1 - old), zero)
    _check_values(row, {"constant": constant, "psi": psi, "native_integral": psi / 24})
    return p, q, marked


def validate(query, data, packet):
    """Check the exact marked support and the expanded and stabilized coefficients."""
    frame = inventory.validate(query, data)
    require(query["genus"] == 1 and len(query["insertions"]) == 1 and sum(query["class"]) == 1,
            "Expected a one-marked elliptic generator class")
    shared = ("query", "source", "sage", "admcycles", "frame_sha256")
    require(isinstance(packet, dict) and set(packet) == {"schema_version", "kind", "proof_status",
            "exporter_sha256", "loci", *shared, *VALUES} and integer(packet["schema_version"]) == 1
            and packet["kind"] == exporter.SCHEMA and packet["proof_status"] == "candidate_data",
            "Unknown elliptic class exchange")
    require(all(inventory.equal(packet[key], data[key]) for key in shared)
            and packet["exporter_sha256"] == hashlib.sha256(Path(exporter.__file__).read_bytes()).hexdigest(),
            "Changed elliptic query, producer, frame or exporter")
    rows = packet["loci"]
    require(isinstance(rows, list) and len(rows) == data["native_count"], "Changed elliptic locus count")
    expected = sorted((p, q, marked) for wall in frame["edges"] if wall["class"] == query["class"]
                      for p, q in ((wall["source"], wall["target"]), (wall["target"], wall["source"]))
                      for marked in (0, 1))
    actual = sorted(_row(frame, record, row) for record, row in zip(data["loci"], rows))
    require(actual == expected, "Incomplete or repeated elliptic wall or marking distribution")
    _check_values(packet, {key: sum(fraction(row[key]) for row in rows) for key in VALUES})
    return frame
