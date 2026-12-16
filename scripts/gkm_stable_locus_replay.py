#!/usr/bin/env python3
"""Kernel-check one submitted labelled rational-vertex locus in QQ(x,y).

Usage: python3 -B scripts/gkm_stable_locus_replay.py REQUEST REPORT [--lean-output FILE]
The replay compares the supplied factors with the pinned toric wall and state
data, enumerates all local powers, assembles the labelled raw class and checks
the genus-zero product integral.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from math import factorial, prod
from pathlib import Path
import tempfile

from check_gkm_inputs import RationalFunction, check_report, integer, polynomial, require, unique_object
from export_gkm_certificate import rational_text
from export_gkm_inputs import ADMCYCLES_VERSION, PIN, SAGE_VERSION
from gkm_genus_two_degree_zero import query_text
from gkm_packet_descendant import verify_stage
from gkm_semisimple_action import coefficient_source
from gkm_stable_locus_class import FRAME, SCHEMA, validate_request
from gkm_stable_locus_factors import check_factors
from gkm_stable_locus_factor_lean import FACTOR_AUDITS, FACTOR_IMPORTS, FRAMES, factor_source
from gkm_stable_locus_strata import STRATA_IMPORTS, strata_source


NORMALIZATION = "labelled raw gluing divided by native stable-map automorphisms"
SURFACES = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}
AUDITS = ("request_incidence", "automorphism_order", "amplitude_support", "support_complete",
          "row_table_size", "all_coefficients", "product_integral", "incidence_valid", "labelled_legs_bound",
          "row_powers_bound", "row_codimension", "rawClass_eq_assembled", "realize_rawClass",
          "flag_weights", "vertex_eulers", "covered_wall_classes", *FACTOR_AUDITS)


def read(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def fraction(value):
    require(isinstance(value, dict) and set(value) == {"numerator", "denominator"},
            "Expected an exact two-character fraction")
    return RationalFunction(polynomial(value["numerator"]), polynomial(value["denominator"]))


def list_text(values):
    return "[" + ", ".join(map(str, values)) + "]"


def validate_native_factors(request, target, factors, native_integral):
    edges, vertices = request["edges"], request["vertices"]
    check_factors(request, target, factors)
    for value in [factors["moving_edges"], factors["tangent_normalization"], factors["insertions"],
                  native_integral]:
        fraction(value)
    edges_by_image = {frozenset([r["source"], r["target"]]): r for r in target["edges"]}
    wall_classes = []
    for i, (v, w, degree) in enumerate(edges):
        src, dst = vertices[v]["image"], vertices[w]["image"]
        wall = edges_by_image[frozenset([src, dst])]
        wall_classes.append(wall["class"])
        sign = 1 if wall["source"] == src else -1
        char = {exp: Fraction(sign*a, degree) for exp, a in zip([(1, 0), (0, 1)], wall["weight"]) if a}
        weight = RationalFunction(char, {(0, 0): Fraction(1)})
        require(fraction(factors["flag_weights"][2*i]) == weight and
                fraction(factors["flag_weights"][2*i+1]) == weight * -1, "Flag differs from audited wall")
    for v, value in zip(vertices, factors["vertex_eulers"]):
        require(fraction(value) == RationalFunction.from_json(target["euler"][v["image"]]),
                "Vertex Euler differs from target frame")
    return wall_classes


def validate(request, packet):
    raw = FRAME.read_bytes()
    frame = read(raw)
    check_report(frame)
    _, target = validate_request(request, frame)
    require(set(packet) == {"schema_version", "kind", "proof_status", "normalization", "source",
                            "sage", "admcycles", "exporter_sha256", "coefficient_field", "factors",
                            "frame_sha256", "request", "legs", "nodes", "terms",
                            "automorphism_denominator", "native_integral"}, "Unrecognized locus fields")
    require(packet["source"] == read(PIN.read_bytes()) and
            packet["frame_sha256"] == hashlib.sha256(raw).hexdigest(), "Unexpected native source or frame")
    require(packet["exporter_sha256"] == hashlib.sha256(
        Path(__file__).with_name("gkm_stable_locus_class.py").read_bytes()).hexdigest(),
        "Unexpected native exporter")
    require((packet["kind"], integer(packet["schema_version"]), packet["proof_status"],
             packet["normalization"], packet["coefficient_field"], packet["sage"], packet["admcycles"]) ==
            (SCHEMA, 1, "candidate_data", NORMALIZATION, "Frac(QQ[x,y])", SAGE_VERSION, ADMCYCLES_VERSION),
            "Unrecognized fixed-locus exchange")
    require(json.dumps(packet["request"], sort_keys=True) == json.dumps(request, sort_keys=True),
            "Separate request differs from the export")
    vertices, edges, insertions = (request[k] for k in ("vertices", "edges", "insertions"))
    nv, ne, nm = len(vertices), len(edges), len(insertions)
    nodes = [[nm + 2*i + 1, nm + 2*i + 2] for i in range(ne)]
    legs = [sorted(v["marks"]) for v in vertices]
    for (v, w, _), (a, b) in zip(edges, nodes):
        legs[v].append(a)
        legs[w].append(b)
    require([[integer(i) for i in row] for row in packet["legs"]] == legs and
            [[integer(i) for i in row] for row in packet["nodes"]] == nodes, "Changed ordered flags")
    require(isinstance(packet["terms"], list), "Expected an ordered row table")
    require(integer(packet["automorphism_denominator"]) > 0, "Zero stable-map automorphism denominator")
    factors = packet["factors"]
    require(set(factors) == {"moving_edges", "tangent_normalization", "insertions", "vertex_eulers",
                             "flag_weights"} and len(factors["vertex_eulers"]) == nv and
            len(factors["flag_weights"]) == 2*ne, "Incomplete native factor table")
    wall_classes = validate_native_factors(request, target, factors, packet["native_integral"])
    for row in packet["terms"]:
        require(set(row) == {"psi", "codimension", "coefficient"} and len(row["psi"]) == nm + 2*ne and
                all(integer(p) >= 0 for p in row["psi"]) and integer(row["codimension"]) >= 0,
                "Malformed labelled cotangent row")
        fraction(row["coefficient"])
    return wall_classes, target


AUTOMORPHISMS = """
private def canonicalEdge (e : ℕ × ℕ × ℕ) := (min e.1 e.2.1, max e.1 e.2.1, e.2.2)
private def vertexOrder : ℕ :=
  let assignments := vertices.foldl (fun ps label ↦ ps.flatMap fun p ↦
    ((List.range vertices.length).filter fun j ↦ vertices[j]? == some label && !p.contains j).map
      (fun j ↦ p ++ [j])) ([[]] : List (List ℕ))
  (assignments.filter fun perm ↦
    let p (i : ℕ) := perm.getD i vertices.length
    (edges.map fun t ↦ canonicalEdge (p t.1, p t.2.1, t.2.2)).isPerm
      (edges.map canonicalEdge)).length
private def parallelOrder : ℕ :=
  let es := edges.map canonicalEdge
  (es.eraseDups.map fun e ↦ (es.count e).factorial).prod

/-- Deck groups, indistinguishable parallel covers and labelled vertex symmetries. -/
theorem automorphism_order : aut = vertexOrder * parallelOrder * (edges.map (·.2.2)).prod := by
  decide +kernel

"""

STABLE_INCIDENCE = """private def oldPowers := request.insertions.map (·.psi)
private def oldCount := request.insertions.length
private def generatedNodes := edges.mapIdx fun i _ ↦ (oldCount+2*i+1, oldCount+2*i+2)
private def generatedLegs := vertices.mapIdx fun v row ↦ row.2 ++
  (edges.zip generatedNodes).flatMap fun (e, a, b) ↦
    (if e.1 == v then [a] else []) ++ (if e.2.1 == v then [b] else [])
/-- Incidence, arithmetic genus, full covered wall class and each stable rational vertex. -/
theorem request_incidence :
    legs = generatedLegs ∧ nodes = generatedNodes ∧ request.genus + vertices.length = edges.length+1 ∧
    (legs.all fun l ↦ 3 ≤ l.length) = true ∧
    List.ofFn request.beta = (List.range (List.ofFn request.beta).length).map
      (fun j ↦ ((edges.zip walls).map fun (e,w) ↦ e.2.2 * w.getD j 0).sum) := by decide +kernel

"""

CHOICES = """private def choices : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, budget => (List.range (budget+1)).flatMap fun a ↦
      (choices n (budget-a)).map (a :: ·)
"""

STABLE_LOCAL = """private def localChoices (l : List ℕ) : List (List (ℕ × ℕ)) :=
  let marks := l.filter (· ≤ oldCount)
  let flags := l.filter (oldCount < ·)
  let used := (marks.map fun j ↦ oldPowers.getD (j-1) 0).sum
  let dim := l.length-3
  if used ≤ dim then (choices flags.length (dim-used)).map (flags.zip ·) else []
"""

COMBINE = """private def combine : List (List (List (ℕ × ℕ))) → List (List (ℕ × ℕ))
  | [] => [[]]
  | head :: tail => head.flatMap fun a ↦ (combine tail).map (a ++ ·)
"""

STABLE_SUPPORT = """private def enumerated : List (List ℕ) :=
  if active then (combine (legs.map localChoices)).map fun a ↦ oldPowers ++
    (List.range (2*edges.length)).map fun i ↦ (a.lookup (oldCount+i+1)).getD 0
  else []
/-- Every locally admissible flag profile occurs once when the native amplitude is nonzero. -/
theorem support_complete : powers = enumerated ∧ powers.Nodup ∧
    codimensions = powers.map (fun p ↦ edges.length + p.sum) := by decide +kernel

"""

INTEGRAL_WEIGHT = """private def localIntegral (p l : List ℕ) : ℚ :=
  let exps := l.map fun j ↦ p.getD (j-1) 0
  if exps.sum = l.length-3 then
    ((l.length-3).factorial : ℚ) / (exps.map Nat.factorial).prod else 0
def integralWeight (p : List ℕ) : ℚ := (legs.map (localIntegral p)).prod
"""

COMBINATORICS = (AUTOMORPHISMS + STABLE_INCIDENCE + CHOICES + STABLE_LOCAL + COMBINE
                 + STABLE_SUPPORT + INTEGRAL_WEIGHT)


def product_text(items):
    return " * ".join(f"({x})" for x in items) or "1"


def lean_list_product(items):
    result = "1"
    for item in reversed(items):
        result = f"({item}) * ({result})"
    return result


def individual_factors(request, target, packet, scalar):
    frame = FRAMES[request["target"]]
    tables = f"CurveReplay.{frame}.tables"
    surface = f"SurfaceFrames.{frame}.request"
    by_images = {frozenset([w["source"], w["target"]]): w for w in target["edges"]}
    native = packet["factors"]
    expected = []
    for v, w, degree in request["edges"]:
        first, second = (request["vertices"][i]["image"] for i in (v, w))
        wall = by_images[frozenset([first, second])]
        a, b = wall["weight"]
        character = f"(CurveConventionCertificate.character ![{a},{b}] / (({degree} : ℕ) : Coefficient))"
        signed = [character, "-" + character]
        expected.extend(signed if first == wall["source"] else reversed(signed))
    def point_index(n):
        value = "0"
        for _ in range(n):
            value = f"(Fin.succ {value})"
        return value
    eulers = [f"{surface}.euler {point_index(v['image'])}" for v in request["vertices"]]
    euler_simp = (f"{surface}, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one, "
                  "Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four")
    return "\n".join([
        "theorem covered_wall_classes : walls = orientedCovers.map",
        f"    (fun c ↦ List.ofFn ({tables}.edges c.1.1).curve) := by decide +kernel",
        "theorem vertex_eulers : eulers = fixedValences.map",
        f"    (fun v ↦ {surface}.euler v.1) := by",
        f"  change {list_text(map(scalar, native['vertex_eulers']))} = {list_text(eulers)}",
        "  repeat' apply congrArg₂ List.cons",
        "  all_goals first",
        "    | rfl",
        f"    | (solve | norm_num [{euler_simp}])",
        f"    | (norm_num [{euler_simp}]; locus_arithmetic)",
        "theorem flag_weights : flags = orientedCovers.flatMap (fun ((j,d),rev) ↦",
        f"    let w := CurveConventionCertificate.character ({tables}.edges j).weight / (d.val : Coefficient)",
        "    if rev then [-w, w] else [w, -w]) := by",
        f"  change {list_text(map(scalar, native['flag_weights']))} = {list_text(expected)}",
        "  repeat' apply congrArg₂ List.cons",
        "  all_goals first",
        "    | rfl",
        "    | (solve | norm_num [CurveConventionCertificate.character])",
        "    | (norm_num [CurveConventionCertificate.character]; locus_arithmetic)",
    ])


def all_rows_source(count):
    lines = ["theorem all_coefficients (i : Fin powers.length) :",
              "    rowCoefficient i = assembled (rowPowers i) := by"]
    if count == 1:
        lines += ["  change Fin 1 at i", "  fin_cases i; exact row_0"]
    elif count:
        lines += [f"  change Fin {count} at i", "  fin_cases i <;> first " +
                  " ".join("| exact " + name for name in (f"row_{j}" for j in range(count)))]
    else:
        lines += ["  exact Fin.elim0 i"]
    return lines


def integral_source(packet, scalar):
    rows = packet["terms"]
    lines = [f"def nativeIntegral : Coefficient := {scalar(packet['native_integral'])}"]
    weights = []
    for i, row in enumerate(rows):
        weight = Fraction(1)
        for group in packet["legs"]:
            exponents = [row["psi"][j-1] for j in group]
            dim = len(group) - 3
            weight *= Fraction(factorial(dim), prod(factorial(p) for p in exponents)) if sum(exponents) == dim else 0
        weights.append(rational_text(weight))
    total = "0"
    for row, weight in reversed(list(zip(rows, weights))):
        total = f"({scalar(row['coefficient'])}) * (({weight} : ℚ) : Coefficient) + ({total})"
    unpack = ("simp only [weights, coefficients, List.zip_cons_cons, List.zip_nil_left, "
              "List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]" if rows else "rfl")
    lines += ["private theorem weights : powers.map integralWeight = " + list_text(weights) +
              " := by decide +kernel", "theorem product_integral :",
              "    ((coefficients.zip (powers.map integralWeight)).map fun (c,q) ↦ c * (q : Coefficient)).sum",
              "      = nativeIntegral := by", "  calc", f"    _ = {total} := by {unpack}",
              f"    _ = nativeIntegral := by change _ = {scalar(packet['native_integral'])}; locus_arithmetic"]
    return lines


def generate(request, packet, digest):
    walls, target = validate(request, packet)
    factors, rows = packet["factors"], packet["terms"]
    vertices, edges = request["vertices"], request["edges"]
    prefix = "AxiomaticGW.GKM.StableLocus_" + digest[:16]
    input_factors = [factors[k] for k in ("moving_edges", "tangent_normalization", "insertions")]
    units = factors["vertex_eulers"] + factors["flag_weights"]
    values = input_factors + units + [r["coefficient"] for r in rows] + [packet["native_integral"]]
    # Denominators and nonzero numerators are proved by exact polynomial evaluation.
    invertible = [v["numerator"] for v in input_factors + units if polynomial(v["numerator"])]
    cert, scalar, name_for = coefficient_source(values, invertible)
    state = request["insertions"]
    actual = query_text({**request, "powers": [p for _, p in state], "labels": [s for s, _ in state]})
    old = len(state)
    active = all(polynomial(v["numerator"]) for v in input_factors)
    lines = ["import AxiomaticGW.GKM.EquivariantCoefficients", "import AxiomaticGW.Surfaces.Queries",
             *("import " + module for module in (*STRATA_IMPORTS, *FACTOR_IMPORTS)),
             "import Mathlib.Tactic.FinCases", "import Mathlib.Tactic.FieldSimp", "import Mathlib.Tactic.Ring",
             "import Mathlib.Tactic.NormNum", "", "noncomputable section", "open AxiomaticGW",
             "open AxiomaticGW.GKM.EquivariantCoefficients", f"namespace {prefix}", "",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 16000",
             f"def request : SurfaceQuery {SURFACES[request['target']]} := {actual}",
             "def vertices : List (ℕ × List ℕ) := " + list_text(
                 f"({v['image']}, {list_text(sorted(v['marks']))})" for v in vertices),
             "def edges : List (ℕ × ℕ × ℕ) := " + list_text(f"({v},{w},{d})" for v,w,d in edges),
             "def walls : List (List ℕ) := " + list_text(list_text(w) for w in walls),
             "def legs : List (List ℕ) := " + list_text(list_text(l) for l in packet["legs"]),
             "def nodes : List (ℕ × ℕ) := " + list_text(f"({a},{b})" for a,b in packet["nodes"]),
             "def powers : List (List ℕ) := " + list_text(list_text(r["psi"]) for r in rows),
             "def codimensions : List ℕ := " + list_text(r["codimension"] for r in rows),
             f"def active := {str(active).lower()}", f"def aut : ℕ := {packet['automorphism_denominator']}",
             COMBINATORICS, *cert]
    named = ", ".join(name_for.values())
    nonzero = ", ".join(n+"_ne" for n in name_for.values())
    def scalar_list(items):
        return list_text(scalar(v) for v in items)
    lines += [f"def amplitude : Coefficient := {product_text(map(scalar,input_factors))}",
              "def eulers : List Coefficient := " + scalar_list(factors["vertex_eulers"]),
              "def flags : List Coefficient := " + scalar_list(factors["flag_weights"]),
              "def coefficients : List Coefficient := " + scalar_list([r["coefficient"] for r in rows]),
              "theorem row_table_size : coefficients.length = powers.length := rfl",
              "def rowPowers (i : Fin powers.length) := powers[i.val]!",
              "def rowCoefficient (i : Fin powers.length) := coefficients.getD i.val 0",
              "def assembled (p : List ℕ) : Coefficient := amplitude /",
              "  (aut * eulers.prod * ((flags.zip (p.drop oldCount)).map fun (w, j) ↦ w^(j+1)).prod)",
              "theorem amplitude_support : active = true ↔ amplitude ≠ 0 := by",
              "  norm_num [active, amplitude, " + nonzero + "]",
              "local macro \"locus_arithmetic\" : tactic => \x60(tactic|",
              "  ((try field_simp [" + nonzero + "]) <;> (try ring_nf) <;>",
              "   (try simp only [" + named + "]) <;> (try field_simp) <;> ring))", ""]
    for i, row in enumerate(rows):
        held = scalar(row["coefficient"])
        euler_product = lean_list_product([scalar(v) for v in factors["vertex_eulers"]])
        flag_product = lean_list_product([f"({scalar(w)})^{j+1}" for w, j in
                                         zip(factors["flag_weights"], row["psi"][old:])])
        denominator = (f"((({packet['automorphism_denominator']} : ℕ) : Coefficient) * "
                       f"({euler_product}) * ({flag_product}))")
        lines += [f"private theorem row_{i} : rowCoefficient ⟨{i},by decide⟩ =",
                  f"    assembled (rowPowers ⟨{i},by decide⟩) := by",
                  f"  change ({held}) = ({product_text(map(scalar,input_factors))}) / {denominator}",
                  "  locus_arithmetic"]
    lines += all_rows_source(len(rows))
    lines += integral_source(packet, scalar)
    lines += ["", factor_source(request, target, packet, scalar),
              "", individual_factors(request, target, packet, scalar),
              "", strata_source(request, packet), "", "end " + prefix]
    lines += ["#print axioms " + prefix + "." + name for name in AUDITS]
    return "\n".join(lines) + "\n", prefix


def replay(request_raw, report_raw, output=None):
    digest = hashlib.sha256(report_raw).hexdigest()
    source, namespace = generate(read(request_raw), read(report_raw), digest)
    with tempfile.TemporaryDirectory(prefix="gkm-locus-replay-") as tmp:
        verify_stage(Path(tmp), "StableLocusReplay", source, [(namespace, AUDITS)])
    if output:
        output.write_text(source)
    return {"status": "kernel_checked", "namespace": namespace, "report_sha256": digest,
            "scope": "one labelled rational-vertex locus in the pinned toric frame",
            "theorems": list(AUDITS)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        result = replay(args.request.read_bytes(), args.report.read_bytes(), args.lean_output)
    except (ValueError, KeyError, TypeError, OSError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
