#!/usr/bin/env python3
"""Exchange finite Givental calibrations in the pinned GKM fixed-point frame.

The native source supplies the tangent representation. The classical Bernoulli
calibration is constructed here, or the caller supplies a separate pair of
R-matrix and flat-unit translation jets in the same ordered projector basis.
"""
import argparse
from fractions import Fraction
import hashlib
import importlib.metadata
import json
from math import comb, prod
import os
from pathlib import Path
import sys
import tempfile

import check_gkm_inputs as codec
from export_gkm_certificate import (EVAL_SIMP, FRAMES, MAP_SIMP, VECTOR_SIMP,
                                    nonvanishing_point, polynomial_text, simp_text, vector)
from gkm_bernoulli_binding import bernoulli_binding_source
from export_gkm_first_calibration import INPUT
from export_gkm_inputs import (ADMCYCLES_VERSION, PIN, SAGE_VERSION, producer_source,
                               target_specifications)

RF = codec.RationalFunction
KIND = "gkm_localization.semisimple_action_jet"
CONVENTIONS = {"coefficient_field": "QQ(x,y)", "basis": "ordered_fixed_point_idempotents",
               "metric": "diag(1/euler)", "unit": "all_ones", "series": "positive_z",
               "matrix_indices": "output_row_input_column", "translation": "z*(1-R(z)^-1*1)"}


def decode(raw):
    return json.loads(raw, object_pairs_hook=codec.unique_object)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    def terms(poly):
        return [[list(exp), [c.numerator, c.denominator]] for exp, c in sorted(poly.items())]
    numerator, denominator = terms(value.numerator), terms(value.denominator)
    return {"numerator": numerator, "denominator": denominator, "denominator_nonzero_term": denominator[0]}


def power(value, n):
    result = RF.constant(1)
    for _ in range(n):
        result = result * value
    return result


def frame_request(target):
    raw = INPUT.read_bytes()
    bundle = decode(raw)
    pin = decode(PIN.read_bytes())
    codec.require(bundle["source"] == pin and bundle["environment"] ==
                  {"sage": SAGE_VERSION, "admcycles": ADMCYCLES_VERSION}, "Changed state bundle provenance")
    frame = next((s for s in bundle["targets"] if s["target"] == target), None)
    codec.require(frame is not None, "Unknown target in independent fixed-point frame")
    return frame, {"producer": pin, "state_bundle_sha256": sha(raw), "environment": bundle["environment"]}


def classical_jet(tangent, order):
    """Exponentiate the odd inverse-weight Bernoulli logarithm by exact convolution."""
    bernoulli = [Fraction(1)]
    for k in range(1, order + 2):
        bernoulli.append(-sum(comb(k+1, j)*b for j, b in enumerate(bernoulli)) / (k+1))
    # Coefficients of the one-weight exponential, f'=f (log f)'.
    taylor = [Fraction(1)]
    for k in range(1, order + 1):
        taylor.append(sum(-bernoulli[j+1] / (j+1) * taylor[k-j]
                          for j in range(1, k+1, 2)) / k)
    entries = []
    for weights in tangent:
        chars = [codec.character(w) for w in weights]
        codec.require(all(c != 0 for c in chars), "Zero tangent character")
        euler = prod(chars, start=RF.constant(1))
        numerators = [RF.constant(1)] + [RF.constant(0)] * order
        for i in range(len(chars)):
            complement = prod(chars[:i] + chars[i+1:], start=RF.constant(1))
            factor = [taylor[j] * power(complement, j) for j in range(order+1)]
            numerators = [sum(numerators[k-j] * factor[j] for j in range(k+1))
                          for k in range(order+1)]
        entries.append([v / power(euler, k) for k, v in enumerate(numerators)])
    zero = encode(RF.constant(0))
    return {"r_matrix": [[[encode(row[k]) if i == j else zero for j in range(len(entries))]
                          for i, row in enumerate(entries)] for k in range(order+1)],
            "translation": [[zero for _ in entries]] * 2 +
                           [[encode((-1)**(k+1) * row[k]) for row in entries] for k in range(1, order+1)]}


def source_data(frame, order, calibration):
    if calibration is None:
        fan = [codec.dual_characters(frame["rays"], p) for p in frame["points"]]
        native = frame["tangent_characters"]
        orderings = [[row.index(w) for w in basis] for row, basis in zip(native, fan)]
        return ({"kind": "classical_tangent_bernoulli", "curve_class": [0] * len(frame["energy_weights"]),
                 "tangent_characters": native, "fan_to_native": orderings}, classical_jet(native, order))
    values = decode(calibration)
    codec.require(type(values) is dict and set(values) == {"r_matrix", "translation"},
                  "An external calibration must contain exactly r_matrix and translation")
    return {"kind": "external_calibration", "sha256": sha(calibration)}, values


def packet(target, order, calibration=None):
    codec.require(codec.integer(order) >= 0, "Expected a nonnegative jet order")
    frame, source = frame_request(target)
    origin, values = source_data(frame, order, calibration)
    return {"schema_version": 1, "kind": KIND, "proof_status": "candidate_data", "source": source,
            "conventions": CONVENTIONS, "target": target, "order": order, "points": frame["points"],
            "euler": frame["euler"], "calibration_source": origin, **values}


def read_jet(values, size, order):
    r, t = values["r_matrix"], values["translation"]
    codec.require(isinstance(r, list) and len(r) == order+1 and
                  isinstance(t, list) and len(t) == order+2, "Incorrect truncation of R or translation")
    codec.require(all(isinstance(row, list) and len(row) == size for row in t), "Wrong translation shape")
    return [codec.matrix(m, size) for m in r], [[RF.from_json(x) for x in row] for row in t]


def check(raw, target, order, calibration=None):
    expected = packet(target, order, calibration)
    report = decode(raw)
    codec.require(isinstance(report, dict) and set(report) == set(expected), "Malformed action jet packet")
    for key in expected.keys() - {"euler", "r_matrix", "translation"}:
        # Compare JSON types strictly, including integer indices, ranks and the schema.
        codec.require(json.dumps(report[key], sort_keys=True) == json.dumps(expected[key], sort_keys=True),
                      "Changed action request or provenance: " + key)
    size = len(expected["points"])
    codec.require(isinstance(report["euler"], list) and len(report["euler"]) == size, "Wrong Euler frame")
    e = [RF.from_json(v) for v in report["euler"]]
    codec.require(all(v != 0 and v == RF.from_json(w) for v, w in zip(e, expected["euler"])),
                  "Wrong Euler factor in ordered projector frame")
    r, t = read_jet(report, size, order)
    codec.require(all(r[0][i][j] == int(i == j) for i in range(size) for j in range(size)), "R(0) is not I")
    for n in range(order+1):
        for i in range(size):
            for j in range(size):
                gram = sum((-1)**a * r[a][k][i] * r[n-a][k][j] / e[k]
                           for a in range(n+1) for k in range(size) if r[a][k][i] != 0 and r[n-a][k][j] != 0)
                metric = RF.constant(1) / e[i] if n == 0 and i == j else 0
                codec.require(gram == metric, f"Symplectic coefficient fails at order {n}, entry ({i},{j})")
    for n in range(order+2):
        for i in range(size):
            product = sum(r[a][i][j] * t[n-a][j] for a in range(min(n, order)+1)
                          for j in range(size) if r[a][i][j] != 0 and t[n-a][j] != 0)
            rhs = sum(r[n-1][i]) + (-int(n == 1)) if n else 0
            codec.require(product == rhs, f"Flat-unit coefficient fails at order {n}, entry {i}")
    wanted_r, wanted_t = read_jet(expected, size, order)
    codec.require(r == wanted_r and t == wanted_t, "Action differs from independently requested calibration")
    return report


def live_frame(producer_path, target):
    """Read only the native ordered tangent representation, without a GW integral."""
    producer, _ = producer_source(producer_path)
    import sage.all as sage
    from sage.version import version
    codec.require(version == SAGE_VERSION and importlib.metadata.version("admcycles") == ADMCYCLES_VERSION,
                  "Changed native environment")
    sys.path.insert(0, str(producer))
    import gkm_localization as gkm
    codec.require(Path(gkm.__file__).resolve().parent == producer / "gkm_localization", "Wrong producer package")
    spec = next(s for s in target_specifications() if s["id"] == target)
    ring = sage.LaurentPolynomialRing(sage.ZZ, names=("x", "y"))
    x = gkm.toric_target_from_fan(sage.Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                  curve_basis=spec["curves"], name=target)
    points = sorted(x.fixed_points())
    frame, _ = frame_request(target)
    codec.require([list(map(int, p)) for p in points] == frame["points"], "Native projector order differs")
    P = sage.PolynomialRing(sage.ZZ, names=("x", "y"))
    rows = []
    for point in points:
        row = []
        for weight in x.tangent_space_cohom(point):
            poly = P(weight)
            coeffs = [int(poly.monomial_coefficient(v)) for v in P.gens()]
            codec.require(poly == sum(c*v for c, v in zip(coeffs, P.gens())), "Nonlinear tangent character")
            row.append(coeffs)
        rows.append(row)
    codec.require(rows == frame["tangent_characters"],
                  "Live native tangent representation differs from the anchored state bundle")
    return rows


HODGE_DECLARATIONS = ("canonicalJet", "classical_matrix", "classical_translation", "canonicalClassExpression",
                      "graph_eq_classical", "fan_bijective", "characters_match", "weights_match", "classTheory", "class_theory_eq", "inSurfaceBasis")


def hodge_source(report, surface, name):
    """Use the submitted characters, preserving both the native and independent fan index."""
    origin = report["calibration_source"]
    n = len(report["points"])
    chars = vector([vector([vector([str(a) for a in w]) for w in row]) for row in origin["tangent_characters"]])
    indices = vector([vector([str(j) for j in row]) for row in origin["fan_to_native"]])
    return ["section", "variable {C : AxiomaticGW.StableCurveCohomology Coefficient} {S : Type} [Fintype S]", "",
            "/-- The canonical class expression uses the formal Bernoulli loop at the full requested order. -/",
            "def canonicalClassExpression (g : ℕ) (_s : AxiomaticGW.StableArity g S)",
            f"    (_d : AxiomaticGW.StableArity.dimension g S ≤ {report['order']})",
            f"    (Z : AxiomaticGW.StrataRealization C g S) (a : S → Fin {n} → Coefficient) : C.H g S :=",
            f"  GiventalGraphAction.graphClass (canonicalJet {report['order']}) g Z a", "",
            "/-- The imported and canonical decorated-graph classes agree throughout the available dimension range. -/",
            "theorem graph_eq_classical {g : ℕ} (st : AxiomaticGW.StableArity g S)",
            f"    (hd : AxiomaticGW.StableArity.dimension g S ≤ {report['order']})",
            f"    (Z : AxiomaticGW.StrataRealization C g S) (a : S → Fin {n} → Coefficient) :",
            "    classExpression g st (by omega) Z a = canonicalClassExpression g st (by omega) Z a := by",
            f"  apply classExpression_independent (canonicalJet {report['order']}) st (by omega) (by omega)",
            "  · intro k hk; exact classical_matrix ⟨k, by omega⟩",
            "  · intro k hk; exact classical_translation ⟨k, by omega⟩", "end", "",
            "/-- Signed tangent characters in the order reported by the native GKM target. -/",
            f"def nativeCharacters : Fin {n} → Fin 2 → Fin 2 → ℤ := {chars}", "",
            "/-- For each projector, map the ordered smooth fan generators to native flag positions. -/",
            f"def fanToNative : Fin {n} → Fin 2 → Fin 2 := {indices}", "",
            f"theorem fan_bijective (p : Fin {n}) : Function.Bijective (fanToNative p) := by",
            "  fin_cases p <;> decide +kernel", "",
            f"theorem characters_match (p : Fin {n}) (j : Fin 2) :",
            f"    nativeCharacters p (fanToNative p j) = CurveFrames.{name}.request.tangent p j := by",
            "  fin_cases p <;> fin_cases j <;> decide +kernel", "",
            f"def tangent (p : Fin {n}) (j : Fin 2) : Coefficient :=",
            "  CurveConventionCertificate.character (nativeCharacters p (fanToNative p j))", "",
            "/-- Every signed character agrees with its independently held toric fan position. -/",
            f"theorem weights_match (p : Fin {n}) (j : Fin 2) :",
            f"    tangent p j = EllipticClassicalDiagonal.tangent {surface} p j := by",
            "  exact congrArg CurveConventionCertificate.character (characters_match p j)", "",
            f"def tangentUnit (p : Fin {n}) (j : Fin 2) : Coefficientˣ :=",
            f"  Units.mk0 (tangent p j) (by rw [weights_match]; exact EllipticClassicalDiagonal.tangent_ne_zero {surface} p j)",
            "", "variable {C : AxiomaticGW.StableCurveCohomology Coefficient} (H : HodgeCohFT.HodgeChernPolynomial C)", "",
            "/-- The full constant-map Hodge theory from the submitted tangent frame in projector coordinates. -/",
            f"def classTheory : AxiomaticGW.CohFT Coefficient (Fin {n} → Coefficient) C := HodgeCohFT.theory H tangentUnit", "",
            "/-- The submitted signed tangent frame constructs the same class-valued theory as the held surface. -/",
            f"theorem class_theory_eq : classTheory H = SurfaceHodgeCohFT.theory {surface} H := by",
            f"  have ht : tangentUnit = SurfaceHodgeCohFT.tangentUnit {surface} := by",
            "    funext p j; exact Units.ext (weights_match p j)",
            "  exact congrArg (HodgeCohFT.theory H) ht", "",
            "/-- The degree-zero class-valued theory in the accepted ordered geometric surface basis. -/",
            f"def inSurfaceBasis : AxiomaticGW.CohFT Coefficient (Fin {n} → Coefficient) C :=",
            f"  (classTheory H).comap (EquivariantCalibrationReplay.accepted {surface}).equivalence", ""]


def coefficient_source(values, invertible):
    """Prove every rational-function denominator nonzero and retain each exact input presentation."""
    lines = []
    denominators = {}
    def record(poly):
        key = json.dumps(poly, separators=(",", ":"))
        if poly != [[[0, 0], [1, 1]]] and key not in denominators:
            denominators[key] = "factor" + str(len(denominators))
    for poly in invertible:
        record(poly)
    for v in values:
        record(v["denominator"])

    for key, ident in denominators.items():
        poly = json.loads(key)
        if all(powers == [0, 0] for powers, _ in poly):
            lines += [f"private def {ident} : Coefficient := {polynomial_text(poly)}",
                      f"private theorem {ident}_ne : {ident} ≠ 0 := by norm_num [{ident}]", ""]
            continue
        a, b = nonvanishing_point(poly)
        lines += [f"private def {ident} : Coefficient := {polynomial_text(poly)}",
                  f"private theorem {ident}_ne : {ident} ≠ 0 := by",
                  "  have h := embed_ne_zero_of_eval",
                  f"    ({polynomial_text(poly, True)}) ![{a},{b}] (by",
                  "    norm_num only [" + simp_text(EVAL_SIMP[1:] + VECTOR_SIMP) + "])",
                  "  norm_num only [" + simp_text([ident] + MAP_SIMP) + "] at h ⊢", "  exact h", ""]

    def scalar(v):
        def poly(terms):
            return denominators.get(json.dumps(terms, separators=(",", ":")), polynomial_text(terms))
        num, den = poly(v["numerator"]), poly(v["denominator"])
        return f"({num}) / ({den})" if den != "1" else num

    return lines, scalar, denominators


def lean_source(report, calibration=None):
    """Present the literal input in QQ(x,y) and prove all coefficients in both jet identities."""
    target = report["target"]
    name = next(name for x, name, _ in FRAMES if x == target)
    n, size = report["order"], len(report["points"])
    namespace = "AxiomaticGW.GKM.ImportedJet_" + sha(json.dumps(report, sort_keys=True).encode())[:16]
    lines = ["import AxiomaticGW.GKM.GiventalGraphAction", "import AxiomaticGW.GKM.Fixtures.SurfaceFrames",
             "import Mathlib.Algebra.CharP.Algebra", "import Mathlib.RingTheory.MvPolynomial.Basic",
             "import Mathlib.Tactic.FinCases", "import Mathlib.Tactic.FieldSimp",
             "import Mathlib.Tactic.NormNum", "import Mathlib.Tactic.Ring", "",
             f"namespace {namespace}", "open AxiomaticGW.GKM AxiomaticGW.GKM.EquivariantCoefficients",
             "open Matrix", "noncomputable section", "set_option maxHeartbeats 0", ""]
    is_native = report["calibration_source"]["kind"] == "classical_tangent_bernoulli"
    codec.require(is_native or calibration is not None, "Supply the independently held external calibration")
    frame, _ = frame_request(target)
    _, expected = source_data(frame, n, calibration)
    if is_native:
        lines[0:0] = ["import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet",
                      "import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliTaylor",
                      "import AxiomaticGW.GKM.Fixtures.SurfaceHodgeCohFT", "import AxiomaticGW.CohFT.Transport"]
    values = report["euler"] + [v for m in report["r_matrix"] for row in m for v in row]
    values += [v for row in report["translation"] for v in row]
    values += [v for m in expected["r_matrix"] for row in m for v in row]
    values += [v for row in expected["translation"] for v in row]
    coefficient_lines, scalar, denominators = coefficient_source(values, [v["numerator"] for v in report["euler"]])
    lines += coefficient_lines
    lines += [f"def euler : Fin {size} → Coefficient := " + vector([scalar(v) for v in report["euler"]]), ""]
    for prefix, source in (("", report), ("held", expected)):
        lines += [f"def {prefix}R : ℕ → Matrix (Fin {size}) (Fin {size}) Coefficient"]
        for k, matrix in enumerate(source["r_matrix"]):
            lines += [f"  | {k} => " + vector([vector([scalar(v) for v in row]) for row in matrix])]
        lines += ["  | _ => 0", "", f"def {prefix}T : ℕ → Fin {size} → Coefficient"]
        for k, row in enumerate(source["translation"]):
            lines += [f"  | {k} => " + vector([scalar(v) for v in row])]
        lines += ["  | _ => 0", ""]
    factors = ", ".join(denominators.values())
    nonzero = ", ".join(ident + "_ne" for ident in denominators.values())
    lines += ['local macro "jet_arithmetic" : tactic => `(tactic|',
              "  (norm_num [R, T, heldR, heldT, euler, GiventalJet.gramCoeff, GiventalJet.translationCoeff,",
              "      GiventalJet.translationRhs, Finset.sum_range_succ, Fin.sum_univ_succ, Matrix.one_apply,",
              f"      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, {nonzero}] <;>",
              f"    (try field_simp [{nonzero}]) <;> ring_nf" +
              (f" <;> simp only [{factors}] <;> (try field_simp) <;> ring" if factors else "") + "))", "",
              "/-- The metric uses the Euler factors of the independently specified surface in native point order. -/",
              f"theorem state_frame : euler = SurfaceFrames.{name}.request.euler := by",
              f"  funext i; fin_cases i <;> simp only [SurfaceFrames.{name}.request] <;> jet_arithmetic", ""]
    if is_native:
        surface = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}[target]
        lines += [f"def classicalR := GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix {surface})",
                  f"def classicalT := GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation {surface})", "",
                  "/-- Every truncation of the signed toric Bernoulli loop is accepted in this verified Euler frame. -/",
                  "theorem canonicalJet (M : ℕ) : GiventalJet.Certified M euler classicalR classicalT := by",
                  f"  rw [state_frame]; exact ClassicalBernoulliLoop.certifiedJet {surface} M", "",
                  *bernoulli_binding_source(report, surface, denominators)]
        lines += ["/-- Transport the formal laws across the exact literal Bernoulli and translation coefficients. -/",
                  f"theorem certified : GiventalJet.Certified {n} euler R T :=",
                  f"  (canonicalJet {n}).of_agree (fun k hk ↦ classical_matrix ⟨k, by omega⟩)",
                  "    (fun k hk ↦ classical_translation ⟨k, by omega⟩)", ""]
    else:
        lines += ["/-- The submitted coefficient tables obey the normalized finite symplectic and flat-unit laws. -/",
                  f"theorem certified : GiventalJet.Certified {n} euler R T where",
                  "  euler_ne := by intro i; fin_cases i <;> jet_arithmetic",
                  "  normalized := by ext i j; fin_cases i <;> fin_cases j <;> jet_arithmetic",
                  "  symplectic := by intro k i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> jet_arithmetic",
                  "  flatUnit := by intro k i; fin_cases k <;> fin_cases i <;> jet_arithmetic", ""]
    lines += ["/-- The two formal matrix and unit equations hold through the supplied orders. -/",
              "theorem formal_laws : type_of% certified.series_laws := certified.series_laws", "",
              "section", "variable {C : AxiomaticGW.StableCurveCohomology Coefficient} {S : Type} [Fintype S]", "",
              "/-- Complete decorated-graph class when the retained order reaches the stable dimension. -/",
              f"def classExpression (g : ℕ) (_h : AxiomaticGW.StableArity g S)",
              f"    (_dimension : AxiomaticGW.StableArity.dimension g S ≤ {n})",
              f"    (Z : AxiomaticGW.StrataRealization C g S) (a : S → Fin {size} → Coefficient) : C.H g S :=",
              "  GiventalGraphAction.graphClass certified g Z a", "",
              "theorem classExpression_independent {M g : ℕ}",
              f"    {{R' : ℕ → Matrix (Fin {size}) (Fin {size}) Coefficient}} {{T' : ℕ → Fin {size} → Coefficient}}",
              f"    (J : GiventalJet.Certified M euler R' T') (h : AxiomaticGW.StableArity g S)",
              f"    (hn : AxiomaticGW.StableArity.dimension g S ≤ {n}) (hm : AxiomaticGW.StableArity.dimension g S ≤ M)",
              "    (hr : ∀ k ≤ AxiomaticGW.StableArity.dimension g S, R k = R' k)",
              "    (ht : ∀ k ≤ AxiomaticGW.StableArity.dimension g S + 1, T k = T' k)",
              f"    (Z : AxiomaticGW.StrataRealization C g S) (a : S → Fin {size} → Coefficient) :",
              "    classExpression g h hn Z a = GiventalGraphAction.graphClass J g Z a :=",
              "  GiventalGraphAction.graphClass_independent certified J h hn hm hr ht Z a", "end", "",
              f"#print axioms {namespace}.classExpression", f"#print axioms {namespace}.classExpression_independent",
              f"#print axioms {namespace}.state_frame", f"#print axioms {namespace}.certified",
              f"#print axioms {namespace}.formal_laws", "",
              "/-- The submitted jet is the independently requested calibration, coefficient by coefficient. -/",
              f"theorem source_binding : (∀ k : Fin {n+1}, R k = heldR k) ∧ (∀ k : Fin {n+2}, T k = heldT k) := by",
              "  constructor"]
    for key, inds in (("r_matrix", "i j"), ("translation", "i")):
        if report[key] == expected[key]:
            lines.append("  · intro k; rfl")
        else:
            cases = " <;> ".join(f"fin_cases {j}" for j in ("k "+inds).split())
            lines.append(f"  · intro k; funext {inds}; {cases} <;> jet_arithmetic")
    lines.append(f"#print axioms {namespace}.source_binding")
    if is_native:
        lines += hodge_source(report, surface, name)
        lines += [f"#print axioms {namespace}.{theorem}" for theorem in HODGE_DECLARATIONS]
    lines += ["end", f"end {namespace}", ""]
    return "\n".join(lines), namespace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    export = commands.add_parser("export", help="export a tangent-derived or separately supplied calibration")
    export.add_argument("--producer", type=Path, help="also read and verify the live pinned native tangent frame")
    replay = commands.add_parser("replay", help="check exact input and run Lean before saving the certificate")
    verify = commands.add_parser("check", help="verify the packet algebraically using only the Python standard library")
    for sub in (export, replay, verify):
        sub.add_argument("--target", required=True, choices=[x for x, _, _ in FRAMES])
        sub.add_argument("--order", required=True, type=int, help="highest retained coefficient of R(z)")
        sub.add_argument("--calibration", type=Path, help="independent JSON containing r_matrix and translation")
    for sub in (replay, verify):
        sub.add_argument("packet", type=Path)
    for sub in (export, replay):
        sub.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    supplied = args.calibration.read_bytes() if args.calibration else None
    if args.command == "export":
        result = packet(args.target, args.order, supplied)
        if args.producer:
            with tempfile.TemporaryDirectory(prefix="gw-gkm-action-") as tmp:
                for var in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
                    cache = Path(tmp) / var
                    cache.mkdir()
                    os.environ[var] = str(cache)
                (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
                tangent = live_frame(args.producer, args.target)
                if supplied is None:
                    result["calibration_source"]["tangent_characters"] = tangent
                    result.update(classical_jet(tangent, args.order))
        raw = json.dumps(result, sort_keys=True, indent=2).encode() + b"\n"
        check(raw, args.target, args.order, supplied)
        args.output.write_bytes(raw)
        return
    report = check(args.packet.read_bytes(), args.target, args.order, supplied)
    if args.command == "check":
        print(json.dumps({"checked": "finite_jet_identities", "target": args.target, "order": args.order}))
        return
    from gw_query import checked_axioms, replay_lean
    source, name = lean_source(report, supplied)
    with tempfile.TemporaryDirectory(prefix="gw-gkm-jet-replay-") as tmp:
        path = Path(tmp) / "Calibration.lean"
        path.write_text(source)
        result = replay_lean(path)
        codec.require(not result.returncode and "sorryAx" not in result.stdout,
                      "Lean rejected this calibration.\n" + result.stdout[:2200])
        declarations = ["state_frame", "certified", "formal_laws", "classExpression", "classExpression_independent", "source_binding"]
        if supplied is None:
            declarations.extend(HODGE_DECLARATIONS)
        for theorem in declarations:
            checked_axioms(result.stdout, name + "." + theorem)
    args.output.write_text(source)
    result = {"theorem": name + ".certified", "state_frame": name + ".state_frame",
              "formal_laws": name + ".formal_laws", "class_expression": name + ".classExpression",
              "source_binding": name + ".source_binding"}
    if supplied is None:
        result.update(class_theory=name + ".classTheory", in_surface_basis=name + ".inSurfaceBasis",
                      classical_matrix=name + ".classical_matrix", classical_translation=name + ".classical_translation",
                      classical_matrix_order=args.order, classical_translation_order=args.order + 1,
                      canonical_jet=name + ".canonicalJet", canonical_class_expression=name + ".canonicalClassExpression",
                      graph_eq_classical=name + ".graph_eq_classical")
    print(json.dumps(result))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
