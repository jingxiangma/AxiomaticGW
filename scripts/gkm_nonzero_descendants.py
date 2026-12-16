#!/usr/bin/env python3
"""Replay three frozen genus-two scalar comparisons and audit their Lean axioms offline."""

import hashlib
from pathlib import Path
import tempfile

from check_gkm_inputs import require
from gkm_calibration_operators import TWO_POINT_SHA256
from gkm_genus_two_one_marking import claims
from gkm_packet_descendant import verify_stage


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "environments/gkm-genus-two-one-marking.json"
REPORT_SHA256 = "cba8ce4fcd85491c7244e570db8ac888e5ccb02081f13d68d6c167f4fcd300fd"
CLAIMS = ROOT / "AxiomaticGW/GKM/Fixtures/GenusTwoOneMarkingClaims.lean"
REPLAY = ROOT / "AxiomaticGWTest/GKM/NonzeroDescendants.lean"
OWNER = "AxiomaticGWTest.GKM.NonzeroDescendants"
THEOREMS = ("plane", "oneBlowup", "twoBlowups")


NATIVE_IMPORTS = """import AxiomaticGW.GKM.Fixtures.IncomingCalibrationOperators
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNativeTails
"""
PACKET_AUDITS = ("ordinary_request", "packet_numeric_iff", "packet_nonzero", "packet_nonzero_of_wdvv",
                 "submitted_nonzero_of_wdvv", "native_operator_request", "native_operator_entries",
                 "native_metric_columns", "native_value", "native_nonzero_of_wdvv")
# Ordered surface insertions and Mori vectors. Equal values do not identify the two exceptional curves.
CASES = {"X0": ([1], "pt"), "X1": ([1, 0], "unit"), "X2": ([1, 0, 0], "unit")}


def require_case(query):
    case = CASES.get(query["target"])
    require(case is not None and query["genus"] == 2 and query["class"] == case[0]
            and query["insertions"] == [[case[1], 3]],
            "Expected one of the three frozen nonzero genus-two descendants")


def _received_operators(query):
    """Put the exact selected matrices in each fresh Lean proof, even with cached dependencies."""
    import gkm_calibration_operators as operators

    require_case(query)
    selected = {}
    for step, path, read in (("first", operators.FIRST, operators.read_first),
                             ("higher", operators.HIGHER, operators.read_higher)):
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == TWO_POINT_SHA256[step],
                f"Changed {step} two-point archive")
        _, grouped = read(raw)
        for case in grouped[query["target"]]:
            if case["class"] == query["class"] and case["inverse_loop_power"] in (1, 2, 3):
                selected[case["inverse_loop_power"]] = operators.operator(case)
    require(set(selected) == {1, 2, 3}, "Missing two-point column in the selected direction")
    return operators.stack([selected[n] for n in (1, 2, 3)], 4)


def packet_extension(query, ns):
    """Reconstruct the ordinary query independently and preserve its full geometric hypotheses."""
    import gkm_calibration_operators as operators
    import gkm_equivariant_calibration as paired
    from gw_query import reconstruct

    require_case(query)
    require(paired.emit() == paired.OUTPUT.read_text(), "Changed paired two-point coefficients")
    require(operators.emit() == operators.OUTPUT.read_text(), "Changed incoming two-point operators")
    require(hashlib.sha256(REPORT.read_bytes()).hexdigest() == REPORT_SHA256, "Changed one-marking archive")
    answer, proof = reconstruct(query, gkm_report=REPORT)
    require(answer["query"] == query and answer["ordinary_rational"][0] != 0, "Changed nonzero comparison")
    owner = answer["geometric_theorem"].removesuffix(".geometric")
    imports, opening, body = proof.partition("namespace " + owner + "\n")
    require(opening and ".geometric" in body, "Missing ordinary reconstruction theorem")
    receipt = {"comparison_archive_sha256": REPORT_SHA256,
               "ordinary_rational": answer["ordinary_rational"],
               "ordinary_reconstruction": answer["geometric_theorem"],
               "packet_result": ns + ".packet_nonzero_of_wdvv",
               "submitted_result": ns + ".submitted_nonzero_of_wdvv",
               "native_operator_result": ns + ".native_nonzero_of_wdvv",
               "two_point_reports_sha256": dict(TWO_POINT_SHA256),
               "geometric_inputs": answer["geometric_inputs"],
               "geometric_seed_hypotheses": answer["geometric_seed_hypotheses"],
               **{name: ns + "." + name for name in PACKET_AUDITS}}
    return NATIVE_IMPORTS + imports, opening + body + _compose(ns, answer), receipt


def _compose(ns, answer):
    """Combine the packet evaluation and the same query's ordinary soundness theorem."""
    from gkm_primitive_cubic_query import _calibration_from_wdvv, _invariant_header

    name = answer["geometric_theorem"].removesuffix(".geometric")
    num, den = answer["ordinary_rational"]
    value = f"({num} / {den} : ℚ)"
    args = "F P I G K B hcal A L detect hA hlocal"
    header = _invariant_header(True, "packet_numeric_iff")
    derive = header.replace("theorem packet_numeric_iff", "private abbrev numericDerivation")
    target = answer["query"]["target"]
    plane = target == "X0"
    exceptional = "" if plane else " (hEzero := hEzero)"
    shared = _invariant_header(True, "sharedDerivation", wdvv_target=target).replace(
        "theorem sharedDerivation", "private abbrev sharedDerivation")
    audits = "\n".join(f"#print axioms {ns}.{name}" for name in PACKET_AUDITS)
    return f"""
namespace {ns}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
noncomputable section
variable {{C : StableCurveCohomology Coefficient}}
    (F : CurveClassCohFT Coefficient (BlowupQuantumIdempotents.Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C) (G : PrimitiveCubicRealization.Geometry X F P I)

/-- Match the full ordinary and packet requests, including the marking. -/
theorem ordinary_request : {name}.request = request := by decide +kernel

{header}    {name}.request.checkedEval U = some {value} ↔
    Specializes (PrimitiveCubicPowers.value X directionIndex stateIndex F P I G 3
      (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1))) {value} := by
  obtain ⟨z, hz, hs⟩ := packet_checked {args}
  rw [ordinary_request, hz, Option.some.injEq]
  exact ⟨fun h ↦ h ▸ hs, fun hv ↦ hs.unique hv⟩

{derive.rstrip()}= by
  let law := @{name}.geometric (C := G.single.curves) (Omega := Ω)
    (M := M) (I := G.single.integration) (U := U) (P := G.single.psi)
  simp only [packet_numeric_iff {args}] at law
  exact law

/-- All reconstruction hypotheses remain visible in the specialized theorem. -/
theorem packet_nonzero : type_of% @numericDerivation := @numericDerivation

{shared.rstrip()}= by
  have hcal := {_calibration_from_wdvv(plane)}
  let law := @{name}.geometric (C := G.single.curves) (Omega := Ω)
    (M := M) (I := G.single.integration) (U := U) (P := G.single.psi)
    (T := Dq) (laws := laws) (Fdiv := Fdiv) (A := Adiv) (L := Ldiv) (H := H)
    (hpair := hpair) (Z := Z) (F := Fsep) (N := N) (J := J)
    (hWsource := hWsource) (hboundary := hboundary) (pW := pW) (hpW := hpW)
    (hline := hline){exceptional} (hWoutput := hWoutput)
    (V := W) (St := T) (RT := K)
  simp only [packet_numeric_iff {args}] at law
  exact law

/-- The packet and reconstruction share the WDVV data, seed values and
rational-tail geometry. The two-point matrix is a consequence. -/
theorem packet_nonzero_of_wdvv : type_of% @sharedDerivation := @sharedDerivation

{shared.replace("sharedDerivation", "submittedDerivation").rstrip()}= by
  let law := packet_nonzero_of_wdvv F P I G K B Dq laws H hpair Z Fsep N J hWsource hboundary pW hpW
    hline {"" if plane else "hEzero "}hWoutput A L detect hA hlocal
  simp only [submitted_value F P I G A L hA] at law
  exact law

/-- Both the main ancestor and every zero-curve tail use the submitted tensor. -/
theorem submitted_nonzero_of_wdvv : type_of% @submittedDerivation := @submittedDerivation

/-- Both incoming tables use the selected curve and the original marked state. -/
theorem native_operator_request (m : Fin 3) :
    IncomingCalibrationOperators.sourceRequest X m dir = (curve, m.val + 1, m.val) ∧
    {name}.request = ⟨2, curve, [⟨IncomingCalibrationOperators.labels X stateIndex, 3⟩]⟩ := by
  rw [IncomingCalibrationOperators.request_binding, IncomingCalibrationOperators.labels_eq,
    ordinary_request, request_binding.1, request_binding.2]
  exact ⟨rfl, rfl⟩

/-- Literal raised matrices from the two pinned reports, in inverse-loop order. -/
def received : Fin 3 → Matrix (BlowupQuantumIdempotents.Index X) (BlowupQuantumIdempotents.Index X) Coefficient :=
  let u := EquivariantCoefficients.x
  let v := EquivariantCoefficients.y
  {_received_operators(answer["query"])}

/-- The freshly emitted coefficients agree with the compiled import in this direction. -/
theorem native_operator_entries (m : Fin 3) : received m = IncomingCalibrationOperators.operator X m dir := by
  fin_cases m <;> rfl

/-- Lower the incoming operator with the submitted metric. This checks all
attaching and insertion labels at each of the three retained powers. -/
theorem native_metric_columns (m : Fin 3) :
    PrimitiveCubicNativeTails.metric X eta * received m =
      EquivariantCalibrationReplay.paired X m dir := by
  rw [native_operator_entries, PrimitiveCubicNativeTails.metric_eq X native_eta,
    IncomingCalibrationOperators.operator_eq, SemisimpleCalibration.lower_raised]

/-- The full tensor expression with all three independently imported columns. -/
theorem native_value (Z : StrataRealization C 2 (Fin 1)) :
    PrimitiveCubicSubmitted.value X directionIndex stateIndex frameCertified certified P I Z 3 =
      PrimitiveCubicNativeTails.value X directionIndex stateIndex frameCertified certified P I Z
        received :=
  PrimitiveCubicNativeTails.value_eq X directionIndex native_eta stateIndex frameCertified
    certified P I Z received native_metric_columns

{shared.replace("sharedDerivation", "nativeDerivation").rstrip()}= by
  let law := submitted_nonzero_of_wdvv F P I G K B Dq laws H hpair Z Fsep N J hWsource hboundary pW hpW
    hline {"" if plane else "hEzero "}hWoutput A L detect hA hlocal
  simp only [native_value P I (A 2 (Fin 1))] at law
  exact law

/-- The submitted frame, jet and native two-point operators give the same
ordinary number under the original geometric hypotheses. -/
theorem native_nonzero_of_wdvv : type_of% @nativeDerivation := @nativeDerivation

{audits}
end
end {ns}
"""


def replay():
    raw = REPORT.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == REPORT_SHA256, "Changed one-marking archive")
    exported = claims(raw)
    require(exported == CLAIMS.read_text(), "Archived scalars differ from generated Lean claims")

    # Compile the regenerated module under a fresh name to exclude any cached claims.
    source = REPLAY.read_text()
    original = "public import AxiomaticGW.GKM.Fixtures.GenusTwoOneMarkingClaims"
    require(source.count(original) == 1, "Missing or ambiguous claims import")
    source = source.replace(original, "public import FreshOneMarkingClaims")
    source += "".join(f"\n#print axioms {OWNER}.{name}\n" for name in THEOREMS)
    with tempfile.TemporaryDirectory(prefix="gw-nonzero-") as tmp:
        directory = Path(tmp)
        verify_stage(directory, "FreshOneMarkingClaims", exported, (), save_object=True)
        verify_stage(directory, "NonzeroDescendants", source, [(OWNER, THEOREMS)])

    for name in THEOREMS:
        print(f"Verified {OWNER}.{name} and its axiom dependencies")


if __name__ == "__main__":
    replay()
