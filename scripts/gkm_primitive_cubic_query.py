"""Positive one-marked primitive genus-two powers supported by a cubic packet.

A positive cotangent power kills the unknown top class on the four-dimensional
one-marked space. Higher powers use the bounded two-point tail sum.
"""

import json

from check_gkm_inputs import require
import gkm_primitive_cubic_moment_replay as replay
from gkm_semisimple_action import sha, vector
from gw_query import LABELS


IMPORTS = """import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBinding
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCalibration
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDescendant
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGraphVariation
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicImported
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedReduction
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTermwise
import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison
"""
AUDITS = ("request_binding", "retained", "tested_order", "coefficient_test", "value",
          "archive_terms", "moment_zero", "ordinary_comparison", "class_comparison",
          "native_terms", "localized_moment", "ordinary_of_localization",
          "packet_graph", "packet_entries", "packet_decomposition", "packet_reduction",
          "submitted_graph", "packet_truncated", "packet_calibration", "packet_first", "packet_invariant")


POWER_IMPORTS = IMPORTS + "import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSubmitted\n"
POWER_AUDITS = ("request_binding", "retained", "tested_order", "packet_graph", "packet_entries",
                "packet_decomposition", "packet_reduction", "class_comparison", "submitted_graph",
                "packet_truncated", "packet_calibration", "packet_first", "packet_column",
                "packet_invariant", "packet_checked", "packet_checked_of_wdvv",
                "submitted_value", "submitted_checked_of_wdvv")


def _packet_header(prefix, query, frame, selected):
    power, = selected["powers"]
    suffix = sha(json.dumps(query, sort_keys=True, separators=(",", ":")).encode())[:16]
    ns = prefix + (".FirstMoment_" if power == 1 else ".PositivePower_") + suffix
    beta = vector([str(c) for c in query["class"]])
    row = selected["class_index"]
    direction = query["class"].index(1)
    label = LABELS[query["insertions"][0][0]]
    state = selected["indices"][0]
    graph = ("PrimitiveCubicImported.graph X frameCertified certified native_norm native_inverseNorm\n"
             "    native_loop native_translation native_forward directionIndex stateIndex Z")
    reduction = ("(packet_decomposition Z).trans\n"
                 "    (PrimitiveCubicMarkedReduction.reduction X directionIndex stateIndex Z P h hZ)")
    test = ("This is a scalar test with one exterior psi power." if power == 1 else
            "The cubic omits only the top degree, killed by a positive power.")
    source = f"""
namespace {ns}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open Matrix
noncomputable section

def request : SurfaceQuery X := ⟨2, {beta}, [⟨{label}, {power}⟩]⟩
def curve : X.Curve := b{row}
def directionIndex : Fin (PrimitiveNovikovWindow.count X) := ⟨{direction}, by decide⟩
def stateIndex : BlowupQuantumIdempotents.Index X := ⟨{state}, by decide⟩
abbrev dir := PrimitiveNovikovWindow.direction X directionIndex

/-- Check the request against both the actual packet row and the geometric direction. -/
theorem request_binding :
    request = ⟨2, curve, [⟨SmallQuantumGeneratorComparison.state X stateIndex, {power}⟩]⟩ ∧
    curve = PrimitiveNovikovWindow.curve X directionIndex := by decide +kernel

theorem retained : curve ∈ D.bounded {frame["energy_bound"]} := by
  rw [← X.bounded_eq]
  decide +kernel

/-- {test} -/
theorem tested_order : StableArity.dimension 2 (Fin 1) = {frame["order"]} + 1 := by decide +kernel

/-- The packet and the normalized candidate have the same truncated surface
graph sum at the retained curve and the requested basis state. -/
theorem packet_graph {{C : StableCurveCohomology Coefficient}} (Z : StrataRealization C 2 (Fin 1)) :
    type_of% ({graph}) :=
  {graph}

/-- The actual supplied class coefficient is a sum over constant colors
and ordered cuts with distinct endpoint colors, through codimension three. -/
theorem packet_decomposition {{C : StableCurveCohomology Coefficient}} (Z : StrataRealization C 2 (Fin 1)) :
    frameCertified.surfaceClass certified curve retained 2 Z (fun _ ↦ Pi.single stateIndex 1) =
      PrimitiveCubicGraphVariation.realize X directionIndex (fun _ ↦ stateIndex) Z Prod.fst +
      PrimitiveCubicGraphVariation.realize X directionIndex (fun _ ↦ stateIndex) Z Prod.snd := by
  simp only [request_binding.2]
  exact (packet_graph Z).trans
    (PrimitiveCubicGraphVariation.decomposition X directionIndex (fun _ ↦ stateIndex) Z)

/-- Realize the external leg as a genuine cotangent multiplication.
The unit and gluing contributions are still sums on decorated strata. -/
theorem packet_reduction {{C : StableCurveCohomology Coefficient}}
    (Z : StrataRealization C 2 (Fin 1)) (P : PsiClasses C)
    (h : StableArity 2 (Fin 1)) (hZ : Z.LegPsiCompatible P h) :
    type_of% ({reduction}) :=
  {reduction}

/-- Check the transported leg, unit translation and all three ordered
two-flag terms against the submitted tables in the energy quotient. -/
theorem packet_entries : PrimitiveCubicImported.Entries X (P := P) certified stateIndex :=
  PrimitiveCubicImported.entries X certified native_norm native_inverseNorm
    native_loop native_translation native_forward stateIndex

"""
    return ns, source


CLASS_COMPARISON = """variable {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (BlowupQuantumIdempotents.Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C) (G : PrimitiveCubicRealization.Geometry X F P I)

/-- Stabilization and the normalized loop agree modulo the untested top class. -/
theorem class_comparison :
    G.localized dir (Pi.single stateIndex 1) -
      PrimitiveCubicAction.action X dir F P I G.elliptic.forget G.elliptic.sep
        G.single.Z G.single.L (PrimitiveCubicLoop.cubic X)
        ((EquivariantCalibrationReplay.request X).restrictions.col stateIndex) ∈
      (C.H 2 (Fin 1)).degree 4 := by
  have h := G.comparison dir (Pi.single stateIndex 1)
  rw [Matrix.mulVec_single_one] at h
  exact h

/-- Transport the packet identity to the actual submitted curve row. -/
theorem submitted_graph (Z : StrataRealization C 2 (Fin 1)) :
    frameCertified.surfaceClass certified curve retained 2 Z (fun _ ↦ Pi.single stateIndex 1) =
      (PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.certified_three X)
        (PrimitiveNovikovWindow.curve X directionIndex) (PrimitiveNovikovWindow.curve_mem X directionIndex)
        2 Z (fun _ ↦ Pi.single stateIndex 1) := by
  simp only [request_binding.2]
  exact packet_graph Z

/-- Equality of classes through degree three, before integrating. -/
theorem packet_truncated
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1))) :
    ((C.H 2 (Fin 1)).degree 4).mkQ
        (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1)) =
      ((C.H 2 (Fin 1)).degree 4).mkQ (G.localized dir (Pi.single stateIndex 1)) := by
  rw [submitted_graph]
  exact PrimitiveCubicClassClosure.truncated_of_strata X directionIndex stateIndex F P I G A L detect hA

/-- The reconstructed two-point column has the prescribed toric lowering. -/
theorem packet_calibration (k : ℕ) :
    (EquivariantCalibrationReplay.tables X).metric *ᵥ
      (PrimitivePacketTails.calibration X (k + 1) curve (Pi.single stateIndex 1)) =
        (PrimitiveEllipticAllPowers.toric X dir k).col stateIndex := by
  rw [request_binding.2]
  exact PrimitiveCubicCalibration.calibration X directionIndex k stateIndex

/-- Specialization of the first raised two-point column in flat coordinates. -/
theorem packet_first (i : BlowupQuantumIdempotents.Index X) :
    Specializes (PrimitivePacketTails.calibration X 1 curve (Pi.single stateIndex 1) i)
      (SurfaceDescendant.firstCalibrationMatrix X curve (SmallQuantumGeneratorComparison.state X i)
        (SmallQuantumGeneratorComparison.state X stateIndex)) := by
  rw [request_binding.2]
  exact PrimitiveCubicCalibration.first_specializes X directionIndex i stateIndex

"""


def _wdvv_inputs(plane):
    # The plane has no exceptional index. The blowups use every exceptional seed.
    exceptional = "" if plane else """    (hEzero : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
"""
    return """    (Dq : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M G.single.integration)
    {Fdiv : ForgetfulPushforward G.single.curves G.single.integration}
    {Adiv : GWDivisorAxiom Ω Fdiv}
    {Ldiv : DescendantDivisorLaw M G.single.integration Adiv}
    (H : FullDescendantDivisorLaw U Ldiv) (hpair : Dq.DivisorPairingCompatible Adiv)
    (Z : ∀ g S, [Fintype S] → StrataRealization G.single.curves g S)
    (Fsep : SeparatingPushforward G.single.curves G.single.integration)
    (N : NonseparatingPushforward G.single.curves G.single.integration)
    (J : GluingForgetfulCompatibility Fsep N)
    (hWsource : ∀ i, (WDVV.expression i).Compatible Z Fsep N)
    (hboundary : WDVV.BoundaryClassesEqual Fsep)
    (pW : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hpW : WDVV.AcceptsExchange pW)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
""" + exceptional + """    (hWoutput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Z Fsep N)
"""


def _calibration_from_wdvv(plane):
    exceptional = "(fun i ↦ Fin.elim0 i)" if plane else "hEzero"
    return f"""SurfaceDescendant.reconstructedCalibrationMatrix_eq U Dq laws H hpair Z Fsep N J
    hWsource hboundary pW hpW G.single.psi hline {exceptional} hWoutput K"""


def _invariant_header(higher, name="packet_invariant", *, wdvv_target=None):
    calibration = """    (hcal : ∀ power beta row col,
      SurfaceDescendant.reconstructedCalibrationMatrix X power beta row col =
        row.coordinate (U.calibrationCoefficient power beta col.value))
""" if higher else ""
    if wdvv_target is not None:
        calibration = _wdvv_inputs(wdvv_target == "X0")
    return f"""theorem {name}
    {{Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective G.single.curves}}
    {{M : StableMapDescendants Ω}} {{U : UnstableDescendantConventions M G.single.integration}}
    {{W : StableMapIntersection U}} {{T : StableMapStabilization W}}
    (K : RationalTailIntersection W T G.single.psi)
    (B : PrimitiveCubicDescendant.BaseChange X directionIndex stateIndex F P I G Ω)
{calibration}    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : F.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve (fun _ ↦ Pi.single stateIndex 1) -
      G.localized dir (Pi.single stateIndex 1) ∈ (C.H 2 (Fin 1)).degree 4) :
"""


def query_source(prefix, query, frame, selected):
    """Use the full vector to select a direction. The packet row order can differ."""
    require(query["genus"] == 2 and selected["powers"] == [1]
            and sum(query["class"]) == 1 and frame["order"] == 3,
            "The cubic moment requires one genus-two tau_1 in a retained primitive class")
    raw = replay.REPORT.read_bytes()
    require(replay.emit(raw) == replay.OUTPUT.read_text(),
            "Saved Lean replay differs from the projector archive")
    ns, source = _packet_header(prefix, query, frame, selected)
    source += f"""variable (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] ℚ)

/-- Equality to the submitted matrix is equivalent to agreement with the
archived projector integrals, assuming the preceding matrix equation. -/
theorem coefficient_test
    (h : ev (RelationCertificate.interpret GenusTwoClassicalCubicRows.columns
      GenusTwoClassicalCubicRows.cubic) = 1 / 24)
    (Y : PrimitiveQuadraticLoop.Mat X)
    (hY : PrimitiveCubicConnection.ClassicalPart X 3 Y)
    (hQ : PrimitiveCubicConnection.Equation X (PrimitiveQuadraticLoop.quadratic X) Y) :
    (fun i j ↦ R 3 i j curve) = PrimitiveCubicConnection.variation X dir Y ↔
      ∀ i, PrimitiveCubicMoment.predicted X dir ev Y (Pi.single i 1) =
        PrimitiveCubicMomentReplay.equivariant X dir i := by
  rw [request_binding.2]
  exact PrimitiveCubicBinding.archive_iff X dir ev _ (native_cubic_transport directionIndex)
    h Y hY hQ

/-- Infinitesimal prediction for this single named insertion. -/
def value : Coefficient :=
  PrimitiveCubicMoment.predicted X dir ev (PrimitiveCubicLoop.cubic X)
    ((EquivariantCalibrationReplay.request X).restrictions.col stateIndex)

theorem archive_terms :
    value ev = ∑ i, (EquivariantCalibrationReplay.request X).restrictions i stateIndex *
      ((PrimitiveCubicMomentReplay.row X dir i).terms.map fun r ↦ PrimitiveCubicMomentReplay.fraction r.2.2).sum :=
  PrimitiveCubicBinding.terms X dir ev _

theorem moment_zero : value ev = 0 := by
  rw [value, PrimitiveCubicMoment.candidate, PrimitiveCubicLocalization.vanishes]

/-- Conditional reduction given an action comparison through degree three.
The stable-map theorem below derives the packet comparison separately. -/
theorem ordinary_comparison
    {{C : StableCurveCohomology Coefficient}}
    (F : CurveClassCohFT Coefficient (BlowupQuantumIdempotents.Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → X.Curve → Module.End Coefficient (BlowupQuantumIdempotents.Index X → Coefficient))
    {{CQ : StableCurveCohomology ℚ}} {{PQ : PsiClasses CQ}} {{IQ : StableCurveIntegration CQ}}
    (Z : StrataRealization CQ 2 (Fin 1)) (hZ : GenusTwoClassicalComparison.PacketRelations Z.map)
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)
    (hzero : F.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) 0 (fun _ ↦ cal 1 curve (Pi.single stateIndex 1)) =
      L.lift (GenusTwoClassicalComparison.graph Z.map X
        ((EquivariantCalibrationReplay.request X).restrictions *ᵥ cal 1 curve (Pi.single stateIndex 1))))
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (K : PsiForgetFormula P) (hK : PsiBoundaryExpansion.TailCompatible K S N)
    (H : PrimitiveCubicAction.Moments X F P I)
    (hclass : F.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve (fun _ ↦ Pi.single stateIndex 1) -
      PrimitiveCubicAction.action X dir F P I U S Z L (PrimitiveCubicLoop.cubic X)
        ((EquivariantCalibrationReplay.request X).restrictions.col stateIndex) ∈ (C.H 2 (Fin 1)).degree 4) :
    Specializes (PrimitiveCubicGeometry.descendant X dir F P I cal (Pi.single stateIndex 1)) 0 := by
  rw [request_binding.2] at hzero hclass
  exact PrimitiveCubicAction.specializes X dir F P I U S Z L H N K hK cal _ hZ hzero
    (by rw [Matrix.mulVec_single_one]; exact hclass)

{CLASS_COMPARISON}/-- The pairing of the submitted class specializes to the ordinary stable-map
invariant. Regular base change refers to the two complete virtual classes. -/
{_invariant_header(False)}    Specializes (I.integrate 2 _ (GenusTwoLocalizationClass.stable 1)
      (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1) *
        P.psi 2 _ (GenusTwoLocalizationClass.stable 1) 0))
      (M.invariant G.single.integration 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve
        (fun _ ↦ 1) (fun _ ↦ (SmallQuantumGeneratorComparison.state X stateIndex).value)) ∧
    M.invariant G.single.integration 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve
      (fun _ ↦ 1) (fun _ ↦ (SmallQuantumGeneratorComparison.state X stateIndex).value) = 0 := by
  rw [submitted_graph]
  rw [request_binding.2] at hlocal ⊢
  exact PrimitiveCubicDescendant.invariant_of_top X directionIndex stateIndex F P I G K B A L detect
    (MarkedProjectorComparison.through_three G L hA) hlocal

/-- Decompose the requested class in native order and check each signed term
before applying the insertion weight or summing the genus distributions. -/
theorem native_terms :
    let piece := PrimitiveCubicPieces.term X dir F P I G.elliptic.forget G.elliptic.sep
    G.localized dir (Pi.single stateIndex 1) =
      (∑ t, if h : PrimitiveCalibrationEdges.Active X dir t then
        ∑ b, ∑ g, (EquivariantCalibrationReplay.request X).restrictions
          (PrimitiveCubicWall.point X t b) stateIndex • piece t h b g
      else 0) ∧
    ∀ (t : Fin 3) (h : PrimitiveCalibrationEdges.Active X dir t) (b : Bool) (g : Fin 3),
      let z := PrimitiveCubicMomentReplay.fraction (PrimitiveCubicMomentReplay.slot X t b g)
      I.integrate 2 _ (GenusTwoLocalizationClass.stable 1)
        (P.psi 2 _ (GenusTwoLocalizationClass.stable 1) 0 * piece t h b g) = z ∧ z ≠ 0 := by
  have h := PrimitiveCubicTermwise.resolution G dir (Pi.single stateIndex 1)
  rw [Matrix.mulVec_single_one] at h
  exact h

/-- The fixed-locus pairing gives the named prediction without any positive-curve input. -/
theorem localized_moment :
    I.integrate 2 _ (GenusTwoLocalizationClass.stable 1)
      (G.localized dir (Pi.single stateIndex 1) * P.psi 2 _ (GenusTwoLocalizationClass.stable 1) 0) =
      value (GenusTwoCubicMoment.evaluate G.single.psi G.single.integration G.single.Z) := by
  rw [G.pairing, Matrix.mulVec_single_one]
  rfl

/-- The remaining positive-curve input concerns the virtual class and the fixed loci. -/
theorem ordinary_of_localization
    (cal : ℕ → X.Curve → Module.End Coefficient (BlowupQuantumIdempotents.Index X → Coefficient))
    (hlocal : F.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve (fun _ ↦ Pi.single stateIndex 1) -
      G.localized dir (Pi.single stateIndex 1) ∈ (C.H 2 (Fin 1)).degree 4) :
    Specializes (PrimitiveCubicGeometry.descendant X dir F P I cal (Pi.single stateIndex 1)) 0 := by
  rw [request_binding.2] at hlocal
  exact G.specializes dir _ cal hlocal

"""
    source += "".join(f"#print axioms {ns}.{name}\n" for name in AUDITS) + f"end\nend {ns}\n"
    receipt = {"comparison_scope": "primitive_genus_two_first_moment",
               "ordinary_scope": "conditional_stable_map_specialization",
               "ordinary_comparison": ns + ".packet_invariant",
               "reduction_of_action_comparison": ns + ".ordinary_comparison",
               "positive_class_comparison": "conditional_on_virtual_localization_through_codimension_three",
               "moment_prediction": ns + ".value", "tested_order": ns + ".tested_order",
               "projector_archive_sha256": sha(raw), "cubic_moment_value": [0, 1],
               "coefficient_test": ns + ".coefficient_test", "archive_terms": ns + ".archive_terms",
               "moment_zero": ns + ".moment_zero",
               "localization_action_comparison": ns + ".class_comparison",
               "packet_graph": ns + ".packet_graph", "packet_entries": ns + ".packet_entries",
               "packet_decomposition": ns + ".packet_decomposition",
               "packet_reduction": ns + ".packet_reduction",
               "submitted_graph": ns + ".submitted_graph",
               "packet_truncated": ns + ".packet_truncated",
               "packet_calibration": ns + ".packet_calibration",
               "packet_first": ns + ".packet_first",
               "packet_invariant": ns + ".packet_invariant",
               "ordinary_inputs": ["regular_virtual_class_base_change", "ordinary_rational_tail_law"],
               "graph_action_comparison": "conditional_through_codimension_three",
               "class_inputs": ["stable_curve_laws", "constant_map_geometry",
                                "elliptic_top_detection", "rational_strata_base_change_through_three"],
               "native_terms": ns + ".native_terms",
               "localized_moment": ns + ".localized_moment",
               "ordinary_of_localization": ns + ".ordinary_of_localization",
               "virtual_localization": "required_through_codimension_three"}
    return source, ns, receipt


def power_source(prefix, query, frame, selected):
    """Keep the full tail sum for the requested higher stable-map power."""
    require(query["genus"] == 2 and len(selected["powers"]) == 1 and selected["powers"][0] > 1
            and sum(query["class"]) == 1 and frame["order"] == 3,
            "The cubic moment requires one positive genus-two power in a retained primitive class")
    ns, source = _packet_header(prefix, query, frame, selected)
    power, = selected["powers"]
    checked_result = f"""    ∃ z, request.checkedEval U = some z ∧
      Specializes (PrimitiveCubicPowers.value X directionIndex stateIndex F P I G {power}
        (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1))) z"""
    source += CLASS_COMPARISON + f"""/-- Every raised column specializes to the corresponding ordinary reconstruction. -/
theorem packet_column (k : ℕ) (i : BlowupQuantumIdempotents.Index X) :
    Specializes (PrimitivePacketTails.calibration X (k+1) curve (Pi.single stateIndex 1) i)
      (SurfaceDescendant.reconstructedCalibrationMatrix X (k+1) curve
        (SmallQuantumGeneratorComparison.state X i) (SmallQuantumGeneratorComparison.state X stateIndex)) := by
  rw [request_binding.2]
  exact PrimitiveCubicTailColumns.entry X directionIndex k stateIndex i

/-- The requested descendant pairs the submitted positive class and the
constant-map graphs of all surviving two-point columns. -/
{_invariant_header(True)}    Specializes (PrimitiveCubicPowers.value X directionIndex stateIndex F P I G {power}
      (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1)))
      (M.invariant G.single.integration 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) curve
        (fun _ ↦ {power}) (fun _ ↦ (SmallQuantumGeneratorComparison.state X stateIndex).value)) := by
  rw [submitted_graph]
  rw [request_binding.2] at hlocal ⊢
  exact PrimitiveCubicPowers.invariant X directionIndex stateIndex F P I G K B hcal
    A L detect hA hlocal {power} (by decide)

/-- The ordinary result belongs to the exact submitted surface query. -/
{_invariant_header(True, "packet_checked")}{checked_result} := by
  refine ⟨_, ?_, packet_invariant F P I G K B hcal A L detect hA hlocal⟩
  rw [request_binding.1]
  exact PrimitiveCubicPowers.checked X stateIndex U curve {power}

/-- Derive every ordinary tail coefficient from the same geometric laws
and finite genus-zero seeds used for surface reconstruction. -/
{_invariant_header(True, "packet_checked_of_wdvv", wdvv_target=query["target"])}{checked_result} := by
  have hcal := {_calibration_from_wdvv(query["target"] == "X0")}
  exact packet_checked F P I G K B hcal A L detect hA hlocal

/-- The class at zero and the class at the selected curve are evaluated
in the same submitted packet, including the last untested tail. -/
theorem submitted_value
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1))) :
    PrimitiveCubicPowers.value X directionIndex stateIndex F P I G {power}
      (frameCertified.surfaceClass certified curve retained 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single stateIndex 1)) =
    PrimitiveCubicSubmitted.value X directionIndex stateIndex frameCertified certified P I (A 2 (Fin 1)) {power} := by
  simp only [request_binding.2]
  exact PrimitiveCubicSubmitted.value_eq_submitted X directionIndex stateIndex frameCertified certified
    native_norm native_inverseNorm native_loop native_translation native_forward F P I G A L hA {power}

/-- The expression being specialized only uses the packet, the primitive
two-point columns and the stable-curve operations. -/
{_invariant_header(True, "submitted_checked_of_wdvv", wdvv_target=query["target"])}    ∃ z,
    request.checkedEval U = some z ∧
    Specializes (PrimitiveCubicSubmitted.value X directionIndex stateIndex frameCertified certified
      P I (A 2 (Fin 1)) {power}) z := by
  rw [← submitted_value F P I G A L hA]
  exact packet_checked_of_wdvv F P I G K B Dq laws H hpair Z Fsep N J hWsource hboundary pW hpW
    hline {"" if query["target"] == "X0" else "hEzero "}hWoutput A L detect hA hlocal

"""
    source += "".join(f"#print axioms {ns}.{name}\n" for name in POWER_AUDITS) + f"end\nend {ns}\n"
    receipt = {"comparison_scope": "primitive_genus_two_positive_power",
               "ordinary_scope": "conditional_stable_map_specialization",
               "ordinary_comparison": ns + ".packet_checked_of_wdvv",
               "calibration_derivation": "AxiomaticGW.SurfaceDescendant.reconstructedCalibrationMatrix_eq",
               "positive_class_comparison": "conditional_on_virtual_localization_through_codimension_three",
               "ordinary_inputs": ["regular_virtual_class_base_change", "ordinary_rational_tail_law",
                                   "ordinary_calibration_from_wdvv"],
               "graph_action_comparison": "conditional_through_codimension_three",
               "class_inputs": ["stable_curve_laws", "constant_map_geometry",
                                "elliptic_top_detection", "rational_strata_base_change_through_three"],
               "virtual_localization": "required_through_codimension_three",
               "tail_orders": list(range(max(1, power - 4), power + 1)),
               **{name: ns + "." + name for name in POWER_AUDITS}}
    return source, ns, receipt
