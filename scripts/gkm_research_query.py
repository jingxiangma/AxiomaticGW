#!/usr/bin/env python3
"""Localize one research query with the pinned GKM producer and preserve its exact function."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from check_gkm_inputs import RationalFunction, add_polynomials, polynomial, unique_object
from export_gkm_certificate import EVAL_SIMP, VECTOR_SIMP, nonvanishing_point, polynomial_text, rational_text
from gkm_report_cli import explore_report
from gkm_three_point_descendants import read_report

KIND = "gkm_localization.surface_research_query"
EXCEPTIONAL_CUBICS = {("X1", (1, 0), ("E1",)): "f1", ("X2", (1, 0, 0), ("E1",)): "first",
                      ("X2", (0, 1, 0), ("E2",)): "second"}


def regular_presentation(submitted, witness=None):
    """Check a regular witness or find a polynomial quotient by exact sparse division."""
    def fraction(pair):
        if not isinstance(pair, dict) or set(pair) != {"numerator", "denominator"}:
            raise ValueError("Wrong fraction fields")
        return RationalFunction(polynomial(pair["numerator"]), polynomial(pair["denominator"]))

    original = fraction(submitted)
    if witness is not None:
        regular = fraction(witness)
        if not polynomial(witness["denominator"]).get((0, 0)) or original != regular:
            raise ValueError("Invalid regular representative for the submitted fraction")
        return witness
    denominator = polynomial(submitted["denominator"])
    if denominator.get((0, 0)):
        return submitted
    remainder, quotient = original.numerator, {}
    (a, b), coeff = max(denominator.items())
    while remainder:
        (i, j), lead = max(remainder.items())
        if i < a or j < b:
            raise ValueError("A non-polynomial fraction with a vanishing denominator needs a regular_representative")
        shift, scale = (i - a, j - b), lead / coeff
        quotient[shift] = scale
        remainder = add_polynomials(remainder, {(k + shift[0], l + shift[1]): -v * scale
                                                for (k, l), v in denominator.items()})
    return {"numerator": [[list(k), [c.numerator, c.denominator]] for k, c in sorted(quotient.items())],
            "denominator": [[[0, 0], [1, 1]]]}


def submitted_presentation_source(claim, literal):
    """Prove equality to the literal original field element through denominator nonvanishing."""
    submitted = claim["equivariant"]
    a, b = nonvanishing_point(submitted["denominator"])
    eval_simp = ", ".join(EVAL_SIMP[1:] + VECTOR_SIMP)
    return f"""
noncomputable def submittedNumerator : GKM.EquivariantCoefficients.Polynomial :=
  {polynomial_text(submitted["numerator"], ring=True)}
noncomputable def submittedDenominator : GKM.EquivariantCoefficients.Polynomial :=
  {polynomial_text(submitted["denominator"], ring=True)}

/-- The actual submitted fraction equals the regular function in the comparison and
has the same ordinary GW specialization, even if its own denominator vanishes at zero. -/
theorem submitted_presentation :
    embed submittedNumerator / embed submittedDenominator = gkmFunction ∧
    Specializes (embed submittedNumerator / embed submittedDenominator) {literal} := by
  have hn := embed_ne_zero_of_eval submittedDenominator ![{a}, {b}] (by
    norm_num only [submittedDenominator, {eval_simp}])
  have hd : atZero gkmDenominator ≠ 0 := by
    norm_num [gkmDenominator, {", ".join(EVAL_SIMP)}]
  have h : embed submittedNumerator / embed submittedDenominator = gkmFunction := by
    apply (div_eq_div_iff hn (embed_ne_zero_of_atZero _ hd)).mpr
    simp only [submittedNumerator, submittedDenominator, gkmNumerator, gkmDenominator,
      map_mul, map_pow, map_add, map_zero, embed_C]
    ring
  exact ⟨h, h ▸ ordinary_specialization⟩
"""


def equivariant_fixture(claim):
    """Return the certified module, Lean namespace and index for a known full-field comparison."""
    if "genus_two_primitive_high_row" in claim:
        row = claim["genus_two_primitive_high_row"]
        ns = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        fixture = f"GKM.GenusTwoPrimitiveHighReplay.{ns}.Generator{row['direction']}"
        return "GKM.Fixtures.GenusTwoPrimitiveHighReplay", fixture, row["state"]
    if "primitive_two_markings_row" in claim:
        row = claim["primitive_two_markings_row"]
        namespace = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        return ("GKM.Fixtures.PrimitiveTwoMarkingsReplay", f"GKM.PrimitiveTwoMarkingsReplay.{namespace}",
                row["index"])
    if "elliptic_primitive_row" in claim:
        row = claim["elliptic_primitive_row"]
        ns = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        fixture = f"GKM.PrimitiveEllipticReplay.{ns}.Generator{row['direction']}"
        return "GKM.Fixtures.PrimitiveEllipticReplay", fixture, row["state"]
    if "elliptic_classical_row" in claim:
        row = claim["elliptic_classical_row"]
        namespace = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        return "GKM.Fixtures.EllipticClassicalReplay", f"GKM.EllipticClassicalReplay.{namespace}", row["state"]
    if "four_point_basis_row" in claim:
        row = claim["four_point_basis_row"]
        ns = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        return "GKM.Fixtures.PrimitiveFourPointBasisReplay", f"GKM.PrimitiveFourPointBasisReplay.{ns}", row["index"]
    if "positive_plane_row" in claim:
        row = claim["positive_plane_row"]
        ns = "BlowupTwoPositivePlaneEnergyTwo" + row["frame"].capitalize()
        return f"GKM.Fixtures.{ns}", f"GKM.{ns}", row["index"]
    if "double_exceptional_comparison_row" in claim:
        return ("GKM.Fixtures.BlowupTwoDoubleExceptionalComparison", "GKM.BlowupTwoDoubleExceptionalFewMarkings",
                claim["double_exceptional_comparison_row"])
    if "plane_line_point_power" in claim:
        return ("GKM.Fixtures.PlaneLineOneMarkedPoint", "GKM.PlaneLineOneMarkedPoint",
                claim["plane_line_point_power"])
    if "exceptional_cubic" in claim:
        ns = "GKM.ExceptionalGenusTwoCubicReplay"
        return "GKM.Fixtures.ExceptionalCubicGeometricLoci", ns, "." + claim["exceptional_cubic"]
    if "double_exceptional_singleton_row" in claim:
        return ("GKM.Fixtures.BlowupTwoDoubleExceptionalSingletons", "GKM.BlowupTwoDoubleExceptionalSingletons",
                claim["double_exceptional_singleton_row"])
    if "energy_one_row" in claim:
        row = claim["energy_one_row"]
        section = {"X1": "OneBlowup", "X2": "TwoBlowups"}[row["target"]]
        return "GKM.Fixtures.GenusTwoEnergyOneEquivariant", f"GKM.GenusTwoEnergyOne.{section}", row["index"]
    if "fiber_one_marking_row" in claim:
        return "GKM.Fixtures.F1FiberOneMarkingReplay", "GKM.F1FiberOneMarking", claim["fiber_one_marking_row"]
    if "zero_divisor_row" in claim:
        from gkm_zero_divisor_pairs import FRAMES
        row = claim["zero_divisor_row"]
        _, namespace, _ = FRAMES[row["target"]]
        if row.get("partial"):
            namespace += "Partial"
        return f"GKM.Fixtures.{namespace}", f"GKM.{namespace}", row["index"]
    if "mixed_exceptional_row" in claim:
        return ("GKM.Fixtures.BlowupTwoMixedExceptional", "GKM.BlowupTwoMixedExceptional",
                claim["mixed_exceptional_row"])
    if "double_exceptional_pair_row" in claim:
        return ("GKM.Fixtures.BlowupTwoDoubleExceptionalPairs", "GKM.BlowupTwoDoubleExceptionalPairs",
                claim["double_exceptional_pair_row"])
    if "f1_energy_two_row" in claim:
        from gkm_f1_energy_two import FRAMES
        row = claim["f1_energy_two_row"]
        namespace = FRAMES[row["frame"]].namespace
        return f"GKM.Fixtures.{namespace}", f"GKM.{namespace}", row["index"]
    return None


def specialization_source(incoming, literal, conclusion):
    fraction = incoming.get("regular_representative", incoming["equivariant"])
    numerator = polynomial_text(fraction["numerator"], ring=True)
    denominator = polynomial_text(fraction["denominator"], ring=True)
    n0 = rational_text(polynomial(fraction["numerator"]).get((0, 0), 0))
    d0 = rational_text(polynomial(fraction["denominator"]).get((0, 0), 0))
    evaluation = ("atZero, map_add, map_mul, map_pow, map_zero, MvPolynomial.eval₂Hom_C, "
                  "MvPolynomial.eval₂Hom_X', RingHom.id_apply, Pi.zero_apply")
    source = f"""
open GKM.EquivariantCoefficients

noncomputable def gkmNumerator : GKM.EquivariantCoefficients.Polynomial :=
  {numerator}
noncomputable def gkmDenominator : GKM.EquivariantCoefficients.Polynomial :=
  {denominator}
noncomputable def gkmFunction : Coefficient := embed gkmNumerator / embed gkmDenominator

/-- The incoming equivariant function is regular in this presentation at zero weights. -/
theorem ordinary_specialization : Specializes gkmFunction {literal} := by
  have hn : atZero gkmNumerator = ({n0} : ℚ) := by
    norm_num only [gkmNumerator, {evaluation}]
  have hd : atZero gkmDenominator = ({d0} : ℚ) := by
    norm_num only [gkmDenominator, {evaluation}]
  refine ⟨gkmNumerator, gkmDenominator, ?_, rfl, ?_⟩
  · exact fun hz ↦ (by decide +kernel : ({d0} : ℚ) ≠ 0) (hd.symm.trans hz)
  · exact (congrArg₂ (· / ·) hn hd).trans (by decide +kernel)

/-- The exact requested GW computation and the regular GKM specialization agree. -/
theorem comparison : ({conclusion}) ∧ Specializes gkmFunction {literal} :=
  ⟨certified, ordinary_specialization⟩
"""
    if "regular_representative" in incoming:
        source += submitted_presentation_source(incoming, literal)
    row = equivariant_fixture(incoming)
    if row is not None:
        _, fixture, i = row
        if "genus_two_primitive_high_row" in incoming:
            return source + genus_two_primitive_high_source(incoming["genus_two_primitive_high_row"], fixture, evaluation)
        if "primitive_two_markings_row" in incoming:
            row = incoming["primitive_two_markings_row"]
            surface = {"X0": "plane", "X1": "hirzebruchOne", "X2": "blowupTwo"}[row["target"]]
            p, q = row["powers"]
            a, b = row["states"]
            held = f"{fixture}.row{i}"
            return source + f"""
theorem packet_binding : request = {held} := by decide +kernel

/-- The exact source fraction agrees with all four placements of the two labelled markings. -/
theorem equivariant_comparison :
    GKM.PrimitiveCalibrationPowers.localization .{surface} {row['direction']} {p} {q}
      ((GKM.EquivariantCalibrationReplay.request .{surface}).restrictions.col {a})
      ((GKM.EquivariantCalibrationReplay.request .{surface}).restrictions.col {b}) = gkmFunction := by
  rw [{held}_exact, {held}_value, gkmFunction]
  have hs : atZero {held}_den ≠ 0 := by norm_num [{held}_den, {evaluation}]
  have hd : atZero gkmDenominator ≠ 0 := by norm_num [gkmDenominator, {evaluation}]
  apply (div_eq_div_iff (embed_ne_zero_of_atZero _ hs) (embed_ne_zero_of_atZero _ hd)).mpr
  first
  | rfl
  | norm_num [{held}_num, {held}_den, gkmNumerator, gkmDenominator, map_add, map_mul, map_pow,
      embed_C, embed_X_zero, embed_X_one] <;> ring
"""
        if "elliptic_primitive_row" in incoming:
            return source + primitive_elliptic_source(incoming["elliptic_primitive_row"], fixture, evaluation)
        if "elliptic_classical_row" in incoming:
            return source + elliptic_graph_source(incoming["elliptic_classical_row"], fixture, evaluation)
        if "four_point_basis_row" in incoming:
            return source + four_point_graph_source(incoming["four_point_basis_row"], fixture, evaluation)
        if "exceptional_cubic" in incoming:
            return source + f"""
/-- The original full request and both equivariant characters agree with the cubic calculation. -/
theorem equivariant_comparison :
    request = {fixture}.requests {i} ∧ gkmFunction = {fixture}.equivariant {i} := by
  constructor
  · decide +kernel
  · have hd : atZero gkmDenominator ≠ 0 := by norm_num [gkmDenominator, {evaluation}]
    rw [gkmFunction, div_eq_iff (embed_ne_zero_of_atZero _ hd)]
    norm_num [{fixture}.equivariant, gkmNumerator, gkmDenominator, map_add, map_mul, map_pow,
      embed_C, embed_X_zero, embed_X_one]
    all_goals ring

/-- The incoming rational function equals the sum over the three genus distributions
and two marked endpoints of the exceptional edge. -/
theorem fixed_locus_comparison : gkmFunction = ∑ g : Fin 3, ∑ m : Fin 2, {fixture}.locus {i} g m :=
  equivariant_comparison.2.trans ({fixture}.sum_loci {i}).symm

private abbrev integratedLocusDerivation :=
  let law := @GKM.ExceptionalCubicGeometricLoci.geometric_sum (c := {i})
  show _ from by
    simp only [← equivariant_comparison.2] at law
    exact law

/-- Under the curve and Hodge class identities, integrating the stable vertices and summing
the six signed primitive exceptional loci gives this exact incoming character function. -/
theorem integrated_locus_comparison : type_of% integratedLocusDerivation := integratedLocusDerivation
"""
        if "plane_line_point_power" in incoming:
            source += f"""
/-- The supplied two-character fraction equals the marked plane line's two-flag sum. -/
theorem equivariant_comparison :
    request = {fixture}.requests {i} ∧ gkmFunction = {fixture}.equivariant {i} := by
  constructor
  · decide +kernel
  · have hd : atZero gkmDenominator ≠ 0 := by
      norm_num [gkmDenominator, {evaluation}]
    rw [{fixture}.equivariant_eq_polynomial, gkmFunction,
      div_eq_iff (embed_ne_zero_of_atZero _ hd)]
    norm_num [gkmNumerator, gkmDenominator, {fixture}.polynomial, map_add, map_mul, map_sub,
      map_pow, embed_C, embed_X_zero, embed_X_one]
    all_goals ring

/-- The complete field value equals the sum of the six original oriented fixed-locus factors. -/
theorem fixed_locus_comparison : gkmFunction =
    ∑ e : Fin 3, ({fixture}.flag {i} e false + {fixture}.flag {i} e true) :=
  equivariant_comparison.2.trans ({fixture}.sum_flags {i}).symm
"""
            if i > 0:
                source += f"""
/-- The supplied regular polynomial has the equivariant degree of this descendant. -/
theorem equivariant_grading : ∃ p : GKM.EquivariantCoefficients.Polynomial,
    p.IsHomogeneous {i - 1} ∧ gkmFunction = embed p :=
  ⟨{fixture}.polynomial {i}, {fixture}.polynomial_homogeneous {i - 1},
    equivariant_comparison.2.trans ({fixture}.equivariant_eq_polynomial {i})⟩
"""
            return source
        variable_terms = any(powers != [0, 0] for side in ("numerator", "denominator")
                             for powers, _ in fraction[side])
        finish = " <;> ring" if variable_terms else ""
        source += f"""
/-- The full ordered request and incoming fraction agree with the certified localization row. -/
theorem equivariant_comparison :
    request = {fixture}.requests {i} ∧
      gkmFunction = {fixture}.equivariant {i} := by
  constructor
  · decide +kernel
  · have hv : {fixture}.values {i} = {literal} := by decide +kernel
    have hd : atZero gkmDenominator ≠ 0 := by
      norm_num [gkmDenominator, {evaluation}]
    rw [{fixture}.equivariant_eq_ordinary, hv, gkmFunction,
      div_eq_iff (embed_ne_zero_of_atZero _ hd)]
    norm_num [gkmNumerator, gkmDenominator, map_add, map_mul, map_pow, embed_C]{finish}
"""
        if "double_exceptional_comparison_row" in incoming:
            source += f"""
/-- Marking-by-marking comparison to the original F₁ reconstruction, with the full incoming field. -/
theorem exceptional_surface_comparison :
    {fixture}.project? request = ({fixture}.counterpart {i}).map (fun c ↦ ({fixture}.sourceRow c).1) ∧
    (∀ c, {fixture}.counterpart {i} = some c →
      SurfaceGenusTwoBlowupDescendants.CheckedDescendant 0 ({fixture}.sourceRow c).1 {literal}) ∧
    ({fixture}.counterpart {i} = none → gkmFunction = 0) := by
  rw [equivariant_comparison.1]
  have hv : {fixture}.values {i} = {literal} := by decide +kernel
  exact ⟨({fixture}.projection {i}).1, fun c hc ↦ hv ▸ ({fixture}.matched {i} c hc).2.1,
    fun hc ↦ equivariant_comparison.2.trans ({fixture}.unmatched {i} hc).2⟩
"""
    return source


def one_marked_binding_source(fixture, p, i, expression, accepted, evaluation, *, regular=None):
    """Bind the full one-marked input and compare exact regular fraction representatives."""
    unfold_input = "fixedInput, " if "fixedInput" in expression else ""
    regular = regular or f"{fixture}.regular {p} {i}"
    return f"""
/-- The producer and the ordinary reconstruction use the same class and marked state. -/
theorem packet_binding : request = {fixture}.requests {p} {i} := by decide +kernel

theorem equivariant_comparison : {expression} = gkmFunction := by
  rw [{unfold_input}{fixture}.{accepted}, {fixture}.equivariant, gkmFunction]
  have hd : atZero gkmDenominator ≠ 0 := by norm_num [gkmDenominator, {evaluation}]
  apply (div_eq_div_iff (embed_ne_zero_of_atZero _ ({regular}))
    (embed_ne_zero_of_atZero _ hd)).mpr
  first
  | rfl
  | norm_num [{fixture}.numerators, {fixture}.denominators, gkmNumerator, gkmDenominator,
      map_add, map_mul, map_pow, embed_C, embed_X_zero, embed_X_one] <;> ring

"""


def genus_two_primitive_high_source(row, fixture, evaluation):
    surface = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}[row["target"]]
    d, m, j = row["direction"], row["power"] - 5, row["state"]
    regular = f"by norm_num [{fixture}.denominators, {evaluation}]"
    binding = one_marked_binding_source(
        fixture, m, j, f"GKM.GenusTwoPrimitiveHigh.value {surface} {d} ({m} : Fin 2).val {j}",
        f"exact_value ({m} : Fin 2) {j}", evaluation, regular=regular)
    return binding + f"""
open GKM.BlowupQuantumIdempotents (Index)
open GKM.SmallQuantumGeneratorComparison (generator)
open GKM.EquivariantCalibrationReplay (tables)
open Matrix

/-- The primitive descendant follows from four genus-zero localization columns and
the degree-zero genus-two ancestors, under the geometric rational-tail formula. -/
theorem geometric_descendant_comparison {{C : StableCurveCohomology Coefficient}}
    {{I : StableCurveIntegration C}} {{P : PsiClasses C}}
    {{Ω : GromovWittenTheory Coefficient (Index {surface} → Coefficient)
      (SurfaceTarget{surface}).Curve (SurfaceTarget{surface}).effective C}}
    {{M : StableMapDescendants Ω}} {{U : UnstableDescendantConventions M I}}
    {{G : StableMapIntersection U}} {{T : StableMapStabilization G}}
    (K : RationalTailIntersection G T P)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables {surface}).metric *ᵥ a) i)
    (hloc : ∀ k ∈ Finset.Ico {m} {m+4}, ∀ i, U.invariant 0 (Fin 2) (generator {surface} {d})
      ![0, k] ![Pi.single i 1, Pi.single {j} 1] = GKM.PrimitiveEllipticAllPowers.toric {surface} {d} k i {j})
    (hzero : ∀ (s : Fin 5) a,
      Ω.ancestorInvariant P I 2 (Fin 1) (GKM.GenusTwoLocalizationClass.stable 1) 0
        (fun _ ↦ s.val) (fun _ ↦ a) = GKM.GenusTwoClassicalAncestors.value {surface}
          ((GKM.EquivariantCalibrationReplay.request {surface}).restrictions *ᵥ a) s.val) :
    M.invariant I 2 (Fin 1) (GKM.GenusTwoLocalizationClass.stable 1) (generator {surface} {d})
      (fun _ ↦ {m+5}) (fun _ ↦ Pi.single {j} 1) = gkmFunction :=
  (GKM.GenusTwoPrimitiveHigh.geometric {surface} {d} K {m} {j} hmetric hloc hzero).trans equivariant_comparison
"""


def elliptic_graph_source(row, fixture, evaluation):
    """Bind the elliptic graph, integrated marking power and submitted fraction to one request."""
    surface = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}[row["target"]]
    p, i = row["power"], row["state"]
    degree = "primary" if p == 0 else "cotangent"
    part = "1" if p == 0 else "2"
    insertion = "c" if p == 0 else "P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 * c"
    binding = one_marked_binding_source(fixture, p, i, f"{degree} {surface} fixedInput",
                                     degree + "_accepted", evaluation)
    return f"""
open GKM.EllipticClassicalReplay
open GKM.EllipticClassicalDiagonal (classValue diagonal)
open GKM.BlowupQuantumIdempotents (Index)

noncomputable def fixedInput : Index {surface} → Coefficient :=
  (GKM.EquivariantCalibrationReplay.request {surface}).restrictions.col {i}

{binding}
private abbrev ellipticClassDerivation {{C : StableCurveCohomology Coefficient}}
    {{I : StableCurveIntegration C}} (U : ForgetfulPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) :=
  GKM.EllipticClassicalDiagonal.classValue_of_admcycles {surface} U N P fixedInput

/-- The graph class for this state equals the two tangent Hodge factors under the
original two relation rows and the marking and gluing laws. -/
theorem graph_class : type_of% @ellipticClassDerivation := @ellipticClassDerivation

/-- Integrating the same class with the requested marking gives the submitted function. -/
theorem graph_degree {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (hk : P.kappa U 1 (Fin 1) GenusOnePsi.stableArity 1 = P.psi 1 (Fin 1) GenusOnePsi.stableArity 0)
    (hp : P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) GenusOnePsi.stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr GenusOnePsi.stableArity) 1 = 1) :
    let c := classValue {surface} U N P (diagonal {surface}) fixedInput
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity ({insertion}) = gkmFunction :=
  ((degrees_of_graph {surface} U N P fixedInput hk hp vol).{part}).trans equivariant_comparison
"""


def primitive_elliptic_source(row, fixture, evaluation):
    surface = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}[row["target"]]
    d, p, i = row["direction"], row["power"], row["state"]
    graph = f"classValue {surface} {d} F N P 0 fixedInput"
    if p == 0:
        expression = f"primary {surface} {d} 0 fixedInput"
        integrated = f"I.integrate 1 (Fin 1) GenusOnePsi.stableArity ({graph})"
        equality = f"integrate_class {surface} {d} F N P 0 fixedInput hk hp vol"
        accepted = "primary_accepted"
    elif p == 1:
        expression = f"descendant {surface} {d} {i}"
        integrated = f"""I.integrate 1 (Fin 1) GenusOnePsi.stableArity (({graph}) *
        P.psi 1 (Fin 1) GenusOnePsi.stableArity 0) +
      I.integrate 1 (Fin 1) GenusOnePsi.stableArity
        (GKM.EllipticClassicalDiagonal.classValue {surface} F N P
          (GKM.EllipticClassicalDiagonal.diagonal {surface})
          ((GKM.EquivariantCalibrationReplay.request {surface}).restrictions *ᵥ
            (GKM.SemisimpleCalibration.raised {surface} 0 {d}).col {i}))"""
        equality = f"graph_descendant (X := SurfaceTarget{surface}) {d} F N P {i} hk hp vol"
        accepted = "descendant_accepted"
    else:
        expression = f"higher {surface} {d} {p-2} {i}"
        integrated = f"""let c := fun k : Fin 3 ↦ GKM.EllipticClassicalDiagonal.classValue {surface}
      F N P (GKM.EllipticClassicalDiagonal.diagonal {surface})
        ((GKM.EquivariantCalibrationReplay.request {surface}).restrictions *ᵥ
          (GKM.SemisimpleCalibration.raised {surface} k {d}).col {i})
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity (P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 *
      c {p-2}) + I.integrate 1 (Fin 1) GenusOnePsi.stableArity (c {p-1})"""
        equality = f"graph_higher {surface} {d} F N P {p-2} {i} hk hp vol"
        accepted = "quadratic_accepted" if p == 2 else "cubic_accepted"
    binding = one_marked_binding_source(fixture, p, i, expression, accepted, evaluation)
    return f"""
open GKM.PrimitiveElliptic Matrix
open GKM.BlowupQuantumIdempotents (Index)

noncomputable def fixedInput : Index {surface} → Coefficient :=
  (GKM.EquivariantCalibrationReplay.request {surface}).restrictions.col {i}
{binding}
private abbrev classDerivation {{C : StableCurveCohomology Coefficient}}
    {{I : StableCurveIntegration C}} (F : ForgetfulPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) :=
  class_of_admcycles (X := SurfaceTarget{surface}) {d} F N P fixedInput

theorem graph_class : type_of% @classDerivation := @classDerivation

/-- The complete native primary basis determines the diagonal in this curve class. -/
theorem diagonal_calibration : type_of% {fixture}.diagonal_iff := {fixture}.diagonal_iff

/-- Integrate the requested graph, including the positive rational tail for a descendant. -/
theorem graph_degree {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (hk : P.kappa F 1 (Fin 1) GenusOnePsi.stableArity 1 = P.psi 1 (Fin 1) GenusOnePsi.stableArity 0)
    (hp : P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) GenusOnePsi.stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr GenusOnePsi.stableArity) 1 = 1) :
    {integrated} = gkmFunction :=
  ({equality}).trans equivariant_comparison
""" + primitive_geometric_source(surface, d, p, i)


def primitive_geometric_source(surface, d, power, state):
    """Apply virtual cotangent comparison to the actual GW invariant in this request."""
    if power == 0:
        return ""
    if power == 1:
        two = f"""∀ i, U.invariant 0 (Fin 2) (generator {surface} {d}) ![0, 0]
      ![Pi.single i 1, Pi.single {state} 1] = paired {surface} 0 {d} i {state}"""
        primitive = f"""
    (hprimitive : Ω.omega 1 (Fin 1) GenusOnePsi.stableArity (generator {surface} {d})
      (fun _ ↦ Pi.single {state} 1) = classValue {surface} {d} F N P 0 fixedInput)"""
        proof = f"geometric_descendant (X := SurfaceTarget{surface}) {d} F N P K {state} hk hp vol hmetric htwo hprimitive hclassical"
    else:
        low = power - 2
        two = f"""∀ k ∈ ({{{low}, {low+1}}} : Finset (Fin 3)), ∀ i,
      U.invariant 0 (Fin 2) (generator {surface} {d}) ![0, k.val]
        ![Pi.single i 1, Pi.single {state} 1] = paired {surface} k {d} i {state}"""
        primitive = ""
        proof = f"geometric_higher {surface} {d} F N P K {low} {state} hk hp vol hmetric htwo hclassical"
    return f"""
open GKM.SmallQuantumGeneratorComparison (generator)
open GKM.EquivariantCalibrationReplay (paired tables)

/-- Under the stated class and virtual intersection inputs, the stable-map
descendant at the requested curve and state equals the submitted torus function. -/
theorem geometric_descendant_comparison {{C : StableCurveCohomology Coefficient}}
    {{I : StableCurveIntegration C}}
    {{Ω : GromovWittenTheory Coefficient (Index {surface} → Coefficient)
        (SurfaceTarget{surface}).Curve (SurfaceTarget{surface}).effective C}}
    {{M : StableMapDescendants Ω}} {{U : UnstableDescendantConventions M I}}
    {{G : StableMapIntersection U}} {{T : StableMapStabilization G}}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (K : RationalTailIntersection G T P)
    (hk : P.kappa F 1 (Fin 1) GenusOnePsi.stableArity 1 = P.psi 1 (Fin 1) GenusOnePsi.stableArity 0)
    (hp : P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) GenusOnePsi.stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr GenusOnePsi.stableArity) 1 = 1)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables {surface}).metric *ᵥ a) i)
    (htwo : {two}){primitive}
    (hclassical : ∀ a, Ω.omega 1 (Fin 1) GenusOnePsi.stableArity 0 (fun _ ↦ a) =
      GKM.EllipticClassicalDiagonal.classValue {surface} F N P (GKM.EllipticClassicalDiagonal.diagonal {surface})
        ((GKM.EquivariantCalibrationReplay.request {surface}).restrictions *ᵥ a)) :
    M.invariant I 1 (Fin 1) GenusOnePsi.stableArity (generator {surface} {d}) (fun _ ↦ {power})
      (fun _ ↦ Pi.single {state} 1) = gkmFunction :=
  ({proof}).trans equivariant_comparison
"""


def four_point_graph_source(row, fixture, evaluation):
    """Bind the ordered input, two torus variables and normalized four-point class."""
    surface = {"X0": ".plane", "X1": ".hirzebruchOne", "X2": ".blowupTwo"}[row["target"]]
    direction, i = row["direction"], row["index"]
    order = row["packet_order"]
    inverse = [order.index(j) for j in range(4)]

    def vector(values):
        return "![" + ", ".join(map(str, values)) + "]"

    return f"""
open GKM.BlowupQuantumIdempotents (Index)
open GKM.PrimitiveFourPoint

def inputStates : Fin 4 → Index {surface} := {vector(row["states"])}
def packetOrdering : Equiv.Perm (Fin 4) :=
  ⟨{vector(order)}, {vector(inverse)}, by decide +kernel, by decide +kernel⟩
noncomputable def fixedInputs (n : Fin 4) :=
  (GKM.EquivariantCalibrationReplay.request {surface}).restrictions.col (inputStates n)

theorem packet_binding :
    request = ⟨0, GKM.SmallQuantumGeneratorComparison.generator {surface} {direction},
      List.ofFn (fun n ↦ ⟨GKM.SmallQuantumGeneratorComparison.state {surface} (inputStates n), 0⟩)⟩ ∧
    {fixture}.states {i} = inputStates ∘ packetOrdering := by decide +kernel

/-- The submitted character function equals the reconstructed degree for this exact ordering. -/
theorem equivariant_comparison : ∀ u, degree {surface} {direction} u fixedInputs = gkmFunction := by
  intro u
  have hs := {fixture}.accepted {direction} {i} u
  rw [packet_binding.2] at hs
  change degree {surface} {direction} u (fixedInputs ∘ packetOrdering) = _ at hs
  rw [degree_relabel] at hs
  rw [hs, {fixture}.fraction, gkmFunction]
  have hd : atZero gkmDenominator ≠ 0 := by norm_num [gkmDenominator, {evaluation}]
  apply (div_eq_div_iff (embed_ne_zero_of_atZero _ ({fixture}.regular _))
    (embed_ne_zero_of_atZero _ hd)).mpr
  first
  | rfl
  | norm_num [{fixture}.claim, {fixture}.numerators, {fixture}.denominators, gkmNumerator,
      gkmDenominator, map_add, map_mul, map_pow, embed_C, embed_X_zero, embed_X_one] <;> ring

/-- The four-point graph action in cohomology under the primitive forgetting and gluing laws. -/
theorem graph_class {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    {{F : ForgetfulPushforward C I}} {{S : SeparatingPushforward C I}}
    (Q : ForgetfulSquareCompatibility F S) (N : NonseparatingPushforward C I)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : PsiBoundaryExpansion.TailCompatible K S N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C) (u : Index {surface} → Coefficient) :
    classValue P F S {surface} {direction} u fixedInputs = gkmFunction •
      P.kappa F 0 (Fin 4) WDVV.stableArity 1 := by
  rw [classValue_eq_smul_kappa Q N P K hK H, equivariant_comparison]
"""


def mixed_exceptional_graph_source(a, b):
    """Check the incoming rational function against empty connected graph support."""
    return f"""
/-- The pinned toric target has no connected graph of this request's full curve class. -/
theorem empty_graph_support :
    IsEmpty (GKM.FixedGraphSupport.AtDegree GKM.CurveReplay.TwoBlowups.tables request.beta) :=
  GKM.BlowupTwoExceptionalGraphSupport.mixed_isEmpty {a} {b} (by decide) (by decide)

/-- The actual supplied rational function vanishes before ordinary specialization. -/
theorem empty_graph_comparison :
    IsEmpty (GKM.FixedGraphSupport.AtDegree GKM.CurveReplay.TwoBlowups.tables request.beta) ∧
      gkmFunction = 0 := by
  refine ⟨empty_graph_support, ?_⟩
  have hn : gkmNumerator = 0 := by
    unfold gkmNumerator
    ring
  rw [gkmFunction, hn, map_zero, zero_div]
"""


def exceptional_insertion_source(query):
    """Bind a zero native insertion product to the exact exceptional class and marks."""
    target, beta = query["target"], query["class"]
    if target == "X0" or beta[-1] != 0 or not any(beta):
        return None
    labels = {label for label, _ in query["insertions"]}
    section = "OneBlowup" if target == "X1" else "TwoBlowups"
    ns = "GKM.ExceptionalMarkedGraphSupport"
    decide = "(by decide +kernel)"
    if "pt" in labels:
        theorem = "oneBlowup_point" if target == "X1" else "twoBlowups_point"
        proof = f"{ns}.{theorem} request {decide} {decide} {decide}"
    elif target == "X2" and (beta[0] == 0 or beta[1] == 0):
        axis = 0 if beta[0] else 1
        foreign = 1 - axis
        if f"E{foreign + 1}" not in labels:
            return None
        proof = (f"{ns}.foreign_divisor {axis} {foreign} {decide} ⟨{beta[axis]}, {decide}⟩ "
                 f"request {decide} {decide}")
    else:
        return None
    return f"""
/-- Every connected support has zero insertion product and the supplied full torus value is zero. -/
theorem insertion_comparison :
    {ns}.Vanishes GKM.CurveReplay.{section}.tables
        GKM.SurfaceFrames.{section}.request.restrictions request ∧ gkmFunction = 0 := by
  refine ⟨{proof}, ?_⟩
  have hn : gkmNumerator = 0 := by
    unfold gkmNumerator
    ring
  rw [gkmFunction, hn, map_zero, zero_div]
"""


def frame(query):
    requests = {target: [] for target in ("X0", "X1", "X2")}
    powers = tuple(power for _, power in query["insertions"])
    labels = tuple(label for label, _ in query["insertions"])
    requests[query["target"]].append((tuple(query["class"]), powers, labels))
    return requests


def incoming_claim(query, raw):
    """Select the same full ordered request after exact specialization and provenance checks."""
    import gkm_bl2_line_canonical as canonical
    import gkm_bl2_double_exceptional_pairs as double_pairs
    import gkm_bl2_double_exceptional_singletons as double_singles
    import gkm_bl2_double_exceptional_few_markings as double_all
    import gkm_bl2_positive_plane_energy_two as positive_plane
    import gkm_bl2_mixed_exceptional as mixed_exceptional
    import gkm_bl2_line_one_marking as line
    import gkm_bl2_line_point_unit_square as line_point_unit
    from gkm_f1_energy_two import FRAMES
    import gkm_f1_fiber_h as fiber_h
    import gkm_f1_fiber_one_marking as fiber_single
    import gkm_f1_fiber_remaining as fiber
    import gkm_f1_plane_line as f1_line
    import gkm_genus_one_descendants as genus_one
    import gkm_elliptic_classical as elliptic
    import gkm_elliptic_primitive as elliptic_primitive
    import gkm_primitive_two_markings as primitive_two
    import gkm_genus_two_degree_zero as degree_zero
    import gkm_genus_two_divisor_pairs as divisor_pairs
    import gkm_genus_two_energy_one as primitive_frame
    import gkm_genus_two_primitive_high as primitive_high
    import gkm_genus_two_one_marking as singleton
    import gkm_genus_two_positive_pairs as positive_pairs
    import gkm_genus_two_unit_pairs as unit_pairs
    import gkm_genus_zero_descendants as genus_zero
    import gkm_plane_few_markings as plane
    import gkm_primitive_four_point_basis as four_basis
    import gkm_zero_divisor_pairs as zero_divisors

    # Use each held report's original validator, including the independent plane manifest.
    readers = {module.KIND: module.read_report for module in
               (fiber_h, genus_one, genus_zero, degree_zero, plane)}
    readers["gkm_localization.three_point_descendants"] = read_report
    genus_two_frames = {module.KIND: module.REQUESTS for module in
                        (fiber, singleton, line, canonical, unit_pairs, divisor_pairs, positive_pairs,
                         line_point_unit, primitive_frame, f1_line, fiber_single, mixed_exceptional,
                         double_pairs, double_singles, double_all, primitive_high)}
    genus_two_frames.update({positive_plane.kind(name): frame
                             for name, frame in positive_plane.REQUESTS.items()})
    divisor_targets = {zero_divisors.kind(t): t for t in zero_divisors.FRAMES}
    genus_two_frames.update({f.kind: f.requests for f in FRAMES.values()})
    try:
        data = json.loads(raw, object_pairs_hook=unique_object)
        kind = data["kind"]
        original = None
        if kind == KIND:
            if len(data["cases"]) != 1:
                raise ValueError("A single research query must have exactly one row")
            row, = data["cases"]
            submitted = row["equivariant"]
            regular = regular_presentation(submitted, row.get("regular_representative"))
            if regular != submitted:
                original = submitted
                row["equivariant"] = regular
            report, grouped = read_report(json.dumps(data), requests=frame(query), genus=query["genus"], kind=kind)
        elif kind == zero_divisors.kind("X2") + ".partial":
            from gkm_zero_divisor_checkpoints import read_partial
            report, _ = read_partial(raw, "X2")
            grouped = {"X0": [], "X1": [], "X2": report["cases"]}
        elif kind in divisor_targets:
            report, grouped = read_report(raw, requests=zero_divisors.requests(divisor_targets[kind]),
                                          genus=2, kind=kind)
        elif kind == primitive_two.KIND:
            report, grouped = read_report(raw, requests=primitive_two.REQUESTS, genus=0, kind=kind)
        elif kind == elliptic_primitive.KIND:
            report, grouped = read_report(raw, requests=elliptic_primitive.REQUESTS, genus=1, kind=kind)
        elif kind == elliptic.KIND:
            report, grouped = read_report(raw, requests=elliptic.REQUESTS, genus=1, kind=kind)
        elif kind == four_basis.KIND:
            report, grouped = read_report(raw, requests=four_basis.REQUESTS, genus=0, kind=kind)
        elif kind in readers:
            report, grouped = readers[kind](raw)
        elif kind in genus_two_frames:
            report, grouped = read_report(raw, requests=genus_two_frames[kind], genus=2, kind=kind)
        else:
            raise ValueError("Unsupported GKM descendant report kind")
        beta, powers, labels = frame(query)[query["target"]][0]
        packet_labels = labels
        target = query["target"]
        four_row = None
        if query["genus"] == 0 and sum(beta) == 1 and powers == (0, 0, 0, 0):
            from itertools import combinations_with_replacement
            basis = four_basis.BASIS[target]
            states = [basis.index(label) for label in labels]
            packet_order = sorted(range(4), key=states.__getitem__)
            sorted_labels = tuple(labels[k] for k in packet_order)
            index = list(combinations_with_replacement(basis, 4)).index(sorted_labels)
            four_row = {"target": target, "direction": beta.index(1), "index": index,
                        "states": states, "packet_order": packet_order}
            if kind == four_basis.KIND:
                packet_labels = sorted_labels
        matches = [case for case in grouped[query["target"]]
                   if case["genus"] == query["genus"] and tuple(case["class"]) == beta and
                   tuple(case["powers"]) == powers and tuple(case["labels"]) == packet_labels]
        if len(matches) != 1:
            raise ValueError("GKM report has no unique row for the requested target, class and markings")
        case = matches[0]
        claim = {"report_sha256": hashlib.sha256(raw).hexdigest(), "kind": kind,
                 "producer_revision": report["source"]["revision"], "environment": report["environment"],
                 "equivariant": case["equivariant"], "ordinary": case["ordinary"]}
        if original is not None:
            claim["regular_representative"] = claim["equivariant"]
            claim["equivariant"] = original
        if four_row is not None:
            claim["four_point_basis_row"] = four_row
        ordered = (beta, powers, labels)
        if query["genus"] == 2 and ordered in primitive_high.REQUESTS[target]:
            claim["genus_two_primitive_high_row"] = {"target": target, "direction": beta.index(1),
                "state": primitive_high.BASIS[target].index(labels[0]), "power": powers[0]}
        if query["genus"] == 0 and ordered in primitive_two.REQUESTS[target]:
            claim["primitive_two_markings_row"] = {
                "target": target, "index": primitive_two.REQUESTS[target].index(ordered),
                "direction": beta.index(1), "powers": list(powers),
                "states": [primitive_two.BASIS[target].index(label) for label in labels],
            }
        if query["genus"] == 1 and ordered in elliptic_primitive.REQUESTS[target]:
            claim["elliptic_primitive_row"] = {"target": target, "direction": beta.index(1),
                                              "state": elliptic.BASIS[target].index(labels[0]), "power": powers[0]}
        if query["genus"] == 1 and ordered in elliptic.REQUESTS[target]:
            claim["elliptic_classical_row"] = {"target": target, "state": elliptic.BASIS[target].index(labels[0]),
                                              "power": powers[0]}
        if (target == "X0" and query["genus"] == 0 and beta == (1,) and labels == ("pt",)):
            claim["plane_line_point_power"] = powers[0]
        elif query["genus"] == 2 and powers == (3,) and (target, beta, labels) in EXCEPTIONAL_CUBICS:
            claim["exceptional_cubic"] = EXCEPTIONAL_CUBICS[target, beta, labels]
        elif query["genus"] == 2 and ordered in double_singles.REQUESTS[target]:
            claim["double_exceptional_singleton_row"] = double_singles.REQUESTS[target].index(ordered)
        elif query["genus"] == 2 and ordered in double_pairs.REQUESTS[target]:
            claim["double_exceptional_pair_row"] = double_pairs.REQUESTS[target].index(ordered)
        elif query["genus"] == 2 and ordered in primitive_frame.REQUESTS[target]:
            claim["energy_one_row"] = {"target": target, "index": primitive_frame.REQUESTS[target].index(ordered)}
        elif query["genus"] == 2 and ordered in fiber_single.REQUESTS[target]:
            claim["fiber_one_marking_row"] = fiber_single.REQUESTS[target].index(ordered)
        elif query["genus"] == 2 and ordered in mixed_exceptional.REQUESTS[target]:
            claim["mixed_exceptional_row"] = mixed_exceptional.REQUESTS[target].index(ordered)
        elif query["genus"] == 2:
            for name, packet in FRAMES.items():
                if ordered in packet.requests[target]:
                    claim["f1_energy_two_row"] = {"frame": name, "index": packet.requests[target].index(ordered)}
                    break
            else:
                if target in zero_divisors.FRAMES:
                    divisor_rows = zero_divisors.requests(target)[target]
                    if ordered in divisor_rows:
                        claim["zero_divisor_row"] = {"target": target, "index": divisor_rows.index(ordered)}
                        if kind == zero_divisors.kind("X2") + ".partial":
                            from gkm_zero_divisor_checkpoints import key, read_partial
                            held = Path(__file__).resolve().parents[1] / "environments/gkm-zero-divisor-bl2-partial.json"
                            _, native_rows = read_partial(held.read_bytes(), target)
                            checked_rows = [key(row) for row in native_rows]
                            if ordered in checked_rows:
                                claim["zero_divisor_row"] = {"target": target, "partial": True,
                                                            "index": checked_rows.index(ordered)}
        if query["genus"] == 2 and ordered in double_all.REQUESTS[target]:
            claim["double_exceptional_comparison_row"] = double_all.REQUESTS[target].index(ordered)
        if query["genus"] == 2:
            for name, requests in positive_plane.REQUESTS.items():
                if ordered in requests[target]:
                    claim["positive_plane_row"] = {"frame": name, "index": requests[target].index(ordered)}
                    break
        return claim
    except (KeyError, TypeError, IndexError, ZeroDivisionError) as err:
        raise ValueError("Malformed GKM report") from err


def main():
    from gw_query import validate

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--producer", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        query, _, _ = validate(json.loads(args.request.read_text(), object_pairs_hook=unique_object))
        raw = explore_report(args.producer, frame(query), query["genus"], KIND)
        incoming_claim(query, raw)
        with args.output.open("xb") as output:
            output.write(raw)
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        print(f"GKM exploration failed: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
