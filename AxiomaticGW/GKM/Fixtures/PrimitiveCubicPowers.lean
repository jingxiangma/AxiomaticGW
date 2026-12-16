/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDescendant
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTailBaseChange
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTailColumns

/-! # Positive cotangent powers of the primitive one-marked class

The order-three packet determines every pairing with a positive power.
For original cotangents on stable maps the extra contributions are
curve-zero ancestors of the independently reconstructed two-point states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicPowers

open EquivariantCoefficients PrimitiveNovikovWindow Matrix
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassicalComparison (graph)
open PrimitivePacketTails (calibration)
open SmallQuantumGeneratorComparison (state)
open PrimitiveCubicDescendant (BaseChange)
open GiventalKappaRealization (Laws)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)

local notation "α" => direction X d
local notation "v" => Pi.single j (1 : Coefficient)
local notation "w" => SurfaceBasisLabel.value (state X j)
local notation "β" => curve X d
local notation "trace" => I.integrate 2 (Fin 1) (stable 1)
local notation "test" => P.monomial 2 (Fin 1) (stable 1)

/-- The main ancestor uses the supplied truncated class. Each of the at
most five surviving tails uses the complete raised two-point column and
the rational constant-map graph. -/
def value (r : ℕ) (z : C.H 2 (Fin 1)) : Coefficient :=
  trace (z * test (fun _ ↦ r)) +
    ∑ k ∈ Finset.Ico (r - 5) r,
      trace (G.single.L.lift (graph G.single.Z.map X
        ((EquivariantCalibrationReplay.request X).restrictions *ᵥ calibration X (k+1) β v)) *
          test (fun _ ↦ r-1-k))

variable {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups)
      X.Curve X.effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {T : StableMapStabilization W}
    (K : RationalTailIntersection W T G.single.psi)
    (B : BaseChange X d j F P I G Ω)

include B in
/-- A positive cotangent power annihilates the entire codimension-four
ambiguity. This step is independent of the rational-tail expansion. -/
theorem ancestor (z : C.H 2 (Fin 1))
    (hz : F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) - z ∈ (C.H 2 (Fin 1)).degree 4)
    (r : ℕ) (hr : 0 < r) :
    Specializes (trace (z * test (fun _ ↦ r)))
      (Ω.ancestorInvariant G.single.psi G.single.integration 2 (Fin 1) (stable 1)
        β (fun _ ↦ r) (fun _ ↦ w)) := by
  have hd : test (fun _ ↦ r) ∈ (C.H 2 (Fin 1)).degree r := by
    simpa only [Fin.sum_univ_one] using P.monomial_degree 2 (Fin 1) (stable 1) (fun _ ↦ r)
  have ha := C.eq_zero_of_dimension_lt 2 _ (stable 1) _ _
    (SetLike.mul_mem_graded hz hd) (by change 4 < 4 + r; omega)
  rw [sub_mul, sub_eq_zero] at ha
  rw [← ha, GromovWittenTheory.ancestorInvariant_apply, ← G.single.L.lift_monomial]
  exact B.positive.test _

variable (hcal : ∀ power beta row col,
    SurfaceDescendant.reconstructedCalibrationMatrix X power beta row col =
      row.coordinate (U.calibrationCoefficient power beta col.value))

include K B hcal in
/-- Specialize the complete expression under the independent positive
localization input. The rational calibration hypothesis follows from
`SurfaceDescendant.reconstructedCalibrationMatrix_eq`. -/
theorem invariant
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) - G.localized α v ∈
      (C.H 2 (Fin 1)).degree 4) (r : ℕ) (hr : 0 < r) :
    Specializes (value X d j F P I G r
      ((frame X).surfaceClass (certified_three X) β (curve_mem X d) 2
        (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1)))
      (M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ r) (fun _ ↦ w)) := by
  have ht : X.effective.positiveTailSplittings β = {(0, β)} := PrimitiveElliptic.tail_splittings α
  have hz := PrimitiveCubicClassClosure.virtual_class X d j F P I G A L detect
    (MarkedProjectorComparison.through_three G L hA) hlocal
  rw [value, K.descendant_primitive_one_marking_bounded ht (stable 1) r w]
  refine (ancestor X d j F P I G B _ hz r hr).add (Specializes.sum _ _ _ ?_)
  intro k _
  have h := PrimitiveCubicTailBaseChange.zero X d j F P I G B _ _
    (PrimitiveCubicTailColumns.column X d U hcal k j)
  rw [G.single.degreeZero] at h
  rw [GromovWittenTheory.ancestorInvariant_apply, ← G.single.L.lift_monomial]
  exact h.test _

/-- Evaluate a single labelled request using the stable branch of the
ordinary conventions. This binds the curve, state and power together. -/
theorem checked {CQ : StableCurveCohomology ℚ} {IQ : StableCurveIntegration CQ}
    {Ω' : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective CQ}
    {M' : StableMapDescendants Ω'} (U : UnstableDescendantConventions M' IQ)
    (b : X.Curve) (r : ℕ) :
    SurfaceQuery.checkedEval U (⟨2, b, [⟨state X j, r⟩]⟩ : SurfaceQuery X) =
      some (M'.invariant IQ 2 (Fin 1) (stable 1) b
        (fun _ ↦ r) (fun _ ↦ w)) := by
  rw [SurfaceQuery.checkedEval_of_geometricDomain U _ (Or.inr (stable 1)), SurfaceQuery.eval]
  change some (U.invariant 2 (Fin 1) b _ _) = _
  rw [U.invariant_of_stable 2 (Fin 1) (stable 1)]
  congr 3 <;> funext i
  all_goals
    have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    rfl

end AxiomaticGW.GKM.PrimitiveCubicPowers
