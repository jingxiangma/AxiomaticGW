/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticAllPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveNovikovWindow
public import AxiomaticGW.GKM.Fixtures.CalibrationSewingFrame
public import AxiomaticGW.GKM.PacketBasisComparison
public import AxiomaticGW.Surfaces.CalibrationRecursion

/-! # Native two-point operators for primitive surface packets

The first positive energy window contains only degree zero and individual
primitive curves. On each positive class the toric two-point fixed-locus sum
gives the entire attaching operator. The inverse-loop power is one larger
than the cotangent exponent at the retained marking.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitivePacketTails
open EquivariantCoefficients Matrix PrimitiveNovikovWindow EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open SmallQuantumGeneratorComparison (state)
open PrimitiveEllipticAllPowers (column toric)

variable (X : SurfaceTarget)

/-- The operator used in the packet reduction, extended by zero off its energy window. -/
def calibration : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient)
  | 0, b => if b = 0 then LinearMap.id else 0
  | k + 1, b => ∑ d, if curve X d = b then
      (Matrix.of fun i j ↦ column X (direction X d) k j i).mulVecLin else 0

/-- Its action on each toric basis vector is the raised native wall contribution. -/
theorem calibration_column (k : ℕ) (d : Fin (count X)) (j : Index X) :
    calibration X (k+1) (curve X d) (Pi.single j 1) = column X (direction X d) k j := by
  simp only [calibration, (curve_injective X).eq_iff, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

/-- Identification with the geometric operator requires virtual
localization for the lowered two-point invariant and the equivariant pairing. -/
theorem calibration_eq_of_localization {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (k : ℕ) (d : Fin (count X))
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ i j, U.invariant 0 (Fin 2) (curve X d) ![0, k] ![Pi.single i 1, Pi.single j 1] =
      toric X (direction X d) k i j) :
    calibration X (k+1) (curve X d) = U.calibrationCoefficient (k+1) (curve X d) := by
  apply (Pi.basisFun Coefficient (Index X)).ext
  intro j
  rw [Pi.basisFun_apply, calibration_column]
  exact (PrimitiveEllipticAllPowers.calibration_of_localization X (direction X d) U k j
    hmetric (fun i ↦ hloc i j)).symm

private def inverseAtZero : (X : SurfaceTarget) → Matrix (Index X) (Index X) ℚ
  | .plane => CalibrationSewingData.Plane.inverseMetric 0 0
  | .hirzebruchOne => CalibrationSewingData.OneBlowup.inverseMetric 0 0
  | .blowupTwo => CalibrationSewingData.TwoBlowups.inverseMetric 0 0

private def pairedAtZero : (X : SurfaceTarget) → Fin (count X) → Matrix (Index X) (Index X) ℚ
  | .plane, d => EquivariantCalibrationData.Plane.paired 0 0 0 (direction .plane d)
  | .hirzebruchOne, d =>
      EquivariantCalibrationData.OneBlowup.paired 0 0 0 (direction .hirzebruchOne d)
  | .blowupTwo, d => EquivariantCalibrationData.TwoBlowups.paired 0 0 0 (direction .blowupTwo d)

/-- In the first window each paired primary coefficient is constant in the characters. -/
private theorem paired_regular (d : Fin (count X)) (i j : Index X) :
    Specializes (paired X 0 (direction X d) i j) (pairedAtZero X d i j) := by
  have h₀ : EquivariantCoefficients.Specializes 0 0 := by
    simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl
  have h₁ : EquivariantCoefficients.Specializes 1 1 := by
    simpa only [map_one] using specializes_of_eq_polynomial 1 rfl
  cases X <;> fin_cases d <;> fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁

private theorem inverse_regular (i j : Index X) :
    Specializes ((tables X).inverseMetric i j) (inverseAtZero X i j) := by
  let u : Polynomial := MvPolynomial.X 0
  let v : Polynomial := MvPolynomial.X 1
  have H (p : Polynomial) := specializes_of_eq_polynomial p rfl
  have hu : atZero u = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have hv : atZero v = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have he : embed u = x := rfl
  have hf : embed v = y := rfl
  have zero := H 0
  have one := H 1
  have minus := H (-1)
  have linear := H (1*v)
  have product := H (1*u*v)
  have difference := H (1*v - 1*u)
  have quadratic := H ((-1)*u*v + 1*u^2)
  simp only [map_zero, map_one, map_neg, map_add, map_sub, map_mul, map_pow, hu, hv, he, hf]
    at zero one minus linear product difference quadratic
  rw [CalibrationSewing.metric_eq]
  cases X <;> fin_cases i <;> fin_cases j <;> first
    | exact zero | exact one | exact minus | exact linear | exact product | exact difference
    | exact quadratic

private theorem ordinary_product : ∀ d i j,
    (inverseAtZero X * pairedAtZero X d) i j =
      SurfaceFirstCalibration.values X (curve X d) (state X i) (state X j) := by
  cases X <;> decide +kernel

/-- At first inverse-loop power every entry of the complete raised toric
operator is regular and specializes to the independently reconstructed surface operator. -/
theorem first_specializes (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X))
    (hn : b ≠ 0) (i j : Index X) :
    Specializes (calibration X 1 b (Pi.single j 1) i)
      (SurfaceDescendant.firstCalibrationMatrix X b (state X i) (state X j)) := by
  rw [bounded_frame] at hb
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hb).resolve_left hn)
  rw [calibration_column, ← show (0 : Fin 3).val = 0 by rfl,
    PrimitiveEllipticAllPowers.column_native, Matrix.col_apply, SemisimpleCalibration.raised,
    ← SurfaceFirstCalibration.values_eq, ← ordinary_product, Matrix.mul_apply, Matrix.mul_apply]
  exact Specializes.sum Finset.univ _ _ fun h _ ↦
    (inverse_regular X i h).mul (paired_regular X d h j)

/-- Entrywise comparison for an ordinary theory in packet coordinates. Only
its surface pairing and its lowered genus-zero primary invariants are needed. -/
theorem first_geometric {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (Index X → ℚ) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X)) (hn : b ≠ 0)
    (hpair : ∀ (i : Index X) v, v i = (state X i).inverseWeight *
      Ω.pairing.form (Pi.single (OrdinarySmallQuantumGenerators.dualSlot X i) 1) v)
    (hprimary : ∀ i j, U.invariant 0 (Fin 2) b ![0, 0] ![Pi.single i 1, Pi.single j 1] =
      SurfaceGenusZero.primaryValue X b ((Finset.univ : Finset (Fin 2)).val.map
        (![state X i, state X j] : Fin 2 → SurfaceBasisLabel X)))
    (i j : Index X) :
    Specializes (calibration X 1 b (Pi.single j 1) i)
      (U.calibrationCoefficient 1 b (Pi.single j 1) i) := by
  rw [hpair i (U.calibrationCoefficient 1 b (Pi.single j 1)),
    U.calibrationCoefficient_pairing, hprimary, OrdinarySmallQuantumGenerators.dualSlot_correct]
  exact first_specializes X b hb hn i j

/-- Bijection between packet slots and ordinary surface basis labels. -/
def stateEquiv : Index X ≃ SurfaceBasisLabel X :=
  Equiv.ofBijective (state X) (by
    cases X
    · exact FirstCalibrationReplay.Plane.labels_bijective
    · exact FirstCalibrationReplay.OneBlowup.labels_bijective
    · exact FirstCalibrationReplay.TwoBlowups.labels_bijective)

/-- The ordinary cohomology state expressed in the basis order used by the native packet. -/
def coordinates : SurfaceCohomology X.blowups ≃ₗ[ℚ] (Index X → ℚ) :=
  ((SurfaceBasisLabel.labelBasis X).reindex (stateEquiv X).symm).equivFun

theorem coordinates_apply (v : SurfaceCohomology X.blowups) (i : Index X) :
    coordinates X v i = (state X i).coordinate v := by
  rw [coordinates, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
    SurfaceBasisLabel.labelBasis_repr]
  rfl

theorem coordinates_symm_single (i : Index X) :
    (coordinates X).symm (Pi.single i 1) = (state X i).value := by
  let B := (SurfaceBasisLabel.labelBasis X).reindex (stateEquiv X).symm
  have h : B i = (state X i).value := by
    dsimp only [B]
    rw [Module.Basis.reindex_apply, SurfaceBasisLabel.labelBasis_apply]
    rfl
  apply (coordinates X).injective
  rw [LinearEquiv.apply_symm_apply, ← h]
  funext j
  change (Pi.single i 1 : Index X → ℚ) j = B.equivFun (B i) j
  simp only [Module.Basis.equivFun_self, Pi.single_apply, (eq_comm : j = i ↔ i = j)]

/-- The original WDVV reconstruction supplies the ordinary tail on *any* pair
of regular states, in the state space of the surface GW theory. This discharges
the positive-tail comparison in packet descendant reduction through power one. -/
theorem first_from_wdvv {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (H : GluingForgetfulCompatibility F N) (hsource : ∀ i, (WDVV.expression i).Compatible A F N)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (P : PsiClasses C) (T : SurfaceTheoryIdentification X Ω) (U : UnstableDescendantConventions M I)
    (laws : DescendantStringDilatonLaws M I) {Fdiv : ForgetfulPushforward C I}
    {Adiv : GWDivisorAxiom Ω Fdiv} {L : DescendantDivisorLaw M I Adiv}
    (Hdiv : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible Adiv)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible A F N)
    (k : ℕ) (hk : 0 < k) (hmax : k ≤ 1) (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X))
    (hn : b ≠ 0) (a : Index X → Coefficient) (v : SurfaceCohomology X.blowups)
    (ha : PacketDescendant.StateSpecializes a (coordinates X v)) :
    PacketDescendant.StateSpecializes (calibration X k b a)
      (coordinates X (U.calibrationCoefficient k b v)) := by
  have hk1 : k = 1 := by omega
  subst k
  let e := coordinates X
  let Q := e.conj (U.calibrationCoefficient 1 b)
  have on_basis (j : Index X) : PacketDescendant.StateSpecializes
      (calibration X 1 b (Pi.single j 1)) (Q (Pi.single j 1)) := by
    intro i
    dsimp only [Q, e, LinearEquiv.conj_apply_apply]
    rw [coordinates_symm_single, coordinates_apply,
      ← SurfaceDescendant.firstCalibrationMatrix_eq A F N H hsource hboundary p hp P T U
        laws Hdiv hpair hline hE houtput]
    exact first_specializes X b hb hn i j
  have result := PacketDescendant.operator_specializes _ Q on_basis a (e v) ha
  simpa only [Q, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using result

end AxiomaticGW.GKM.PrimitivePacketTails
