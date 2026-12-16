/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.IncomingCalibrationComparison

/-! # Geometric interpretation of the finite nonprimitive calibration sewing rows

The localized calibration uses the toric metric, native two-point forms,
and the zero conventions. Ordinary virtual dimension is not a grading
over the character field. The graded descendant statements at the end
are specializations for callers that can supply those stronger data.
-/

@[expose] public section
namespace AxiomaticGW.GKM.CalibrationSewing
open EquivariantCoefficients Matrix EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open SemisimpleCalibration (raised)
noncomputable section

variable {X : SurfaceTarget} {η : SymmetricPerfectPairing Coefficient (Index X → Coefficient)}
    (S : TwoPointCalibration X.effective η)
    (hmetric : ∀ i a, η.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (htwo : ∀ (m : Fin 3) (d : Direction X) i j, η.form (Pi.single i 1)
      (S.coefficient (m.val + 1) (generator X d) (Pi.single j 1)) = paired X m d i j)
    (hzero : ∀ p d, ¬ (p = 0 ↔ d = 0) → S.coefficient p d = 0)

include hmetric htwo in
private theorem interior_pair (k l : Fin 3) (c d : Direction X) (i j : Index X) :
    η.form (S.coefficient (k.val+1) (generator X c) (Pi.single i 1))
      (S.coefficient (l.val+1) (generator X d) (Pi.single j 1)) =
      ((paired X k c).transpose * ((tables X).inverseMetric * paired X l d)) i j := by
  rw [← (IncomingCalibrationOperators.geometric_iff X l d S hmetric).mpr (htwo l d),
    mulVecLin_apply, mulVec_single_one, IncomingCalibrationOperators.operator_eq]
  have hc : (raised X l d).col j = ∑ t, raised X l d t j • Pi.single t 1 := by
    symm
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, col_apply] using
      (Pi.basisFun Coefficient (Index X)).sum_repr ((raised X l d).col j)
  rw [hc, map_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, η.isSymm.eq _ (Pi.single t 1), htwo]
  exact mul_comm _ _

private abbrev Key (X : SurfaceTarget) := (ℕ × ℕ) × X.Curve × X.Curve

private def keyOf {X : SurfaceTarget} (c : Direction X × Direction X) (k : Fin 3 × Fin 3) :
    Key X := ((k.1.val+1, k.2.val+1), generator X c.1, generator X c.2)

private def middleKeys {X : SurfaceTarget} (s : Row X) : List (Key X) :=
  s.cuts.flatMap (fun c ↦ s.power.cuts.map (keyOf c))

private def keys {X : SurfaceTarget} (s : Row X) : List (Key X) :=
  ((0,s.power.val), 0,s.beta) :: ((s.power.val,0),s.beta,0) :: middleKeys s

private def admissible {X : SurfaceTarget} (e : Key X) : Bool :=
  (decide (e.1.1 = 0) == decide (e.2.1 = 0)) && (decide (e.1.2 = 0) == decide (e.2.2 = 0))

private theorem key_binding (X : SurfaceTarget) (r : Fin (rowCount X)) :
    let s := row X r
    (keys s).Nodup ∧ (keys s).toFinset =
      ((Finset.HasAntidiagonal.antidiagonal s.power.val) ×ˢ (X.splittings s.beta)).filter
        (fun e ↦ admissible e = true) := by
  revert r
  cases X <;> decide +kernel

private def contribution (i j : Index X) (e : Key X) : Coefficient :=
  (-1 : Coefficient)^e.1.1 * η.form
    (S.coefficient e.1.1 e.2.1 (Pi.single i 1))
    (S.coefficient e.1.2 e.2.2 (Pi.single j 1))

include hzero in
private theorem inactive_term (i j : Index X) (e : Key X) (h : admissible e ≠ true) :
    contribution S i j e = 0 := by
  by_cases h1 : e.1.1 = 0 ↔ e.2.1 = 0
  · have h2 : ¬(e.1.2 = 0 ↔ e.2.2 = 0) := by
      intro h2
      exact h (by simp [admissible, h1, h2])
    simp only [contribution, hzero _ _ h2, LinearMap.zero_apply, map_zero, mul_zero]
  · simp only [contribution, hzero _ _ h1, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, mul_zero]

include hzero in
private theorem actual_sum (r : Fin (rowCount X)) (i j : Index X) :
    S.symplecticCoefficient (row X r).power.val (row X r).beta
      (Pi.single i 1) (Pi.single j 1) = ((keys (row X r)).map (contribution S i j)).sum := by
  let s := row X r
  let allCuts := (Finset.HasAntidiagonal.antidiagonal s.power.val) ×ˢ X.splittings s.beta
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal s.power.val,
    ∑ c ∈ X.effective.splittings s.beta, contribution S i j (p,c)) = _
  rw [← X.splittings_eq, ← Finset.sum_product]
  change (∑ e ∈ allCuts, contribution S i j e) = _
  have hf : (allCuts.filter (fun e ↦ admissible e = true)).sum (contribution S i j) =
      allCuts.sum (contribution S i j) := by
    apply Finset.sum_filter_of_ne
    intro e _ hn
    by_contra h
    exact hn (inactive_term S hzero i j e h)
  rw [← hf]
  change (∑ e ∈ ((Finset.HasAntidiagonal.antidiagonal s.power.val) ×ˢ
    X.splittings s.beta).filter (fun e ↦ admissible e = true), contribution S i j e) = _
  rw [← (key_binding X r).2]
  exact List.sum_toFinset _ (key_binding X r).1

include hmetric htwo in
private theorem middle_sum (s : Row X) (i j : Index X) :
    ((middleKeys s).map (contribution S i j)).sum = interior s (tables X).inverseMetric i j := by
  have hc (c : Direction X × Direction X) (k : Fin 3 × Fin 3) :
      contribution S i j (keyOf c k) = ((-1 : Coefficient)^(k.1.val+1)) *
        ((paired X k.1 c.1).transpose * ((tables X).inverseMetric * paired X k.2 c.2)) i j := by
    unfold contribution keyOf
    rw [interior_pair S hmetric htwo]
  cases hp : s.power <;> by_cases hd : s.left = s.right <;>
    simp [middleKeys, interior, Row.cuts, Power.cuts, hp, hd, hc,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, add_assoc]

include hmetric htwo hzero in
/-- The selected nonlinear coefficient of the localized calibration vanishes
on toric basis pairs when its lowered endpoint has the submitted entries. -/
theorem localized_symplecticCoefficient_basis (r : Fin (rowCount X))
    (hrow : ∀ i j, η.form (Pi.single i 1)
      (S.coefficient (row X r).power.val (row X r).beta (Pi.single j 1)) = endpoint X r i j)
    (i j : Index X) :
    S.symplecticCoefficient (row X r).power.val (row X r).beta
      (Pi.single i 1) (Pi.single j 1) = 0 := by
  let s := row X r
  rw [actual_sum S hzero]
  change ((keys s).map (contribution S i j)).sum = _
  simp only [keys, List.map_cons, List.sum_cons, middle_sum S hmetric htwo]
  change (-1 : Coefficient)^0 * η.form (S.coefficient 0 0 (Pi.single i 1))
    (S.coefficient s.power.val s.beta (Pi.single j 1)) +
    ((-1 : Coefficient)^s.power.val * η.form
      (S.coefficient s.power.val s.beta (Pi.single i 1))
      (S.coefficient 0 0 (Pi.single j 1)) + _) = _
  rw [S.coefficient_zero, LinearMap.id_apply, LinearMap.id_apply,
    hrow, η.isSymm.eq _ (Pi.single j 1), hrow, pow_zero, one_mul, ← add_assoc]
  exact congrFun (congrFun (coefficient_zero X r) i) j

/-- A basis test detects vanishing because each ordered split is bilinear. -/
theorem zero_of_basis (p : ℕ) (d : X.Curve)
    (hb : ∀ i j, S.symplecticCoefficient p d (Pi.single i 1) (Pi.single j 1) = 0)
    (a b : Index X → Coefficient) :
    S.symplecticCoefficient p d a b = 0 := by
  let form : LinearMap.BilinForm Coefficient (Index X → Coefficient) :=
    ∑ k ∈ Finset.HasAntidiagonal.antidiagonal p,
      ∑ c ∈ X.effective.splittings d, (-1 : Coefficient)^k.1 •
        η.form.compl₁₂ (S.coefficient k.1 c.1) (S.coefficient k.2 c.2)
  have hform (v w : Index X → Coefficient) : form v w =
      S.symplecticCoefficient p d v w := by
    simp only [form, TwoPointCalibration.symplecticCoefficient, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.compl₁₂_apply, smul_eq_mul]
  have hz : form = 0 := by
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro i
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    simpa only [Pi.basisFun_apply, hform, LinearMap.zero_apply] using hb i j
  rw [← hform, hz, LinearMap.zero_apply, LinearMap.zero_apply]

include hmetric htwo hzero in
/-- All thirteen nonlinear sewing equations on arbitrary localized states. -/
theorem localized_symplecticCoefficient (r : Fin (rowCount X))
    (hrow : ∀ i j, η.form (Pi.single i 1)
      (S.coefficient (row X r).power.val (row X r).beta (Pi.single j 1)) = endpoint X r i j)
    (a b : Index X → Coefficient) :
    S.symplecticCoefficient (row X r).power.val (row X r).beta a b = 0 :=
  zero_of_basis S _ _ (localized_symplecticCoefficient_basis S hmetric htwo hzero r hrow) a b

end

noncomputable section

variable {X : SurfaceTarget} {C : StableCurveCohomology Coefficient}
  {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
  {M : StableMapDescendants Ω} {I : StableCurveIntegration C}
  (U : UnstableDescendantConventions M I)
  (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
  (htwo : ∀ (m : Fin 3) (d : Direction X) i j,
    U.invariant 0 (Fin 2) (generator X d) ![0, m.val] ![Pi.single i 1, Pi.single j 1] =
      paired X m d i j)

private theorem inactive (p : ℕ) (b : X.Curve) (h : ¬(p = 0 ↔ b = 0)) :
    U.calibrationCoefficient p b = 0 := by
  cases p with
  | zero =>
    exact U.calibrationCoefficient_zero_power b (fun hb ↦ h ⟨fun _ ↦ hb, fun _ ↦ rfl⟩)
  | succ p =>
    have hb : b = 0 := by by_contra hn; exact h (by simp only [Nat.succ_ne_zero, hn])
    rw [hb, U.calibrationCoefficient_zero_class]

include hmetric htwo in
/-- At this composite class the geometric calibration satisfies the actual coefficient
of S(-z)*S(z) on the toric basis, under identification of the metric, the primitive
two-point descendants and the single native endpoint matrix. -/
theorem descendant_symplecticCoefficient_basis (r : Fin (rowCount X))
    (hrow : ∀ i j, U.invariant 0 (Fin 2) (row X r).beta ![0, (row X r).power.val - 1]
      ![Pi.single i 1, Pi.single j 1] = endpoint X r i j) (i j : Index X) :
    U.twoPointCalibration.symplecticCoefficient (row X r).power.val (row X r).beta
      (Pi.single i 1) (Pi.single j 1) = 0 := by
  apply localized_symplecticCoefficient_basis U.twoPointCalibration hmetric _ (inactive U) r _ i j
  · intro m d k l
    exact (U.calibrationCoefficient_pairing m.val (generator X d) _ _).trans (htwo m d k l)
  · intro k l
    have hpow : (row X r).power.val = ((row X r).power.val-1)+1 := by
      cases h : (row X r).power <;> rfl
    rw [hpow]
    exact (U.calibrationCoefficient_pairing _ _ _ _).trans (hrow k l)

include hmetric htwo in
/-- Finite nonprimitive symplectic compatibility holds for arbitrary equivariant states. -/
theorem descendant_symplecticCoefficient (r : Fin (rowCount X))
    (hrow : ∀ i j, U.invariant 0 (Fin 2) (row X r).beta ![0, (row X r).power.val - 1]
      ![Pi.single i 1, Pi.single j 1] = endpoint X r i j) (a b : Index X → Coefficient) :
    U.twoPointCalibration.symplecticCoefficient (row X r).power.val (row X r).beta a b = 0 :=
  zero_of_basis U.twoPointCalibration _ _
    (descendant_symplecticCoefficient_basis U hmetric htwo r hrow) a b

end
end AxiomaticGW.GKM.CalibrationSewing
