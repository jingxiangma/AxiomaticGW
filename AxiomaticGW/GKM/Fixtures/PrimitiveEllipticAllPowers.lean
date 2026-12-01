/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticHigher

/-! # One-marked primitive elliptic descendants at every higher power

Two successive geometric two-point columns suffice. Each column is computed
in the full character field from the actual unramified rational fixed loci and
returned to the toric basis. The genus-one class input has degree zero in the
curve variables, independently of the requested positive primitive class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveEllipticAllPowers
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open PrimitiveCalibrationPowers CalibrationSpectrum Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) (d : Direction X)

/-- The two-point fixed-locus matrix at arbitrary power, lowered at both markings. -/
def fixedMatrix (m : ℕ) : Matrix (Index X) (Index X) Coefficient :=
  fun i j ↦ localization X d 0 m (Pi.single i 1) (Pi.single j 1)

/-- Return from fixed projectors to the original two toric markings. -/
def toric (m : ℕ) : Matrix (Index X) (Index X) Coefficient :=
  pull (request X).restrictions (fixedMatrix X d m)

theorem fixedMatrix_entry (m : ℕ) (i j : Index X) :
    fixedMatrix X d m i j = (gap X d i j)^m * fixedPaired X 0 d i j := by
  rw [fixedMatrix, all_powers, primary, pow_zero, one_mul]

theorem toric_native (m : Fin 3) : toric X d m.val = paired X m d := by
  have hF : fixedMatrix X d m.val = fixedPaired X m d := by
    funext i j
    have he := (accepted X).euler_ne_zero i
    rw [(accepted X).euler_eq] at he
    apply mul_left_cancel₀ he
    rw [fixedMatrix, raised_coefficient, pow_zero, one_mul, ← native_infinity]
    rfl
  have hP : (tables X).inverse * (request X).restrictions = 1 := by
    rw [← (accepted X).restrictions_eq, (accepted X).inverse_restrictions]
  rw [toric, hF, fixedPaired, pull, pull]
  calc
    _ = ((tables X).inverse * (request X).restrictions).transpose * paired X m d *
        ((tables X).inverse * (request X).restrictions) := by
      simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hP, transpose_one, one_mul, mul_one]

/-- The raised attaching state of the geometric one-edge calculation. -/
def column (m : ℕ) (j : Index X) : Index X → Coefficient :=
  (tables X).inverseMetric *ᵥ (toric X d m).col j

/-- At the attaching vertex, the inverse metric raises the fixed-point node
by its Euler character. No inverse change-of-basis table remains in this formula. -/
theorem restrict_column (m : ℕ) (j : Index X) :
    (request X).restrictions *ᵥ column X d m j =
      (Matrix.diagonal (request X).euler * fixedMatrix X d m) *ᵥ
        (request X).restrictions.col j := by
  let P := (request X).restrictions
  let V := (tables X).inverse
  have hinv : P * V = 1 := by
    simpa only [P, V, ← (accepted X).restrictions_eq] using (accepted X).restrictions_inverse
  have ht : V.transpose * P.transpose = 1 := by
    rw [← transpose_mul, hinv, transpose_one]
  have hi : (tables X).inverseMetric = V * diagonal (request X).euler * V.transpose := by
    rw [(accepted X).inverseMetric_eq, (accepted X).euler_eq]
  have hcol : (toric X d m).col j = P.transpose *ᵥ (fixedMatrix X d m *ᵥ P.col j) := by
    change ((P.transpose * fixedMatrix X d m) * P).col j = _
    rw [Matrix.mul_assoc]
    rfl
  rw [column, hcol, hi]
  change P *ᵥ _ = _
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, one_mul,
    mulVec_mulVec, Matrix.mul_assoc, ht, mul_one, mulVec_mulVec]

/-- Summing one fixed projector insertion against its coordinates recovers
the original insertion at either end, including the two coincident placements. -/
private theorem sum_first (p q : ℕ) (a b : Index X → Coefficient) :
    ∑ i, a i * localization X d p q (Pi.single i 1) b = localization X d p q a b := by
  unfold localization
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : PrimitiveCalibrationEdges.Active X d t
  · simp only [if_pos h]
    let v := (presentation X).pairs t
    let w := PrimitiveCalibrationEdges.tangent X t
    let E := (presentation X).weights d t * w
    have lin (l r : Coefficient) : placements E w p q l r (b v.left) (b v.right) =
        l * (E * (b v.right * (-w)^p * w^q - b v.left * 0^p * 0^q)) +
        r * (E * (b v.left * w^p * (-w)^q - b v.right * 0^p * 0^q)) := by
      unfold placements
      ring
    change (∑ i, a i * placements E w p q ((Pi.single i 1 : Index X → Coefficient) v.left)
      ((Pi.single i 1 : Index X → Coefficient) v.right) (b v.left) (b v.right)) =
        placements E w p q (a v.left) (a v.right) (b v.left) (b v.right)
    simp only [lin, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]

private theorem swap (p q : ℕ) (a b : Index X → Coefficient) :
    localization X d p q a b = localization X d q p b a := by
  unfold localization
  apply Finset.sum_congr rfl
  intro t _
  split_ifs
  · unfold placements
    ring
  · rfl

/-- Contract any fixed-point main functional with an attaching column. The two
sums over projectors reduce to the original four placements per admissible wall. -/
theorem contraction (m : ℕ) (j : Index X) (a : Index X → Coefficient) :
    (∑ i, ((request X).restrictions *ᵥ column X d m j) i * a i) =
      localization X d 0 m (fun i ↦ (request X).euler i * a i)
        ((request X).restrictions.col j) := by
  let b := (request X).restrictions.col j
  have inner (i : Index X) : (fixedMatrix X d m *ᵥ b) i =
      localization X d 0 m (Pi.single i 1) b := by
    rw [swap, ← sum_first X d m 0 b]
    change (∑ k, fixedMatrix X d m i k * b k) = _
    apply Finset.sum_congr rfl
    intro k _
    rw [fixedMatrix, swap X d 0 m, mul_comm]
  rw [restrict_column, ← mulVec_mulVec, ← sum_first X d 0 m (fun i ↦ (request X).euler i * a i)]
  apply Finset.sum_congr rfl
  intro i _
  change (diagonal (request X).euler *ᵥ (fixedMatrix X d m *ᵥ b)) i * a i = _
  rw [mulVec_diagonal, inner]
  ring

/-- The two residual degree-zero elliptic ancestors on successive columns. -/
def value (m : ℕ) (j : Index X) : Coefficient :=
  EllipticClassicalReplay.cotangent X ((request X).restrictions *ᵥ column X d m j) +
    EllipticClassicalReplay.primary X ((request X).restrictions *ᵥ column X d (m+1) j)

theorem column_native (m : Fin 3) (j : Index X) :
    column X d m.val j = (raised X m d).col j := by
  rw [column, toric_native, raised]
  rfl

theorem value_native (m : Fin 2) (j : Index X) :
    value X d m.val j = PrimitiveElliptic.higher X d m j := by
  rw [value, ← Fin.val_castSucc m, column_native,
    show m.castSucc.val + 1 = m.succ.val by rfl, column_native, PrimitiveElliptic.higher]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- Raising the two-point fixed-locus sum yields the geometric attaching state
whenever virtual localization identifies its lowered column. -/
theorem calibration_of_localization (U : UnstableDescendantConventions M I) (k : ℕ) (j : Index X)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ i, U.invariant 0 (Fin 2) (generator X d) ![0, k]
      ![Pi.single i 1, Pi.single j 1] = toric X d k i j) :
    U.calibrationCoefficient (k+1) (generator X d) (Pi.single j 1) = column X d k j := by
  apply Ω.pairing.toDual.injective
  apply (Pi.basisFun Coefficient (Index X)).ext
  intro i
  rw [Pi.basisFun_apply, Ω.pairing.toDual_apply, Ω.pairing.toDual_apply,
    Ω.pairing.isSymm.eq _ (Pi.single i 1), Ω.pairing.isSymm.eq _ (Pi.single i 1),
    U.calibrationCoefficient_pairing, hloc, hmetric, column, mulVec_mulVec,
    (accepted X).metric_mul_inverse, one_mulVec, Matrix.col_apply]

/-- Stable-map interpretation at power m+2. The virtual localization comparison
is needed only for the two adjacent genus-zero two-point matrices. -/
theorem geometric (K : RationalTailIntersection G T P) (m : ℕ) (j : Index X)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hlocalization : ∀ k ∈ ({m, m+1} : Finset ℕ), ∀ i,
      U.invariant 0 (Fin 2) (generator X d) ![0, k] ![Pi.single i 1, Pi.single j 1] =
        toric X d k i j)
    (hclassical : ∀ a, Ω.omega 1 (Fin 1) stableArity 0 (fun _ ↦ a) =
      EllipticClassicalDiagonal.classValue X F N P (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions *ᵥ a)) :
    M.invariant I 1 (Fin 1) stableArity (generator X d) (fun _ ↦ m+2)
      (fun _ ↦ Pi.single j 1) = value X d m j := by
  have hc (k : ℕ) (h : k ∈ ({m, m+1} : Finset ℕ)) :
      U.calibrationCoefficient (k+1) (generator X d) (Pi.single j 1) = column X d k j := by
    exact calibration_of_localization X d U k j hmetric (hlocalization k h)
  rw [K.elliptic_high_descendant (PrimitiveElliptic.tail_splittings d) stableArity m,
    hc m (Finset.mem_insert_self ..),
    hc (m+1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
    Ω.ancestorInvariant_apply, Ω.ancestorInvariant_apply, hclassical, hclassical,
    PsiClasses.monomial_zero, mul_one, value]
  simp only [PsiClasses.monomial, Fin.prod_univ_one, pow_one]
  rw [mul_comm, (EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp vol).2,
    (EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp vol).1]

end AxiomaticGW.GKM.PrimitiveEllipticAllPowers
