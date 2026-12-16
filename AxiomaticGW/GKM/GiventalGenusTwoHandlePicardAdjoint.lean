/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandlePicardBoundary

/-! # Test-class adjoints for the genus-two Picard handle

Forgetful pushforwards remove the old markings from a test class. Attaching a
three-point tail then puts the result on the one-marked loop normalization.
These operations are adjoint to the Picard descent and marking transport,
so the explicit elliptic boundary pairings apply at every arity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandlePicard

open LoopSeparatingGysin GiventalGenusTwoHandle PsiBoundaryExpansion
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

omit [Algebra ℚ R] in
private theorem pair_inverse {A D : Type*} [CommRing A] [CommRing D] [Algebra R A] [Algebra R D]
    (f : A ≃ₐ[R] D) (ia : A →ₗ[R] R) (id' : D →ₗ[R] R)
    (h : ∀ a, id' (f a) = ia a) (x : D) (y : A) :
    ia (f.symm x * y) = id' (x * f y) := by
  rw [← h (f.symm x * y), map_mul, AlgEquiv.apply_symm_apply]

private theorem newest_integral (n : ℕ) (x : C.H 1 (Flags (Fin (n + 1)))) :
    I.integrate 1 _ (flagsStable (Fin n)).option (newestFirst C n x) =
      I.integrate 1 _ (flagsStable (Fin (n + 1))) x := by
  rw [newestFirst, AlgEquiv.trans_apply, I.integrate_rename, renameOld, I.integrate_rename]

/-- Remove old markings from a numbered normalization in reverse order of addition. -/
def numberedPush (U : ForgetfulPushforward C I) :
    (n : ℕ) → C.H 1 (Flags (Fin n)) →ₗ[R] C.H 1 (Flags (Fin 0))
  | 0 => LinearMap.id
  | n + 1 => (numberedPush U n).comp
      ((U.push 1 _ (flagsStable (Fin n))).comp (newestFirst C n).toLinearMap)

/-- Push the test on a normalization with arbitrary finite labels to the two-branch base. -/
def basePush (U : ForgetfulPushforward C I) (S : Type) [Fintype S] :
    C.H 1 (Flags S) →ₗ[R] C.H 1 (Flags (Fin 0)) :=
  (numberedPush U (Fintype.card S)).comp (renameOld C (Fintype.equivFin S).symm).symm.toLinearMap

/-- Proper base pushforward is adjoint to the marking pullback. -/
theorem basePull_pair (U : ForgetfulPushforward C I) (S : Type) [Fintype S]
    (x : C.H 1 (Flags (Fin 0))) (z : C.H 1 (Flags S)) :
    I.integrate 1 _ (flagsStable S) (basePull C S x * z) =
      I.integrate 1 _ (flagsStable (Fin 0)) (x * basePush U S z) := by
  have step (n : ℕ) (y : C.H 1 (Flags (Fin n))) (v : C.H 1 (Flags (Fin (n + 1)))) :
      I.integrate 1 _ (flagsStable (Fin (n + 1))) (addOld C n y * v) =
        I.integrate 1 _ (flagsStable (Fin n))
          (y * U.push 1 _ (flagsStable (Fin n)) (newestFirst C n v)) := by
    change I.integrate 1 _ _ ((newestFirst C n).symm (C.forget 1 _ _ y) * v) = _
    rw [pair_inverse _ _ _ (newest_integral n), ← U.projection_formula, U.integrate_push]
  have num (n : ℕ) (v : C.H 1 (Flags (Fin n))) :
      I.integrate 1 _ (flagsStable (Fin n)) (numberedPull C n x * v) =
        I.integrate 1 _ (flagsStable (Fin 0)) (x * numberedPush U n v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change I.integrate 1 _ _ (addOld C n (numberedPull C n x) * v) = _
      exact (step n _ v).trans (ih _)
  let f := renameOld C (Fintype.equivFin S).symm
  have hx := num (Fintype.card S) (f.symm z)
  apply Eq.trans _ hx
  have hr := I.integrate_rename 1 _ _ (flagsStable (Fin (Fintype.card S))) (flagsStable S)
    (Fintype.equivFin S).symm.optionCongr.optionCongr (numberedPull C _ x * f.symm z)
  change I.integrate 1 _ _ (f _) = _ at hr
  rw [map_mul, AlgEquiv.apply_symm_apply] at hr
  exact hr

/-- The proper rational-tail section with its labels restored to the fixture convention. -/
def sectionPush (F : SeparatingPushforward C I) :
    C.H 1 (Flags (Fin 0)) →ₗ[R] C.H 1 LoopLabels :=
  (newestFirst C 0).symm.toLinearMap.comp (tailPush F (flagsStable (Fin 0)) none)

private theorem pair_contract {g : ℕ} {S : Type} [Fintype S] (h : StableArity g S)
    (w : C.H g S ⊗[R] C.H 0 (Option Bool)) (x : C.H g S) :
    I.integrate g S h (TensorProduct.rid R _ (((I.integrate 0 _ tailStable).lTensor _) w) * x) =
      I.tensorIntegral g 0 S _ h tailStable (w * (x ⊗ₜ[R] 1)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_mul_assoc, map_smul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, StableCurveIntegration.tensorIntegral_tmul,
      smul_eq_mul, mul_comm]
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]

/-- The section's Gysin pushforward is adjoint to restriction and integration of the
three-point factor. This projection identity holds for every normalization class. -/
theorem sectionRestriction_pair (x : C.H 1 LoopLabels) (z : C.H 1 (Flags (Fin 0))) :
    I.integrate 1 _ (flagsStable (Fin 0)) (sectionRestriction I x * z) =
      I.integrate 1 _ loopStable (x * sectionPush F z) := by
  let s : Flags (Fin 0) := none
  let h := flagsStable (Fin 0)
  let f := C.rename 1 _ _ h (tailMainStable h s) (Equiv.optionSubtypeNe s).symm
  let t := C.rename 1 _ _ ((tailMainStable h s).separating tailStable) h.option (tailLabels s)
  let y := newestFirst C 0 x
  let w := tailRestriction C h s y
  let c := TensorProduct.rid R _ (((I.integrate 0 _ tailStable).lTensor _) w)
  change I.integrate 1 _ h (f.symm c * z) =
    I.integrate 1 _ _ (x * (newestFirst C 0).symm (tailPush F h s z))
  rw [pair_inverse f _ _ (I.integrate_rename 1 _ _ h _ _), mul_comm x,
    pair_inverse _ _ _ (newest_integral 0), mul_comm (tailPush F h s z)]
  change I.integrate 1 _ _ (c * f z) = I.integrate 1 _ _ (y * tailPush F h s z)
  rw [pair_contract]
  change I.tensorIntegral 1 0 _ _ _ _ (C.separating 1 0 _ _ _ _ (t.symm y) *
      (f z ⊗ₜ[R] 1)) = I.integrate 1 _ _ (y * t (F.push 1 0 _ _ _ _ (f z ⊗ₜ[R] 1)))
  rw [← F.integrate_mul_push]
  have hr := I.integrate_rename 1 _ _ ((tailMainStable h s).separating tailStable) h.option
    (tailLabels s) (t.symm y * F.push 1 0 _ _ (tailMainStable h s) tailStable (f z ⊗ₜ[R] 1))
  change I.integrate 1 _ _ (t _) = _ at hr
  rw [map_mul, AlgEquiv.apply_symm_apply] at hr
  exact hr.symm

/-- The explicit one-mark test for a normalization with any set of old markings. -/
def picardTest (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (S : Type) [Fintype S] : C.H 1 (Flags S) →ₗ[R] C.H 1 LoopLabels :=
  (sectionPush F).comp (basePush U S)

/-- All-arity arbitrary-test reduction to the three elliptic divisors. The
marked-label push and the rational-tail push transport the test, so no
nondegeneracy condition on the genus-one cup product occurs. -/
theorem raw_picard_pair (U : ForgetfulPushforward C I) (B : GluingForgetfulCompatibility F N)
    (H : TailForgetCompatible C) (vol : I.integrate 0 (Option Bool) tailStable 1 = 1)
    (L : C.H 2 (Fin 1))
    (hD : (algebraMap ℚ R 20) • L = loopPush N 1 + (algebraMap ℚ R 4) • separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C L =
      (algebraMap ℚ R (1 / 24)) • LoopSquareGysin.doublePush N 1) (G : MixedGysinCompatible N)
    (S : Type) [Fintype S] (z : C.H 1 (Flags S)) :
    I.integrate 1 _ (flagsStable S) (C.nonseparating 1 S (stable S)
      (N.push 1 S (stable S) 1) * z) =
      I.integrate 1 _ loopStable (((algebraMap ℚ R (5 / 6)) • LoopSquareGysin.doublePush N 1 -
        (algebraMap ℚ R 4) • ellipticSeparating F) * picardTest U F S z) := by
  rw [raw_irreducible B H vol L hD hL, basePull_pair U, sectionRestriction_pair (F := F)]
  exact picard_boundary_pair G _

/-- The three lower-genus integrals of a one-marked test. The double loop
has a rational normalization. Each separating term has an elliptic and a rational factor. -/
def boundaryScalar (I : StableCurveIntegration C) (y : C.H 1 LoopLabels) : R :=
  algebraMap ℚ R (5 / 6) * I.integrate 0 _ LoopSquareGysin.doubleStable
      (C.nonseparating 0 LoopLabels loopStable y) -
    algebraMap ℚ R 4 * (I.tensorIntegral 0 1 _ _ leftStable unmarkedStable
        (C.separating 0 1 LoopLabels (Fin 0) leftStable unmarkedStable
          ((leftOtherTransport C).symm y)) +
      I.tensorIntegral 1 0 _ _ markedStable rightStable
        (C.separating 1 0 (Fin 1) RightLabels markedStable rightStable
          ((rightOtherTransport C).symm y)))

/-- Evaluate the complete genus-two bare-handle pairing by the three lower-genus
component integrals for arbitrary markings and an arbitrary normalization test. -/
theorem raw_picard_scalar (U : ForgetfulPushforward C I) (B : GluingForgetfulCompatibility F N)
    (H : TailForgetCompatible C) (vol : I.integrate 0 (Option Bool) tailStable 1 = 1)
    (L : C.H 2 (Fin 1))
    (hD : (algebraMap ℚ R 20) • L = loopPush N 1 + (algebraMap ℚ R 4) • separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C L =
      (algebraMap ℚ R (1 / 24)) • LoopSquareGysin.doublePush N 1) (G : MixedGysinCompatible N)
    (S : Type) [Fintype S] (z : C.H 1 (Flags S)) :
    I.integrate 1 _ (flagsStable S) (C.nonseparating 1 S (stable S)
      (N.push 1 S (stable S) 1) * z) = boundaryScalar I (picardTest U F S z) := by
  have loop (y : C.H 1 LoopLabels) :
      I.integrate 1 _ loopStable (LoopSquareGysin.doublePush N 1 * y) =
        I.integrate 0 _ LoopSquareGysin.doubleStable
          (C.nonseparating 0 LoopLabels loopStable y) := by
    rw [mul_comm]
    simpa only [LoopSquareGysin.doublePush, mul_one] using
      N.integrate_mul_push 0 LoopLabels loopStable y 1
  rw [raw_picard_pair U B H vol L hD hL G S z, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, loop, ellipticSeparating_components]
  rfl

end AxiomaticGW.GKM.GiventalGenusTwoHandlePicard
