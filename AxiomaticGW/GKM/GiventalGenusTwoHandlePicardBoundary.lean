/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandlePicard

/-! # The two elliptic separating divisors in the genus-two Picard pullback

The marked or the unmarked elliptic vertex can carry the second node.
Adjunction with the mixed transverse correspondence gives both divisor classes
on the elliptic normalization, each with coefficient one.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandlePicard

open LoopSeparatingGysin GiventalGenusTwoHandle PsiBoundaryExpansion
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- The two separating divisors in the one-marked loop normalization. -/
def ellipticSeparating (F : SeparatingPushforward C I) : C.H 1 LoopLabels :=
  leftOtherTransport C (F.push 0 1 LoopLabels (Fin 0) leftStable unmarkedStable 1) +
    rightOtherTransport C (F.push 1 0 (Fin 1) RightLabels markedStable rightStable 1)

private theorem integral_left (z : C.H 1 LoopLabels) :
    I.tensorIntegral 1 1 _ _ markedStable unmarkedStable (leftPush N (leftOtherPull C z)) =
      I.tensorIntegral 0 1 _ _ leftStable unmarkedStable
        (C.separating 0 1 LoopLabels (Fin 0) leftStable unmarkedStable
          ((leftOtherTransport C).symm z)) := by
  unfold leftOtherPull
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  generalize C.separating 0 1 LoopLabels (Fin 0) _ _ ((leftOtherTransport C).symm z) = w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, leftPush, TensorProduct.map_tmul,
      AlgHom.id_apply, AlgEquiv.coe_toAlgHom, LinearMap.id_coe, id_eq,
      StableCurveIntegration.tensorIntegral_tmul, N.integrate_push, I.integrate_rename]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem integral_right (z : C.H 1 LoopLabels) :
    I.tensorIntegral 1 1 _ _ markedStable unmarkedStable (rightPush N (rightOtherPull C z)) =
      I.tensorIntegral 1 0 _ _ markedStable rightStable
        (C.separating 1 0 (Fin 1) RightLabels markedStable rightStable
          ((rightOtherTransport C).symm z)) := by
  unfold rightOtherPull
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  generalize C.separating 1 0 (Fin 1) RightLabels _ _ ((rightOtherTransport C).symm z) = w
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, rightPush, TensorProduct.map_tmul,
      AlgHom.id_apply, AlgEquiv.coe_toAlgHom, LinearMap.id_coe, id_eq,
      StableCurveIntegration.tensorIntegral_tmul, N.integrate_push, I.integrate_rename]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem pair_relabelled {a b : ℕ} {S T V : Type} [Fintype S] [Fintype T] [Fintype V]
    (h : StableArity a (Option S)) (k : StableArity b (Option T))
    (v : StableArity (a + b) V) (e : S ⊕ T ≃ V) (z : C.H (a + b) V) :
    let f := C.rename (a + b) _ _ (h.separating k) v e
    I.integrate (a + b) V v (f (F.push a b S T h k 1) * z) =
      I.tensorIntegral a b _ _ h k (C.separating a b S T h k (f.symm z)) := by
  dsimp only
  let f := C.rename (a + b) _ _ (h.separating k) v e
  have he : f (F.push a b S T h k 1) * z = f (f.symm z * F.push a b S T h k 1) := by
    rw [map_mul, AlgEquiv.apply_symm_apply, mul_comm]
  rw [he, I.integrate_rename]
  simpa only [mul_one] using F.integrate_mul_push a b S T h k (f.symm z) 1

/-- Evaluate both elliptic separating divisors directly on their component normalizations. -/
theorem ellipticSeparating_components (z : C.H 1 LoopLabels) :
    I.integrate 1 _ loopStable (ellipticSeparating F * z) =
      I.tensorIntegral 0 1 _ _ leftStable unmarkedStable
          (C.separating 0 1 LoopLabels (Fin 0) leftStable unmarkedStable
            ((leftOtherTransport C).symm z)) +
        I.tensorIntegral 1 0 _ _ markedStable rightStable
          (C.separating 1 0 (Fin 1) RightLabels markedStable rightStable
            ((rightOtherTransport C).symm z)) := by
  rw [ellipticSeparating, add_mul, map_add]
  exact congrArg₂ (· + ·)
    (pair_relabelled (F := F) leftStable unmarkedStable loopStable leftOtherLabels z)
    (pair_relabelled (F := F) markedStable rightStable loopStable rightOtherLabels z)

/-- Each transverse term in the mixed correspondence is adjoint to a separating
divisor with coefficient one on the elliptic normalization. -/
theorem ellipticSeparating_pair (z : C.H 1 LoopLabels) :
    I.integrate 1 _ loopStable (ellipticSeparating F * z) =
      I.tensorIntegral 1 1 _ _ markedStable unmarkedStable
        (leftPush N (leftOtherPull C z) + rightPush N (rightOtherPull C z)) := by
  rw [ellipticSeparating_components, map_add, integral_left, integral_right]

/-- Before any duality assumption, the three explicit elliptic divisors give
the same evaluation as the genus-two Picard expression against every test class. -/
theorem picard_boundary_pair (G : MixedGysinCompatible N) (z : C.H 1 LoopLabels) :
    I.integrate 1 _ loopStable (picardValue F N * z) =
      I.integrate 1 _ loopStable (((algebraMap ℚ R (5 / 6)) • LoopSquareGysin.doublePush N 1 -
        (algebraMap ℚ R 4) • ellipticSeparating F) * z) := by
  rw [picardValue_pair G, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ellipticSeparating_pair (N := N)]

/-- If the elliptic normalization pairing separates classes, the all-arity
formula uses just elliptic and rational boundary gluings before section descent. -/
theorem raw_transverse_picard (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (L : C.H 2 (Fin 1))
    (hD : (algebraMap ℚ R 20) • L = loopPush N 1 + (algebraMap ℚ R 4) • separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C L =
      (algebraMap ℚ R (1 / 24)) • LoopSquareGysin.doublePush N 1) (G : MixedGysinCompatible N)
    (dual : Function.Injective (fun x : C.H 1 LoopLabels ↦
      fun z ↦ I.integrate 1 _ loopStable (x * z))) (S : Type) [Fintype S] :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) 1) =
      basePull C S (sectionRestriction I
        ((algebraMap ℚ R (5 / 6)) • LoopSquareGysin.doublePush N 1 -
          (algebraMap ℚ R 4) • ellipticSeparating F)) := by
  apply (raw_irreducible B H vol L hD hL S).trans
  apply congrArg (basePull C S)
  apply congrArg (sectionRestriction I)
  exact dual (funext (picard_boundary_pair G))

end AxiomaticGW.GKM.GiventalGenusTwoHandlePicard
