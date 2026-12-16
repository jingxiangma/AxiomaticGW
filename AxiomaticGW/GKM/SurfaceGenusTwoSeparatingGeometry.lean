/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleMomentsDivisors
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.CohFT.ForgetfulSeparatingKappa

/-! # Geometry of the ordered elliptic splitting of the unmarked genus-two curve

Projection and composition of the primitive pushforwards give the kappa
restriction against all tests. Separation by the tensor pairing upgrades
this to a class identity on the product of the two pointed elliptic curves.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoSeparating

open GiventalGenusTwoHandle (stable)
open GiventalEllipticTwoFrame (handleStable)
open GiventalNovikovGraphAction
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C}

local notation "s" => stable (Fin 0)
local notation "t" => handleStable
local notation "H" => C.H 1 (Option (Fin 0))
local notation "e₀" => Equiv.symm (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

/-- Pullback to the two ordered elliptic components with a flag at each node. -/
def pull (C : StableCurveCohomology K) : C.H 2 (Fin 0) →ₐ[K]
    (C.H 1 (Option (Fin 0)) ⊗[K] C.H 1 (Option (Fin 0))) :=
  (C.separating 1 1 _ _ t t).comp (C.rename 2 _ _ s (handleStable.separating t) e₀).toAlgHom

/-- The action in disjoint-union labels is transported before taking the pullback. -/
theorem pull_graphClass {B ι : Type*} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} (c : GiventalNovikovJet.Certified D E n g h R T)
    (β : B) (hb : β ∈ D.bounded E) (Z : StrataRealization C 2 (Fin 0))
    (Z' : StrataRealization C 2 (Fin 0 ⊕ Fin 0))
    (hZ : Z.RelabelCompatible Z' s (handleStable.separating t) e₀)
    (a : Fin 0 ⊕ Fin 0 → ι → NovikovSeries D K) :
    C.separating 1 1 _ _ t t (graphClass c β hb 2 Z' a) =
      pull C (graphClass c β hb 2 Z (a ∘ e₀)) := by
  letI : Algebra ℚ (GiventalNovikovEdge.Coefficients D K E) :=
    GiventalNovikovEdge.rationalAlgebra D K E
  exact congrArg (C.separating 1 1 _ _ t t)
    ((factors c).graphClass_relabel (coeffAt ⟨β, hb⟩) Z Z' _ _ _ hZ a).symm

/-- The cup product pairing on the two elliptic components separates classes. -/
abbrev TensorDual (I : StableCurveIntegration C) : Prop :=
  Function.Injective (fun x : H ⊗[K] H ↦
    fun z : H ⊗[K] H ↦ I.tensorIntegral 1 1 _ _ t t (x * z))

section Kappa

variable (U : ForgetfulPushforward C I) (P : PsiClasses C)
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Q : ForgetfulSeparatingComposition U F) (B : GluingForgetfulCompatibility F N)
    (dual : TensorDual I)

include Q B

/-- A logarithmic kappa restricts additively, tested against arbitrary
products and sums of classes on the pointed elliptic components. -/
theorem kappa_pair (m : ℕ) (z : H ⊗[K] H) :
    I.tensorIntegral 1 1 _ _ t t (pull C (P.kappa U 2 _ s m) * z) =
      I.tensorIntegral 1 1 _ _ t t
        ((P.kappa U 1 _ t m ⊗ₜ[K] (1 : H) + (1 : H) ⊗ₜ[K] P.kappa U 1 _ t m) * z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [mul_zero, mul_zero]
  | add x y hx hy => rw [mul_add, mul_add, map_add, map_add, hx, hy]
  | tmul x y =>
    simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, P.kappa_rename]
    rw [← F.integrate_mul_push, Q.kappa_mul_push P N B 1 1 _ _ t t m x y, map_add, F.integrate_push,
      F.integrate_push, add_mul, map_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]

include dual

/-- Class-valued kappa restriction by nondegeneracy on the product. -/
theorem kappa_pull (m : ℕ) :
    pull C (P.kappa U 2 _ s m) =
      P.kappa U 1 _ t m ⊗ₜ[K] (1 : H) + (1 : H) ⊗ₜ[K] P.kappa U 1 _ t m :=
  dual (funext (kappa_pair U P Q B m))

/-- The elliptic components are both too small for the second kappa. -/
theorem kappa_two_pull : pull C (P.kappa U 2 _ s 2) = 0 := by
  rw [kappa_pull U P Q B dual,
    C.eq_zero_of_dimension_lt 1 _ t 2 _ (P.kappa_degree U 1 _ t 2) (by decide),
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add]

/-- In the square, each component receives one kappa and there are two orders. -/
theorem kappa_square_pull {ξ : H} (he : P.kappa U 1 _ t 1 = ξ) :
    pull C (P.kappa U 2 _ s 1 ^ 2) = (2 : ℕ) • (ξ ⊗ₜ[K] ξ) := by
  have z : P.kappa U 1 _ t 1 * P.kappa U 1 _ t 1 = 0 :=
    C.eq_zero_of_dimension_lt 1 _ t 2 _
      (SetLike.mul_mem_graded (P.kappa_degree U 1 _ t 1) (P.kappa_degree U 1 _ t 1)) (by decide)
  rw [← he, map_pow, kappa_pull U P Q B dual, pow_two, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, z, one_mul, mul_one, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, zero_add, add_zero, two_smul]

end Kappa

/-- Operations shared with the ordered handle, together with the separating
projection hypotheses and the Picard and elliptic Hodge identifications. -/
structure Geometry (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Z : StrataRealization C 2 (Fin 0)) where
  /-- Universal-curve operations and elliptic normalizations. -/
  laws : GiventalGenusTwoHandleMoments.Geometry U F N P
  /-- Smooth stratum realizations using one and two forgotten markings. -/
  ops : GiventalGenusTwoHandleMoments.Operations U P Z
  /-- Forgetting after gluing either component. -/
  composition : ForgetfulSeparatingComposition U F
  /-- Separation by the product pairing. -/
  dual : TensorDual I
  /-- Geometric Picard relation and Mumford formula on the unmarked space. -/
  picard : GiventalGenusTwoBoundary.Picard Z
  /-- The first Hodge class splits into the two elliptic cotangents. -/
  hodge : pull C picard.hodge =
    P.psi 1 _ t none ⊗ₜ[K] (1 : H) + (1 : H) ⊗ₜ[K] P.psi 1 _ t none

end AxiomaticGW.GKM.GiventalGenusTwoSeparating
