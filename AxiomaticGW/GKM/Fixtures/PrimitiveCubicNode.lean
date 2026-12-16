/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.LoopSeparatingGysin
public import AxiomaticGW.GKM.GenusTwoLocalizationClass

/-! # The ordered elliptic split of a marked genus-two node

The left elliptic curve retains the marking. Both node branches are
labelled `none`. Projection places the original cotangent insertion on
the left factor before the two component integrals are multiplied.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicNode

open LoopSeparatingGysin
open GenusTwoLocalizationClass (stable)
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    (P : PsiClasses C) (S : SeparatingPushforward C I)
    (x : C.H 1 (Option (Fin 1))) (y : C.H 1 (Option (Fin 0))) (m : Fin 3)

/-- Push the divided difference of order `m+1` along the separating gluing.
The right branch carries the alternating sign. -/
def node : C.H 2 (Fin 1) :=
  ∑ l ∈ Finset.range (m.val + 1), ((-1 : R) ^ l) • separatingPush S
    ((P.psi 1 _ markedStable none ^ (m.val - l) * x) ⊗ₜ[R]
      (P.psi 1 _ unmarkedStable none ^ l * y))

private theorem integrate_split :
    I.integrate 2 (Fin 1) (stable 1)
      (P.psi 2 _ (stable 1) 0 * separatingPush S (x ⊗ₜ[R] y)) =
      I.integrate 1 _ markedStable (P.psi 1 _ markedStable (some 0) * x) *
        I.integrate 1 _ unmarkedStable y := by
  have h := P.rename_psi 2 _ _ (markedStable.separating unmarkedStable)
    (stable 1) (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1) (.inl 0)
  rw [show (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1) (.inl 0) = 0 from rfl] at h
  change I.integrate 2 _ _ (_ * C.rename 2 _ _ _ _ _ (S.push 1 1 _ _ _ _ (x ⊗ₜ[R] y))) = _
  rw [← h, ← map_mul, I.integrate_rename, S.integrate_mul_push 1 1 _ _ markedStable unmarkedStable,
    P.separating_psi_left, Algebra.TensorProduct.tmul_mul_tmul, one_mul, I.tensorIntegral_tmul]

/-- Pairing the node with the old cotangent gives the signed sum of products
of the marked and unmarked elliptic integrals. -/
theorem integrate_node :
    I.integrate 2 (Fin 1) (stable 1) (P.psi 2 _ (stable 1) 0 * node P S x y m) =
      ∑ l ∈ Finset.range (m.val + 1), (-1 : R) ^ l *
        I.integrate 1 _ markedStable (P.psi 1 _ markedStable (some 0) *
          (P.psi 1 _ markedStable none ^ (m.val - l) * x)) *
        I.integrate 1 _ unmarkedStable (P.psi 1 _ unmarkedStable none ^ l * y) := by
  simp only [node, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul,
    integrate_split, mul_assoc]

end AxiomaticGW.GKM.PrimitiveCubicNode
