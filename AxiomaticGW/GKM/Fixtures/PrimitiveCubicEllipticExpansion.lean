/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPrecision
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNode

/-! # The elliptic flags as a divided difference

Split the order of the infinitesimal operator between the two node
powers. The second branch carries the alternating sign. Both remaining
classical factors can then be completed to their full elliptic sums.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticExpansion

open EquivariantCoefficients (Coefficient)
open GiventalEllipticPair (Pair)
open GiventalNodeLeg (power)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush)
open PrimitiveCubicEllipticOrbits (sources)
open PrimitiveCubicEllipticPowers (lower shift reindex realize)
open PrimitiveCubicEllipticPrecision (through_two)
open TautologicalStratum (boundedStrata)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (P : PsiClasses C) (S : SeparatingPushforward C I)
    (M : StrataRealization C 1 (Option (Fin 1))) (B : StrataRealization C 1 (Option (Fin 0)))
    (hM : M.LegPsiCompatible P markedStable) (hB : B.LegPsiCompatible P unmarkedStable)
    (u : ℕ → Coefficient) (f : TautologicalStratum 1 (Option (Fin 1)) → Coefficient)
    (k : TautologicalStratum 1 (Option (Fin 0)) → Coefficient)

local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "ψL" => P.psi 1 _ markedStable none
local notation "ψR" => P.psi 1 _ unmarkedStable none
local notation "leftSum" =>
  ∑ x ∈ boundedStrata (Option (Fin 1)) 1 3, f x • M.map (basis x)
local notation "rightSum" =>
  ∑ y ∈ boundedStrata (Option (Fin 0)) 1 3, k y • B.map (basis y)

/-- A single term of the two-flag convolution. The first pair indexes
the classical weights and the second indexes the geometric source. -/
def term (l r : ℕ) (p q : Pair) : C.H 2 (Fin 1) :=
  (u (l + r + 1) * (-1) ^ r * (f p.1 * k p.2)) •
    separatingPush S (M.map (basis q.1) ⊗ₜ[Coefficient] B.map (basis q.2))

include hM hB in
private theorem split (m : Fin 3) (r : ℕ) (hr : r ≤ m.val) :
    (∑ p ∈ sources (2 - m.val),
      term S M B u f k (m.val - r) r p (shift p (m.val - r) r)) -
      u (m.val + 1) • ((-1 : Coefficient) ^ r • separatingPush S
        ((ψL ^ (m.val - r) * (leftSum)) ⊗ₜ[Coefficient] (ψR ^ r * (rightSum)))) ∈ top := by
  have h := through_two P S M B (m.val - r) r (by omega) f k
  rw [Nat.sub_add_cancel hr] at h
  have ht := (top).smul_mem (u (m.val + 1) * (-1 : Coefficient) ^ r) h
  rw [smul_sub, Finset.smul_sum] at ht
  simp only [term, shift, realize M P markedStable hM, realize B P unmarkedStable hB,
    Nat.sub_add_cancel hr, mul_smul] at ht ⊢
  exact ht

include hM hB in
/-- Equality through order three of the signed convolution with the
normalized node class for a single ordered pair of projectors. -/
theorem through_three :
    (∑ p ∈ sources 2, ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
        term S M B u f k l r (lower p l r) p) -
      (∑ m : Fin 3, u (m.val + 1) • PrimitiveCubicNode.node P S (leftSum) (rightSum) m) ∈ top := by
  rw [reindex 2 (term S M B u f k), ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [PrimitiveCubicNode.node, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun r hr ↦ split P S M B hM hB u f k m r
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

end AxiomaticGW.GKM.PrimitiveCubicEllipticExpansion
