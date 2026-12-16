/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.LoopSeparatingGysin
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticOrbits

/-! # Precision of the ordered elliptic bridge sum

The two node powers use up part of the joint source bound. Outside that
bound the separating pushforward has degree at least four, and every
degree above four vanishes on the one-marked genus-two target.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticPrecision

open EquivariantCoefficients (Coefficient)
open GiventalEllipticPair (Pair)
open LoopSeparatingGysin
open PrimitiveCubicEllipticOrbits (sources mem_sources)
open StrataModule (basis)
open TautologicalStratum (boundedStrata mem_boundedStrata)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (P : PsiClasses C) (S : SeparatingPushforward C I)
    (M : StrataRealization C 1 (Option (Fin 1))) (B : StrataRealization C 1 (Option (Fin 0)))
    (l r : ℕ)

local notation "ψL" => P.psi 1 _ markedStable none
local notation "ψR" => P.psi 1 _ unmarkedStable none

private theorem push_degree (p : Pair) :
    separatingPush S ((ψL ^ l * M.map (basis p.1)) ⊗ₜ[Coefficient]
      (ψR ^ r * B.map (basis p.2))) ∈ (C.H 2 (Fin 1)).degree
        (l + p.1.codimension + (r + p.2.codimension) + 1) := by
  simp only [separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, separatingTransport]
  apply C.rename_degree
  apply S.push_degree 1 1 (Fin 1) (Fin 0) markedStable unmarkedStable
  apply tmul_mem_tensorDegree
  · apply SetLike.mul_mem_graded _ (M.map_basis_degree p.1)
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded l
      (P.psi_degree 1 _ markedStable none)
  · apply SetLike.mul_mem_graded _ (B.map_basis_degree p.2)
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded r
      (P.psi_degree 1 _ unmarkedStable none)

/-- The joint source cutoff and the product of both complete elliptic graph
sums give the same class through target degree three, for any vertex weights. -/
theorem through_two (h : l + r ≤ 2)
    (f : TautologicalStratum 1 (Option (Fin 1)) → Coefficient)
    (k : TautologicalStratum 1 (Option (Fin 0)) → Coefficient) :
    (∑ p ∈ sources (2 - (l + r)), (f p.1 * k p.2) • separatingPush S
      ((ψL ^ l * M.map (basis p.1)) ⊗ₜ[Coefficient] (ψR ^ r * B.map (basis p.2)))) -
    separatingPush S
      ((ψL ^ l * (∑ x ∈ boundedStrata (Option (Fin 1)) 1 3, f x • M.map (basis x))) ⊗ₜ[Coefficient]
        (ψR ^ r * (∑ y ∈ boundedStrata (Option (Fin 0)) 1 3, k y • B.map (basis y)))) ∈
      (C.H 2 (Fin 1)).degree 4 := by
  classical
  let full := (boundedStrata (Option (Fin 1)) 1 3) ×ˢ (boundedStrata (Option (Fin 0)) 1 3)
  let term (p : Pair) := (f p.1 * k p.2) • separatingPush S
    ((ψL ^ l * M.map (basis p.1)) ⊗ₜ[Coefficient] (ψR ^ r * B.map (basis p.2)))
  have hs : sources (2 - (l + r)) ⊆ full := by
    intro p hp
    rw [mem_sources, Nat.le_sub_iff_add_le h] at hp
    rw [Finset.mem_product, mem_boundedStrata, mem_boundedStrata]
    omega
  have he : separatingPush S
      ((ψL ^ l * (∑ x ∈ boundedStrata (Option (Fin 1)) 1 3, f x • M.map (basis x))) ⊗ₜ[Coefficient]
        (ψR ^ r * (∑ y ∈ boundedStrata (Option (Fin 0)) 1 3, k y • B.map (basis y)))) =
      ∑ p ∈ full, term p := by
    rw [Finset.mul_sum, TensorProduct.sum_tmul]
    simp only [full, term, Finset.sum_product, Finset.mul_sum, mul_smul_comm,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
      map_sum, map_smul]
  rw [he, ← neg_sub, ← Finset.sum_sdiff_eq_sub (f := term) hs, Submodule.neg_mem_iff]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  apply Submodule.smul_mem
  have hout := (Finset.mem_sdiff.mp hp).2
  rw [mem_sources, Nat.le_sub_iff_add_le h] at hout
  have hd := push_degree P S M B l r p
  by_cases ht : l + p.1.codimension + (r + p.2.codimension) + 1 = 4
  · rw [ht] at hd
    exact hd
  rw [C.eq_zero_of_dimension_lt 2 _ HodgeDegreeOneRealization.stable _ _ hd
    (by change 4 < _; omega)]
  exact Submodule.zero_mem _

end AxiomaticGW.GKM.PrimitiveCubicEllipticPrecision
