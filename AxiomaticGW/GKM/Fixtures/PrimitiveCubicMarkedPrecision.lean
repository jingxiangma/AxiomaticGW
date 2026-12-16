/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedReduction
public import AxiomaticGW.GKM.GenusTwoLocalizationClass

/-! # Recovering the full classical vertex under cotangent multiplication

A retained external power r consumes r degrees of the packet order.
Replacing its classical source by the full degree-four Bernoulli graph
can therefore change only the untested top class. This uses the grading
of the stable curves and the actual coefficient at every retained stratum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMarkedPrecision

open EquivariantCoefficients
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open PrimitiveCubicMarkedStrata (projector classicalPart)
open GiventalGraphAction (graphClass factors)
open ClassicalBernoulliLoop (certifiedJet)
open TautologicalStratum (boundedStrata mem_boundedStrata)

variable (X : SurfaceTarget) (i : Index X) {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 2 (Fin 1)) (P : PsiClasses C)

local notation "Stratum" => TautologicalStratum 2 (Fin 1)
local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "ψ" => P.psi 2 (Fin 1) (stable 1) 0
local notation "a" => fun _ : Fin 1 ↦ Pi.single i (1 : Coefficient)

/-- The classical fixed-projector graph through the whole stable dimension. -/
def full : C.H 2 (Fin 1) :=
  graphClass (certifiedJet X 4) 2 Z a

private def weight (x : Stratum) : Coefficient :=
  (factors (certifiedJet X 4)).stratumCoefficient x a

private theorem agree (x : Stratum) (hx : x.codimension ≤ 3) :
    weight X i x = projector X i x := by
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ 3 at hx
    change (if G.1.codimension ≤ 4 then _ else _) = (if G.1.codimension ≤ 3 then _ else _)
    rw [if_pos (show G.1.codimension ≤ 4 by omega), if_pos hx]
    rfl

private theorem class_sum :
    full X i Z = ∑ x ∈ boundedStrata (Fin 1) 2 4,
      weight X i x • Z.map (StrataModule.basis x) := by
  unfold full graphClass GiventalGraphAction.Factors.graphClass
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  rw [@mem_boundedStrata (Fin 1) _ (Classical.decEq (Fin 1)), mem_boundedStrata]

/-- A homogeneous factor of degree r consumes exactly r orders of the jet. -/
theorem multiply (r : ℕ) (hr : r ≤ 3) (z : C.H 2 (Fin 1))
    (hz : z ∈ (C.H 2 (Fin 1)).degree r) :
    z * full X i Z - z * classicalPart X i Z (3 - r) ∈ top := by
  have hs : boundedStrata (Fin 1) 2 (3 - r) ⊆ boundedStrata (Fin 1) 2 4 := by
    intro x hx
    rw [mem_boundedStrata] at hx ⊢
    omega
  have ht : classicalPart X i Z (3 - r) = ∑ x ∈ boundedStrata (Fin 1) 2 (3 - r),
      weight X i x • Z.map (StrataModule.basis x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hd := (mem_boundedStrata _ _ _ _).mp hx
    rw [agree X i x (by omega)]
  rw [class_sum, ht, ← Finset.sum_sdiff (f := fun x ↦
      weight X i x • Z.map (StrataModule.basis x)) hs, mul_add, add_sub_cancel_right,
    Finset.mul_sum]
  refine Submodule.sum_mem _ fun x hx ↦ ?_
  have hd := (Finset.mem_sdiff.mp hx).2
  rw [mem_boundedStrata] at hd
  have hm := SetLike.mul_mem_graded hz (Z.map_basis_degree x)
  rw [mul_smul_comm]
  apply Submodule.smul_mem
  by_cases h : r + x.codimension = 4
  · rw [h] at hm
    exact hm
  rw [C.eq_zero_of_dimension_lt 2 _ (stable 1) _ _ hm (by change 4 < _; omega)]
  exact Submodule.zero_mem _

/-- Exact precision of the projector graph after adding r exterior powers. -/
theorem through_three (r : ℕ) (hr : r ≤ 3) :
    ψ ^ r * full X i Z - ψ ^ r * classicalPart X i Z (3 - r) ∈ top := by
  apply multiply X i Z r hr
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded r (P.psi_degree 2 _ (stable 1) 0)

/-- Before adding exterior powers only the degree-four row is omitted. -/
theorem unshifted : full X i Z - classicalPart X i Z 3 ∈ top := by
  simpa only [one_mul, Nat.sub_zero] using
    multiply X i Z 0 (by decide) 1 SetLike.GradedOne.one_mem

/-- Positive-degree factors annihilate the unknown top component of a
classical projector. Thus a comparison through degree three suffices. -/
theorem multiply_of_top {u : C.H 2 (Fin 1)} (hu : u - full X i Z ∈ top)
    (r : ℕ) (hr : r + 1 ≤ 3) (z : C.H 2 (Fin 1)) (hz : z ∈ (C.H 2 (Fin 1)).degree (r + 1)) :
    z * u - z * classicalPart X i Z (3 - (r + 1)) ∈ top := by
  have he : z * (u - full X i Z) = 0 :=
    C.eq_zero_of_dimension_lt 2 _ (stable 1) _ _ (SetLike.mul_mem_graded hz hu)
      (by change 4 < _; omega)
  rw [mul_sub, sub_eq_zero] at he
  rw [he]
  exact multiply X i Z (r + 1) hr z hz

end AxiomaticGW.GKM.PrimitiveCubicMarkedPrecision
