/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveLegSum
public import AxiomaticGW.Tautological.LegPsiRealization

/-! # Realizing the marked-leg variation

Reindex each positive external power before realizing the remaining graph.
The original bound on total codimension leaves the smaller bound on the
classical contribution. Only the one-factor cotangent compatibility of
the realization is required.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalPrimitiveLegRealization

open GiventalPrimitiveLegSum (power lowerStratum addLegPsi_lowerStratum reindex)
open TautologicalStratum (boundedStrata mem_boundedStrata)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

private theorem range_eq {g N : ℕ} (x : TautologicalStratum g (Fin 1))
    (hx : x ∈ boundedStrata (Fin 1) g N) :
    Finset.range (power x) = (Finset.range N).filter (fun l ↦ l + 1 ≤ power x) := by
  have hd := (lowerStratum x (power x)).addLegPsi_codimension (fun _ ↦ power x)
  rw [addLegPsi_lowerStratum x _ le_rfl, Fin.sum_univ_one] at hd
  rw [mem_boundedStrata] at hx
  ext l
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  omega

/-- The positive leg convolution on the original strata equals multiplication
by each cotangent power on the corresponding smaller bounded sum. -/
theorem sum (N g : ℕ) (Z : StrataRealization C g (Fin 1)) (P : PsiClasses C)
    (h : StableArity g (Fin 1)) (hZ : Z.LegPsiCompatible P h)
    (f : TautologicalStratum g (Fin 1) → K) (u : ℕ → K) :
    (∑ x ∈ boundedStrata (Fin 1) g N,
      (∑ l ∈ Finset.range (power x), u (l + 1) * f (lowerStratum x (l + 1))) •
        Z.map (StrataModule.basis x)) =
      ∑ l ∈ Finset.range N, u (l + 1) • (P.psi g (Fin 1) h 0 ^ (l + 1) *
        ∑ y ∈ boundedStrata (Fin 1) g (N - (l + 1)), f y • Z.map (StrataModule.basis y)) := by
  let F (r : ℕ) (y x : TautologicalStratum g (Fin 1)) :=
    (u r * f y) • Z.map (StrataModule.basis x)
  trans ∑ x ∈ boundedStrata (Fin 1) g N, ∑ l ∈ Finset.range N,
    if l + 1 ≤ power x then F (l + 1) (lowerStratum x (l + 1)) x else 0
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_smul, range_eq x hx, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [reindex g N (l + 1) (Finset.mem_range.mp hl) (F (l + 1)),
    Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [F]
  rw [Z.map_addLegPsi P h hZ, PsiClasses.monomial, Fin.prod_univ_one, mul_smul,
    mul_smul_comm, mul_comm (Z.map _)]

end AxiomaticGW.GKM.GiventalPrimitiveLegRealization
