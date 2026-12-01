/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEdgeBivector
public import AxiomaticGW.Tautological.WDVV
public import AxiomaticGW.Tautological.KappaRealization

/-!
# The codimension-one four-point graph action at primitive Novikov degree

In the unnormalized projector basis, the inverse loop contributes a minus sign at
each cotangent leg. The translation contributes one kappa class. A node uses the
constant flag coefficient and two three-point vertices. The three possible splits
are the marked WDVV columns and have trivial graph automorphisms. These conventions
give the primitive correction in Definitions 2.2 and 2.13 of Pandharipande–Pixton–Zvonkine.

The output retains all eight formal strata over the two-character coefficient field.
Their common degree-one normalization on the four-point rational moduli space gives
a symmetric fourth difference of the four input restrictions.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open Matrix EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
noncomputable section

/-- One forgotten squared cotangent insertion, four marked cotangent insertions,
and the three labelled rational boundary channels. -/
def strata : Fin 8 → TautologicalStratum 0 (Fin 4) :=
  let psi (k : Fin 4) := TautologicalStratum.oneVertex 0 (Fin 4) WDVV.stableArity 0
    (Pi.single k 1)
  ![.kappaGenerator 0 (Fin 4) WDVV.stableArity 1, psi 0, psi 1, psi 2, psi 3,
    WDVV.columns 0, WDVV.columns 1, WDVV.columns 2]

theorem strata_codimension (k : Fin 8) : (strata k).codimension = 1 := by
  fin_cases k
  · exact TautologicalStratum.kappaGenerator_codimension _ _ _ _
  all_goals first
    | exact WDVV.graph_codimension _
    | change (TautologicalStratum.oneVertex _ _ _ _ _).codimension = _
      rw [TautologicalStratum.oneVertex_codimension]
      decide +kernel

variable (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)

/-- Lowered linear loop coefficient for the two endpoint colours. -/
def kernel (i j : Index X) : Coefficient :=
  ((request X).euler i)⁻¹ * PrimitiveLoopTranslation.withTranslation X d u i j

theorem kernel_symm (i j : Index X) : kernel X d u i j = kernel X d u j i := by
  have h := congrFun (congrFun (PrimitiveLoopTranslation.selfAdjoint X d u) i) j
  simpa only [kernel, diagonal_mul, mul_diagonal, transpose_apply,
    mul_comm (PrimitiveLoopTranslation.withTranslation _ _ _ j i)] using h

/-- The node coefficient is the edge bivector contracted with both vertex metrics. -/
theorem kernel_eq_edge (U : Direction X → Index X → Coefficient) (i j : Index X) :
    kernel X d (U d) i j =
      ((request X).euler i)⁻¹ * ((request X).euler j)⁻¹ *
        (PrimitiveEdgeBivector.flagCoefficient X 0 0 U i j).snd d := by
  rw [PrimitiveEdgeBivector.flagCoefficient_direction, SemisimpleCalibration.request_eq]
  have he := (SemisimpleCalibration.presentation X).euler_ne j
  rw [SemisimpleCalibration.request_eq] at he
  simp only [Nat.reduceAdd, pow_zero, one_mul, PrimitiveTaylorTranslation.first_order, kernel,
    mul_assoc, inv_mul_cancel_left₀ he]

/-- The two endpoint restrictions at each of the four labelled markings. For each
split the first marking stays on the left vertex and its partner follows the WDVV order. -/
def factors (l r : Fin 4 → Coefficient) : Fin 8 → Coefficient :=
  ![l 0*l 1*l 2*l 3, -(r 0*l 1*l 2*l 3), -(l 0*r 1*l 2*l 3),
    -(l 0*l 1*r 2*l 3), -(l 0*l 1*l 2*r 3),
    l 0*l 1*r 2*r 3, l 0*r 1*l 2*r 3, l 0*r 1*r 2*l 3]

variable (v : Fin 4 → Index X → Coefficient)

/-- The contribution on each of the eight original graph presentations. -/
def weight (k : Fin 8) : Coefficient :=
  ∑ i, ∑ j, kernel X d u i j * factors (fun n ↦ v n i) (fun n ↦ v n j) k

/-- A finite equivariant linear combination of decorated stable graphs. -/
def expression : TautologicalStratum 0 (Fin 4) →₀ Coefficient :=
  ∑ k, Finsupp.single (strata k) (weight X d u v k)

/-- Every graph with a nonzero coefficient is a divisor in the labelled four-point space. -/
theorem support_codimension {s : TautologicalStratum 0 (Fin 4)}
    (hs : s ∈ (expression X d u v).support) : s.codimension = 1 := by
  by_contra h
  have hn (k : Fin 8) : strata k ≠ s := fun e ↦ h (e ▸ strata_codimension k)
  have hz : expression X d u v s = 0 := by
    classical
    rw [expression, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ Finsupp.single_eq_of_ne' (hn k)
  exact Finsupp.mem_support_iff.mp hs hz

/-- The degree functional assigning one to each of the eight normalized divisor graphs. -/
def degree : Coefficient :=
  Finsupp.linearCombination Coefficient (fun _ ↦ (1 : Coefficient)) (expression X d u v)

private theorem factors_swap (l r : Fin 4 → Coefficient) :
    (∑ k, factors l r k) + (∑ k, factors r l k) =
      (l 0-r 0) * (l 1-r 1) * (l 2-r 2) * (l 3-r 3) := by
  simp [factors, Fin.sum_univ_succ]
  ring

/-- After degree normalization the four leg terms, translation, and three boundary
channels combine into a fourth difference. The factor two counts ordered endpoints. -/
theorem two_mul_degree :
    2 * degree X d u v =
      ∑ i, ∑ j, kernel X d u i j * (v 0 i-v 0 j) * (v 1 i-v 1 j) *
        (v 2 i-v 2 j) * (v 3 i-v 3 j) := by
  let row (i j : Index X) := ∑ k, factors (fun n ↦ v n i) (fun n ↦ v n j) k
  have hd : degree X d u v = ∑ i, ∑ j, kernel X d u i j * row i j := by
    simp only [degree, expression, map_sum, Finsupp.linearCombination_single, smul_eq_mul,
      mul_one, weight, row, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hs : (∑ i, ∑ j, kernel X d u i j * row j i) = degree X d u v := by
    rw [hd, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [kernel_symm X d u]
  rw [two_mul, congrArg₂ (· + ·) hs.symm hd]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add]
  have h := factors_swap (fun n ↦ v n j) (fun n ↦ v n i)
  dsimp only [row]
  rw [h]
  ring

/-- The unordered product form exposes the complete permutation symmetry. -/
theorem two_mul_degree_prod :
    2 * degree X d u v = ∑ i, ∑ j, kernel X d u i j * ∏ n, (v n i - v n j) := by
  rw [two_mul_degree]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.prod_univ_four, mul_assoc]

/-- A flat unit in any labelled slot makes the codimension-one degree zero. -/
theorem unit_degree (k : Fin 4) (hk : v k = 1) : degree X d u v = 0 := by
  have hz (i j : Index X) : ∏ n, (v n i - v n j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; exact sub_self 1)
  have h := two_mul_degree_prod X d u v
  simp only [hz, mul_zero, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- Reordering the four markings preserves the degree of the transformed class. -/
theorem degree_relabel (e : Equiv.Perm (Fin 4)) : degree X d u (v ∘ e) = degree X d u v := by
  apply mul_left_cancel₀ (show (2 : Coefficient) ≠ 0 by norm_num)
  rw [two_mul_degree_prod, two_mul_degree_prod]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (kernel X d u i j * ·) (Equiv.prod_comp e (fun k ↦ v k i - v k j))

/-- The diagonal freedom in the linear loop cannot change this four-point degree. -/
theorem degree_translation (u' : Index X → Coefficient) : degree X d u v = degree X d u' v := by
  apply mul_left_cancel₀ (show (2 : Coefficient) ≠ 0 by norm_num)
  rw [two_mul_degree, two_mul_degree]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j
    simp only [sub_self, mul_zero]
  · have entry (w : Index X → Coefficient) :=
      ((PrimitiveLoopTranslation.eq_iff X d w _).mp rfl).1 i j h
    rw [kernel, kernel, entry u, entry u']

end
end AxiomaticGW.GKM.PrimitiveFourPoint
