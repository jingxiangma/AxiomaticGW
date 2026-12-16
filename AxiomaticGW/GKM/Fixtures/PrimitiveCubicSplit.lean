/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticLocalizationVertex
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBackground
import all Mathlib.Data.List.Sort

/-! # Separating elliptic moments in the marked genus-two background

The exponent on each branch of the node is fixed by the divided
difference. It is an ordinary marking for the elliptic source integral,
so there are no additional localization flags on either component.
The original first cotangent power is retained on the left component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicSplit

open EquivariantCoefficients EllipticHodge
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent tangent_frame tangent_ne_zero diagonal)

variable (X : SurfaceTarget) (i j : Index X)

/-- The right component has only the node marking. -/
def single (k : ℕ) : Coefficient :=
  source [k] (tangent X j 0) (tangent X j 1) Fin.elim0 nativeMoment

/-- The left component has the old marking with its first cotangent
power, followed by the node marking. -/
def pair (k : ℕ) : Coefficient :=
  source [1, k] (tangent X i 0) (tangent X i 1) Fin.elim0 nativeMoment

/-- The alternating distribution of node powers in the order-`m+1`
divided difference. The right branch contributes the sign. -/
def value (m : Fin 3) : Coefficient :=
  ∑ l ∈ Finset.range (m.val + 1), (-1) ^ l * pair X i (m.val - l) * single X j l

/-- At least two cotangent powers on the node exceed the elliptic dimension. -/
theorem single_excess (k : ℕ) (hk : 2 ≤ k) : single X j k = 0 := by
  unfold single
  apply source_zero_of_excess
  change 1 < k + 0
  omega

/-- The dilaton multiplier on a genus-one curve with one other marking is one. -/
theorem pair_eq_single (k : ℕ) : pair X i k = single X i k := by
  by_cases hk : 2 ≤ k
  · rw [single_excess X i k hk]
    unfold pair
    apply source_zero_of_excess
    change 2 < 1 + (k + 0)
    omega
  have h : ∀ n : Fin 2, ∀ r s : Fin 2,
      flagProfiles 0 [1, n.val] r s = flagProfiles 0 [n.val] r s ∧
      nativeMoment r s (Sum.elim ([1, n.val] : List ℕ).get (Fin.elim0 : Fin 0 → ℕ)) =
        nativeMoment r s (Sum.elim ([n.val] : List ℕ).get (Fin.elim0 : Fin 0 → ℕ)) := by
    decide +kernel
  unfold pair single source
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨hp, hm⟩ := h ⟨k, by omega⟩ r s
  rw [hp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Subsingleton.elim p Fin.elim0, hm]

private theorem profile : ∀ n r s : Fin 2,
    flagProfiles 0 [n.val] r s =
      if n.val + r.val + s.val = 1 then {Fin.elim0} else ∅ := by
  decide +kernel

private theorem moment : ∀ n r s : Fin 2, n.val + r.val + s.val = 1 →
    nativeMoment r s (Sum.elim ([n.val] : List ℕ).get (Fin.elim0 : Fin 0 → ℕ)) = 1 / 24 := by
  decide +kernel

private theorem single_eval (n : Fin 2) :
    single X j n.val = ∑ s : Fin 2, ∑ r : Fin 2, if n.val + r.val + s.val = 1 then
      (1 / 24 : Coefficient) * ((-1) ^ (r.val + s.val) * tangent X j 0 ^ (-(r.val : ℤ)) *
        tangent X j 1 ^ (-(s.val : ℤ))) else 0 := by
  unfold single source
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [profile]
  split
  · rename_i h
    rw [Finset.sum_singleton, moment n r s h, Fintype.prod_empty, mul_one]
    norm_num
  exact Finset.sum_empty

/-- With no cotangent power the two linear Hodge terms give the diagonal coefficient. -/
theorem single_zero : single X j 0 = 12 * diagonal X j / 24 := by
  erw [single_eval X j 0, diagonal, (tangent_frame X j).1, (tangent_frame X j).2]
  norm_num [Fin.sum_univ_two]
  field_simp [tangent_ne_zero X j 0, tangent_ne_zero X j 1]
  ring

/-- A single cotangent power uses the full elliptic dimension. -/
theorem single_one : single X j 1 = 1 / 24 := by
  erw [single_eval X j 1]
  norm_num [Fin.sum_univ_two]

/-- The product of the two native elliptic sources, summed over the signed
node powers, gives the separating coefficient of the marked test. -/
theorem value_eq (m : Fin 3) : value X i j m = PrimitiveCubicBackground.elliptic X i j m := by
  have h₂ (p : Index X) := single_excess X p 2 le_rfl
  fin_cases m <;>
    norm_num [value, Finset.sum_range_succ, pair_eq_single, single_zero, single_one, h₂,
      PrimitiveCubicBackground.elliptic, Matrix.cons_val_two] <;> ring

end AxiomaticGW.GKM.PrimitiveCubicSplit
