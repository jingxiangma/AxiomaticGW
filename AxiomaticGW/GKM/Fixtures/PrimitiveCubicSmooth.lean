/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairUnit

/-! # Genus-two cotangent moments at a smooth fixed vertex

The signed localization sum without incident flags gives the classical ancestor
weight. Placing an additional first cotangent insertion before the original power
multiplies each Hodge moment by the genus-two dilaton factor three.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicSmooth

open EquivariantCoefficients
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent)
open ExceptionalGenusTwoVertexValues (seed)
open GenusTwoVertexHodgeReduction (evaluate)
open GenusTwoLocalizationVertex (reduced profiles)
open GenusTwoClassicalPairUnit (oneMarkRatio weight_eq_one)

variable (X : SurfaceTarget) (i : Index X)

/-- One marked cotangent power and no incident flags. -/
def single (k : ℕ) : Coefficient :=
  reduced seed [k] (tangent X i 0) (tangent X i 1) Fin.elim0

/-- A first cotangent insertion followed by the second marking of power `k`. -/
def pair (k : ℕ) : Coefficient :=
  reduced seed [1, k] (tangent X i 0) (tangent X i 1) Fin.elim0

private theorem moments : ∀ (k : Fin 5) (r s : Fin 3),
    evaluate seed (min r s) (max r s) min_le_max [1, k.val] =
      3 * evaluate seed (min r s) (max r s) min_le_max [k.val] := by
  decide +kernel

/-- The extra marked power increases both used and available codimension by one. -/
theorem dilaton (k : Fin 5) : pair X i k.val = 3 * single X i k.val := by
  have hp : ∀ r s, profiles 0 [1, k.val] r s = profiles 0 [k.val] r s := by
    intro r s
    ext p
    rw [GenusTwoLocalizationVertex.mem_profiles, GenusTwoLocalizationVertex.mem_profiles]
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    omega
  unfold pair single reduced GenusTwoLocalizationVertex.source
  simp only [hp, List.ofFn_zero, List.append_nil, moments, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_left_comm _ (3 : ℚ), Rat.cast_mul, Rat.cast_ofNat, mul_assoc]

/-- The two-marked reduction agrees with three times the classical ancestor.
The zero-power sector vanishes on both sides. -/
theorem pair_eq (k : Fin 5) :
    pair X i k.val = 3 * GenusTwoClassicalAncestors.weight X i k.val := by
  have hr : ∀ l : Fin 5, oneMarkRatio 1 l.val = if l.val = 0 then 0 else 3 := by
    decide +kernel
  rw [pair, GenusTwoPairHodgeMoments.reduced_eq_weight, weight_eq_one, hr, Nat.add_comm 1,
    Nat.add_sub_cancel]
  split
  · rename_i h
    rw [h, show GenusTwoClassicalAncestors.weight X i 0 = 0 from rfl, mul_zero, mul_zero]
  rw [Rat.cast_ofNat]

/-- Exact one-marked source coefficient at every power through the curve dimension. -/
theorem single_eq (k : Fin 5) :
    single X i k.val = GenusTwoClassicalAncestors.weight X i k.val := by
  apply mul_left_cancel₀ (show (3 : Coefficient) ≠ 0 by norm_num)
  rw [← dilaton, pair_eq]

end AxiomaticGW.GKM.PrimitiveCubicSmooth
