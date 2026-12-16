/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.ExceptionalEllipticVertex
public import AxiomaticGW.GKM.SurfaceLocalizationVertex
import all Mathlib.Data.List.Sort

/-! # First cotangent insertion on an unramified surface flag

On a contracted vertex with one incident flag the dilaton multiplier is
one in genus one and three in genus two. The two source moment tables
give these identities before summing the signed tangent characters.
The unstable rational tip uses the opposite sign of the outgoing flag.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicVertex

open EquivariantCoefficients
open ExceptionalGenusTwoVertexValues (seed)
open GenusTwoVertexHodgeReduction (evaluate)
open GenusTwoLocalizationVertex (profiles reduced)
open EllipticHodge (flagProfiles nativeMoment)

private theorem elliptic_moment : ∀ i j : Fin 2, i.val + j.val ≤ 1 →
    nativeMoment i j (Sum.elim ([1] : List ℕ).get (fun _ : Fin 1 ↦ 1 - i.val - j.val)) =
    nativeMoment i j (Sum.elim ([] : List ℕ).get (fun _ : Fin 1 ↦ 1 - i.val - j.val)) := by
  decide +kernel

/-- The external first cotangent power leaves the elliptic flag integral unchanged. -/
theorem elliptic_dilaton (u v w : Coefficient) :
    EllipticHodge.source [1] u v (fun _ : Fin 1 ↦ w) nativeMoment =
      EllipticHodge.source [] u v (fun _ : Fin 1 ↦ w) nativeMoment := by
  have hf : ∀ i j, flagProfiles 1 [1] i j = flagProfiles 1 [] i j := by decide +kernel
  have hp : ∀ i j, flagProfiles 1 [] i j = if i.val + j.val ≤ 1 then
      {fun _ ↦ 1 - i.val - j.val} else ∅ := by decide +kernel
  unfold EllipticHodge.source
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, hp]
  split
  · rename_i h
    rw [Finset.sum_singleton, Finset.sum_singleton, elliptic_moment i j h]
  · rw [Finset.sum_empty, Finset.sum_empty]

private theorem genus_two_moment : ∀ i j : Fin 3,
    evaluate seed (min i j) (max i j) min_le_max [1, 4 - i.val - j.val] =
    3 * evaluate seed (min i j) (max i j) min_le_max [4 - i.val - j.val] := by
  decide +kernel

/-- At genus two the marked and unmarked source sums have the same flag powers. -/
theorem genus_two_dilaton (u v w : Coefficient) :
    reduced seed [1] u v (fun _ : Fin 1 ↦ w) =
      3 * reduced seed [] u v (fun _ : Fin 1 ↦ w) := by
  have hf : ∀ i j, profiles 1 [1] i j = profiles 1 [] i j := by decide +kernel
  have hp : ∀ i j, profiles 1 [] i j = {fun _ ↦ 4 - i.val - j.val} := by decide +kernel
  unfold reduced GenusTwoLocalizationVertex.source
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hf, hp, Finset.sum_singleton, Finset.sum_singleton,
    show List.ofFn (fun _ : Fin 1 ↦ 4 - i.val - j.val) = [4 - i.val - j.val] from rfl,
    List.cons_append, List.nil_append, genus_two_moment]
  push_cast
  ring

private theorem genus_two_unmarked (w t : Coefficient) (hw : w ≠ 0) (ht : t ≠ 0) :
    w * t * reduced seed [] w t (fun _ : Fin 1 ↦ w) = 1 / (1152 * w) := by
  have hp : ∀ i j, profiles 1 [] i j = {fun _ ↦ 4 - i.val - j.val} := by decide +kernel
  have h : reduced seed [] w t (fun _ : Fin 1 ↦ w) =
      ExceptionalGenusTwoCubic.stableVertex false w t := by
    rw [ExceptionalGenusTwoCubic.stable_expansion _ _ _ hw]
    unfold reduced GenusTwoLocalizationVertex.source
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : i.val + j.val ≤ ExceptionalGenusTwoCubic.available false := by
      change i.val + j.val ≤ 4
      omega
    rw [hp, Finset.sum_singleton, Fin.prod_univ_one, ExceptionalGenusTwoCubic.hodge]
    simp only [if_pos hij, Bool.false_eq_true, if_false, List.nil_append]
    rfl
  rw [h, (ExceptionalGenusTwoCubic.stable_form w t hw ht).1]
  field_simp

/-- The flag character can occur in either position of the ordered tangent frame. -/
theorem genus_two (u v w : Coefficient) (hu : u ≠ 0) (hv : v ≠ 0) (hf : w = u ∨ w = v) :
    u * v * reduced seed [] u v (fun _ : Fin 1 ↦ w) = 1 / (1152 * w) := by
  rcases hf with rfl | rfl
  · exact genus_two_unmarked _ _ hu hv
  rw [reduced, GenusTwoLocalizationVertex.swap, mul_comm u w]
  exact genus_two_unmarked _ _ hv hu

/-- The transverse Hodge factor cancels against the tangent normalization. -/
theorem elliptic (u v w : Coefficient) (hu : u ≠ 0) (hv : v ≠ 0) (hf : w = u ∨ w = v) :
    u * v * EllipticHodge.source [] u v (fun _ : Fin 1 ↦ w) nativeMoment = -1 / 24 := by
  have hw : w ≠ 0 := hf.elim (fun h ↦ h.symm ▸ hu) (fun h ↦ h.symm ▸ hv)
  rw [ExceptionalEllipticVertex.unmarked_one_flag u v w hu hv hw]
  rcases hf with rfl | rfl <;> field_simp <;> ring

/-- Source-vertex factor after multiplying by the single incident tangent Euler class.
The rational tip carries the sign opposite its own outgoing character when marked. -/
def normalized (g : Fin 3) (m : Bool) (w : Coefficient) : Coefficient :=
  match g.val with
  | 0 => if m then -w else w
  | 1 => -1 / 24
  | _ => (if m then 3 else 1) / (1152 * w)

/-- The native vertex routine at one unramified flag is defined for all six shapes.
The tangent characters remain ordered as in the original surface packet. -/
theorem factor [DecidableEq Coefficient] (g : Fin 3) (m : Bool) (u v w : Coefficient)
    (hu : u ≠ 0) (hv : v ≠ 0) (hf : w = u ∨ w = v) :
    (SurfaceLocalizationVertex.factor? seed g.val (if m then [1] else []) u v [w]).map
      (fun z ↦ u * v * z) = some (normalized g m w) := by
  have hw : w ≠ 0 := hf.elim (fun h ↦ h.symm ▸ hu) (fun h ↦ h.symm ▸ hv)
  have hn : ¬ (u = 0 ∨ v = 0 ∨ 0 ∈ [w]) := by
    simp only [hu, hv, List.mem_singleton, Ne.symm hw, or_self, not_false_eq_true]
  have flag : ([w] : List Coefficient).get = fun _ : Fin 1 ↦ w := by
    funext i
    fin_cases i
    rfl
  fin_cases g <;> cases m <;>
    simp only [SurfaceLocalizationVertex.factor?, if_neg hn, Bool.false_eq_true, if_false,
      if_true, Option.map_some, normalized, flag]
  · field_simp
  · rw [pow_one]
    field_simp
  · exact congrArg some (elliptic u v w hu hv hf)
  · rw [elliptic_dilaton, elliptic u v w hu hv hf]
  · exact congrArg some (genus_two u v w hu hv hf)
  · rw [genus_two_dilaton, mul_left_comm, genus_two u v w hu hv hf, ← mul_div_assoc, mul_one]

end AxiomaticGW.GKM.PrimitiveCubicVertex
