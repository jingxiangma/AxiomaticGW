/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceLocalizationEdge

/-! # Certifying products of moving-edge factors

Clearing the denominators of several covers is valid when the partial edge
evaluation succeeds. Interior obstruction weights may still vanish.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceLocalizationEdge

open CurveConventionCertificate EquivariantCoefficients
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]

/-- Numerator and denominator of the normal factor on the covered normal line. -/
def normalFraction (u n : K) : ℤ → K × K
  | .ofNat a => (1, ∏ j : Fin (a+1), (n - (j.val : K) * u))
  | .negSucc a => ((∏ j : Fin a, (n + (j.val + 1 : K) * u)), 1)

/-- Numerator and denominator of the edge factor, before any cancellation. -/
def coverFraction (d : ℕ+) (w n : K) (a : ℤ) : K × K :=
  let u := w / (d.val : K)
  let z := normalFraction u n ((d.val : ℤ) * a)
  ((-1 : K)^d.val * z.1, ((d.val.factorial : K)^2 * u^(2*d.val)) * z.2)

private theorem factor_fraction (d : ℕ+) (w n : K) (a : ℤ) (h : (factor? d w n a).isSome) :
    factor? d w n a = some ((coverFraction d w n a).1 / (coverFraction d w n a).2) ∧
      (coverFraction d w n a).2 ≠ 0 := by
  have hd : (d.val : K) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have hf : (d.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw : w ≠ 0 := by
    intro z
    simp only [factor?, z, true_or, if_true, Option.isSome_none, Bool.false_eq_true] at h
  have hu := div_ne_zero hw hd
  simp only [factor?, hw, hf, or_self, if_false, coverFraction] at h ⊢
  generalize ((d.val : ℤ) * a) = k at h ⊢
  cases k with
  | ofNat k =>
    dsimp only [normal?, normalFraction] at h ⊢
    split at h
    · contradiction
    · rename_i nz
      rw [if_neg nz]
      refine ⟨congrArg some ?_, mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hu)) nz⟩
      simp only [mul_one, div_eq_mul_inv, mul_inv_rev]
      ring
  | negSucc k =>
    dsimp only [normal?, normalFraction] at h ⊢
    refine ⟨congrArg some ?_, ?_⟩
    · simp only [mul_one, div_eq_mul_inv, mul_inv_rev]
      ring
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hu)) one_ne_zero

variable {X : SurfaceTarget} {v r : ℕ} (t : Tables X v r)

/-- Finite unnormalized cover product. A failed individual evaluation propagates. -/
def movingProduct : List (Fin r × ℕ+) → Option Coefficient
  | [] => some 1
  | (j,d) :: rest => do
      let x ← atEdge? t j d
      return x * (← movingProduct rest)

/-- Polynomial fraction read from the same oriented toric edge as the partial evaluator. -/
def wallFraction (cover : Fin r × ℕ+) : Coefficient × Coefficient :=
  let edge := t.edges cover.1
  coverFraction cover.2 (character edge.weight)
    (character (edgeWeight t edge.source edge.normalSource)) edge.normalDegree

/-- A cross-multiplied identity, together with existence of the indicated
moving-edge factors, certifies their full product without dividing by any numerator. -/
theorem movingProduct_of_cross (covers : List (Fin r × ℕ+)) (c : Coefficient)
    (ok : ∀ z ∈ covers, (atEdge? t z.1 z.2).isSome)
    (eq : (covers.map fun z ↦ (wallFraction t z).1).prod =
      c * (covers.map fun z ↦ (wallFraction t z).2).prod) : movingProduct t covers = some c := by
  have prod (zs : List (Fin r × ℕ+)) (hz : ∀ z ∈ zs, (atEdge? t z.1 z.2).isSome) :
      movingProduct t zs = some ((zs.map fun z ↦ (wallFraction t z).1).prod /
        (zs.map fun z ↦ (wallFraction t z).2).prod) ∧
      (zs.map fun z ↦ (wallFraction t z).2).prod ≠ 0 := by
    induction zs with
    | nil => simp [movingProduct]
    | cons z zs ih =>
      obtain ⟨head, nz⟩ := factor_fraction z.2 (character (t.edges z.1).weight)
        (character (edgeWeight t (t.edges z.1).source (t.edges z.1).normalSource))
        (t.edges z.1).normalDegree (hz z List.mem_cons_self)
      obtain ⟨rest, nonzero⟩ := ih fun _ h ↦ hz _ (List.mem_cons_of_mem _ h)
      have val : atEdge? t z.1 z.2 =
          some ((wallFraction t z).1 / (wallFraction t z).2) := head
      refine ⟨?_, mul_ne_zero nz nonzero⟩
      rcases z with ⟨j,d⟩
      rw [movingProduct, val, rest, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
      exact congrArg some (div_mul_div_comm ..)
  obtain ⟨val, nz⟩ := prod covers ok
  rw [val, (div_eq_iff nz).mpr eq]

/-- Read the multiple-cover factor in the submitted orientation. At the other
endpoint, both the tangent sign and normal transport are changed. -/
def orientedEdge (z : (Fin r × ℕ+) × Bool) : Option Coefficient :=
  let edge := t.edges z.1.1
  let w := character edge.weight
  let n := character (edgeWeight t edge.source edge.normalSource)
  if z.2 then factor? z.1.2 (-w) (n - (edge.normalDegree : Coefficient) * w) edge.normalDegree
  else atEdge? t z.1.1 z.1.2

/-- Reversing any submitted cover preserves its complete optional factor. -/
theorem oriented_product (covers : List ((Fin r × ℕ+) × Bool)) :
    (covers.mapM (orientedEdge t)).map List.prod = movingProduct t (covers.map Prod.fst) := by
  have value (z : (Fin r × ℕ+) × Bool) : orientedEdge t z = atEdge? t z.1.1 z.1.2 := by
    rcases z with ⟨⟨j,d⟩, rev⟩
    cases rev
    · rfl
    · exact factor_reverse d _ _ _
  induction covers with
  | nil => rfl
  | cons z zs ih =>
    rw [List.mapM_cons, value, List.map_cons, movingProduct, ← ih]
    cases atEdge? t z.1.1 z.1.2 <;> cases zs.mapM (orientedEdge t) <;> rfl

end AxiomaticGW.GKM.SurfaceLocalizationEdge
