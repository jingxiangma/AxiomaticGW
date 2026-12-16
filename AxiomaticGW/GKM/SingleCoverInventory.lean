/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.FixedGraphSupport

/-! # Complete marked support of a single invariant cover

A sum of nonzero effective wall classes with total coordinate sum one must
consist of one degree-one cover. In genus zero its two endpoints carry all
the markings. Enumerate their distributions independently of the producer,
including distributions killed by vanishing insertion restrictions.
-/

@[expose] public section
namespace AxiomaticGW.GKM.SingleCoverInventory
open CurveConventionCertificate

variable {X : SurfaceTarget} {v r m n : ℕ} {T : Tables X v r}

/-- Incidence in the exchange format. Vertices have genus, image and one-based
marks. Edges carry zero-based endpoints and their covering degree. -/
abbrev Incidence := List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × ℕ)

/-- Orient a cover by its wall in the pinned table. -/
def incidence (a b : Fin v) (left right : List (Fin n)) : Incidence :=
  ([(0, a.val, left.map (·.val + 1)), (0, b.val, right.map (·.val + 1))], [(0, 1, 1)])

/-- All labelled marking distributions on every wall in exactly the given class. -/
def enumerate (T : Tables X v r) (β : X.Curve) (n : ℕ) : List Incidence :=
  ((List.finRange r).filter fun t ↦ decide ((T.edges t).curve = β)).flatMap fun t ↦
    (List.finRange n).sublists.map fun l ↦
      incidence (T.edges t).source (T.edges t).target l
        ((List.finRange n).filter (fun i ↦ decide (i ∉ l)))

/-- Markings of a fixed graph at a given fixed image, in the input order. -/
def atPoint (G : FixedGraphSupport T (m + 1) m) (marks : Fin n → Fin (m + 1))
    (p : Fin v) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ decide (G.image (marks i) = p)

/-- The genus-zero graph has one more vertex than edge. Its full effective class
forces a single unramified cover and determines a row of the finite enumeration. -/
theorem covers (hT : ∀ t, 0 < ∑ k, (T.edges t).curve k)
    (hne : ∀ t, (T.edges t).source ≠ (T.edges t).target)
    {β : X.Curve} (hb : ∑ k, β k = 1)
    (G : FixedGraphSupport T (m + 1) m) (hG : G.degree = β)
    (marks : Fin n → Fin (m + 1)) :
    m = 1 ∧ ∃ t, (T.edges t).curve = β ∧
      (∀ a, G.edgeIndex a = t ∧ (G.cover a : ℕ) = 1) ∧
      incidence (T.edges t).source (T.edges t).target
        (atPoint G marks (T.edges t).source) (atPoint G marks (T.edges t).target) ∈
          enumerate T β n := by
  have total := hb
  rw [← hG] at total
  unfold FixedGraphSupport.degree at total
  rw [Finset.sum_comm] at total
  simp only [← Finset.mul_sum] at total
  have le : m ≤ 1 := calc
    m = ∑ _a : Fin m, (1 : ℕ) := by rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ ↦ Nat.mul_pos (G.cover a).pos (hT (G.edgeIndex a)))
    _ = 1 := total
  have hm : m = 1 := by
    cases m with
    | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_ne_one] at total
    | succ => omega
  subst m
  rw [Fin.sum_univ_one] at total
  have hc : (G.cover 0 : ℕ) = 1 := Nat.eq_one_of_dvd_one ⟨_, total.symm⟩
  let t := G.edgeIndex 0
  have ht : (T.edges t).curve = β := by
    rw [← hG]
    funext k
    unfold FixedGraphSupport.degree
    rw [Fin.sum_univ_one, hc, one_mul]
  refine ⟨rfl, t, ht, fun a ↦ ?_, ?_⟩
  · rw [Subsingleton.elim a 0]
    exact ⟨rfl, hc⟩
  have both : ∀ i : Fin 2, G.image i = (T.edges t).source ∨ G.image i = (T.edges t).target := by
    have h := G.incident 0
    have hd : G.endpoint 0 0 ≠ G.endpoint 0 1 := by
      intro eq
      rw [eq] at h
      rcases h with h | h
      · exact hne t (h.1.symm.trans h.2)
      · exact hne t (h.2.symm.trans h.1)
    intro i
    have either : i = G.endpoint 0 0 ∨ i = G.endpoint 0 1 := by omega
    rcases either with rfl | rfl <;> rcases h with h | h
    · exact .inl h.1
    · exact .inr h.1
    · exact .inr h.2
    · exact .inl h.2
  refine List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr
    ⟨List.mem_finRange t, decide_eq_true ht⟩, List.mem_map.mpr
      ⟨atPoint G marks (T.edges t).source, List.mem_sublists.mpr List.filter_sublist, ?_⟩⟩
  apply congrArg (incidence _ _ _)
  apply List.filter_congr
  intro i hi
  simp only [atPoint, List.mem_filter, hi, true_and, decide_eq_true_eq]
  rcases both (marks i) with h | h
  · rw [h, decide_eq_false (hne t)]
    exact decide_eq_false (not_not_intro rfl)
  · rw [h, decide_eq_true rfl]
    exact decide_eq_true (hne t).symm

end AxiomaticGW.GKM.SingleCoverInventory
