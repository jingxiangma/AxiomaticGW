/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SingleCoverInventory
import AxiomaticGW.GKM.SingleCoveredEdge

/-! # Complete marked elliptic support in a generator class

The full degree forces one cover. Its distinct endpoints exhaust the connected
graph, so the genus cannot come from a cycle. Lift each rational marking
distribution by placing the genus on either endpoint. The exchange numbers
the rational vertex first, independently of the orientation of the wall.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticCoverInventory

open CurveConventionCertificate
open SingleCoverInventory (Incidence)

variable {X : SurfaceTarget} {v r u m n : ℕ} {T : Tables X v r}

/-- A cover in the exchange numbering. The old marks remain in their original order. -/
def incidence (p q : Fin v) (l r : List (Fin n)) : Incidence :=
  ([(0, p.val, l.map (·.val + 1)), (1, q.val, r.map (·.val + 1))], [(0, 1, 1)])

/-- Place genus one at the second or first endpoint of a rational two-vertex row.
The second choice swaps the two vertices to restore the exchange numbering. -/
def genusPlacements : Incidence → List Incidence
  | ([(0, p, l), (0, q, r)], edges) =>
    [([(0, p, l), (1, q, r)], edges), ([(0, q, r), (1, p, l)], edges)]
  | _ => []

/-- All placements of one unit of genus and all labelled markings on a degree-one cover. -/
def enumerate (T : Tables X v r) (β : X.Curve) (n : ℕ) : List Incidence :=
  (SingleCoverInventory.enumerate T β n).flatMap genusPlacements

/-- Positive wall degrees and a generator class force a single edge. The edge has
distinct endpoints, so connectedness forces exactly two vertices. -/
theorem counts (hT : ∀ t, 0 < ∑ k, (T.edges t).curve k)
    (hne : ∀ t, (T.edges t).source ≠ (T.edges t).target)
    {β : X.Curve} (hb : ∑ k, β k = 1)
    (G : FixedGraphSupport T u m) (hG : G.degree = β) : m = 1 ∧ u = 2 := by
  rw [← hG] at hb
  unfold FixedGraphSupport.degree at hb
  rw [Finset.sum_comm] at hb
  simp only [← Finset.mul_sum] at hb
  have sheets : ∑ a, (G.cover a : ℕ) = 1 := by
    apply Nat.le_antisymm
    · rw [← hb]
      exact Finset.sum_le_sum fun a _ ↦ Nat.le_mul_of_pos_right _ (hT (G.edgeIndex a))
    · cases m with
      | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_ne_one] at hb
      | succ => exact Finset.sum_pos (fun a _ ↦ (G.cover a).pos) Finset.univ_nonempty
  obtain ⟨hu, hm, _⟩ := G.shape_of_cover_sum_one sheets (fun a ↦ hne (G.edgeIndex a))
  exact ⟨hm, hu⟩

/-- Labels carried by this source vertex, before any contraction. -/
def atVertex (marks : Fin n → Fin u) (p : Fin u) : List (Fin n) :=
  (List.finRange n).filter fun i ↦ decide (marks i = p)

/-- Coverage of connected marked genus-one graphs, allowing any initial number
of vertices and edges. The genus equation uses the first Betti number of the
connected graph. Every distribution is required even if an insertion vanishes. -/
def Complete (T : Tables X v r) (β : X.Curve) (n : ℕ) (rows : List Incidence) : Prop :=
  ∀ {u m : ℕ} (G : FixedGraphSupport T u m), G.degree = β →
    ∀ g : Fin u → ℕ, (∑ i, g i) + m = u → ∀ marks : Fin n → Fin u,
      m = 1 ∧ u = 2 ∧ (∀ a, (G.cover a : ℕ) = 1 ∧ (T.edges (G.edgeIndex a)).curve = β) ∧
      ∃ p q, g p = 0 ∧ g q = 1 ∧
        incidence (G.image p) (G.image q) (atVertex marks p) (atVertex marks q) ∈ rows

/-- An inventory equal up to order to the independently enumerated incidences
covers every marked fixed support in genus one at this full degree. -/
theorem covers (hT : ∀ t, 0 < ∑ k, (T.edges t).curve k)
    (hne : ∀ t, (T.edges t).source ≠ (T.edges t).target)
    {β : X.Curve} (hb : ∑ k, β k = 1) {rows : List Incidence}
    (hrows : rows.Perm (enumerate T β n)) : Complete T β n rows := by
  intro u m G hG g hg marks
  obtain ⟨rfl, rfl⟩ := counts hT hne hb G hG
  obtain ⟨_, t, ht, hc, hm⟩ := SingleCoverInventory.covers hT hne hb G hG marks
  refine ⟨rfl, rfl, fun a ↦ ⟨(hc a).2, (hc a).1.symm ▸ ht⟩, ?_⟩
  obtain ⟨p, q, hp, hq⟩ : ∃ p q, G.image p = (T.edges t).source ∧
      G.image q = (T.edges t).target := by
    have hi := G.incident 0
    rw [(hc 0).1] at hi
    rcases hi with hi | hi
    · exact ⟨_, _, hi.1, hi.2⟩
    · exact ⟨_, _, hi.2, hi.1⟩
  have hne' : G.image p ≠ G.image q := hp ▸ hq ▸ hne t
  have hpq : p ≠ q := fun h ↦ hne' (congrArg _ h)
  have either (i : Fin 2) : i = p ∨ i = q := by omega
  have hinj : Function.Injective G.image := by
    intro i j heq
    rcases either i with rfl | rfl <;> rcases either j with rfl | rfl
    · rfl
    · exact (hne' heq).elim
    · exact (hne' heq.symm).elim
    · rfl
  have hat (a : Fin 2) : SingleCoverInventory.atPoint G marks (G.image a) =
      atVertex marks a := by
    simp only [SingleCoverInventory.atPoint, atVertex, hinj.eq_iff]
  rw [← hp, ← hq, hat, hat] at hm
  have hg' : g p + g q = 1 := by
    have two : (Finset.univ : Finset (Fin 2)) = {p, q} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, either i]
    rw [two, Finset.sum_pair hpq] at hg
    omega
  have dist : g p = 0 ∧ g q = 1 ∨ g q = 0 ∧ g p = 1 := by omega
  rcases dist with ⟨hp₀, hq₁⟩ | ⟨hq₀, hp₁⟩
  · exact ⟨p, q, hp₀, hq₁, hrows.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_self⟩)⟩
  · exact ⟨q, p, hq₀, hp₁, hrows.mem_iff.mpr
      (List.mem_flatMap.mpr ⟨_, hm, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

end AxiomaticGW.GKM.EllipticCoverInventory
