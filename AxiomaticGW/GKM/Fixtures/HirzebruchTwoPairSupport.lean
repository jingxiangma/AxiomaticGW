/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoSupport

/-! # Two ordered markings on the genus-one supports in class 2E on F₁

The full class fixes the exceptional wall. On a tree the image of the
genus-one vertex picks the orientation. On a cycle the first mark picks
it instead. The two leaves are interchangeable only when the genus is
on the center. The incidence records both labels even at the same vertex.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open CurveReplay.OneBlowup (tables)
open SingleCoverInventory (Incidence)

variable {v e : ℕ}

/-- Four double-cover placements, nine placements on a chain with elliptic
end, five with elliptic center, and two placements on a parallel pair.
For an elliptic end, each mark visits the elliptic end, center and other
end in that order, with mark two varying fastest. -/
def incidence (reverse : Bool) (slot : Fin 20) : Incidence :=
  let p := if reverse then 3 else 1
  let q := if reverse then 1 else 3
  let double (a b : List ℕ) : Incidence := ([(0, q, b), (1, p, a)], [(0, 1, 2)])
  let chain (a b c : List ℕ) : Incidence :=
    if reverse then ([(0, q, b), (0, p, c), (1, p, a)], [(0, 1, 1), (0, 2, 1)])
    else ([(0, p, c), (0, q, b), (1, p, a)], [(0, 1, 1), (1, 2, 1)])
  let star (a b c : List ℕ) : Incidence :=
    ([(0, q, b), (0, q, c), (1, p, a)], [(0, 2, 1), (1, 2, 1)])
  let cycle (a b : List ℕ) : Incidence :=
    ([(0, 1, if reverse then b else a), (0, 3, if reverse then a else b)],
      [(0, 1, 1), (0, 1, 1)])
  match slot with
  | 0 => double [1, 2] []
  | 1 => double [1] [2]
  | 2 => double [2] [1]
  | 3 => double [] [1, 2]
  | 4 => chain [1, 2] [] []
  | 5 => chain [1] [2] []
  | 6 => chain [1] [] [2]
  | 7 => chain [2] [1] []
  | 8 => chain [] [1, 2] []
  | 9 => chain [] [1] [2]
  | 10 => chain [2] [] [1]
  | 11 => chain [] [2] [1]
  | 12 => chain [] [] [1, 2]
  | 13 => star [1, 2] [] []
  | 14 => star [1] [] [2]
  | 15 => star [2] [] [1]
  | 16 => star [] [] [1, 2]
  | 17 => star [] [1] [2]
  | 18 => cycle [1, 2] []
  | _ => cycle [1] [2]

/-- The forty exchange records in orientation and slot order. -/
def enumerate : List Incidence :=
  [false, true].flatMap fun b ↦ (List.finRange 20).map (incidence b)

/-- No two addresses give the same sorted exchange record. -/
theorem distinct : enumerate.Nodup := by decide +kernel

/-- Vertex numbering preserves genus, fixed image, and the exact list of
one-based markings at each vertex. -/
abbrev Labels (g f : Fin v → ℕ) (a b : Fin v) (σ : Fin v → Fin v) (r : Incidence) : Prop :=
  Function.Bijective σ ∧ r.1.length = v ∧
    ∀ i, r.1[(σ i).val]? = some (g i, f i, (if a = i then [1] else []) ++
      (if b = i then [2] else []))

/-- Identification up to vertex numbering, edge order and independent
edge reversals. The two parallel edges are counted with multiplicity. -/
def Represents (G : FixedGraphSupport tables v e) (g : Fin v → ℕ) (marks : Fin 2 → Fin v)
    (r : Incidence) : Prop :=
  ∃ σ : Fin v → Fin v, Labels g (fun i ↦ (G.image i).val) (marks 0) (marks 1) σ r ∧
    (List.ofFn fun j ↦ edge σ (G.endpoint j 0) (G.endpoint j 1) (G.cover j)).Perm r.2

/-- Every connected genus-one fixed support with the requested curve and
two labelled marks is represented, regardless of insertion values. -/
def Complete (rows : List Incidence) : Prop :=
  ∀ {v e : ℕ} (G : FixedGraphSupport tables v e), G.degree = ![2, 0] →
    ∀ g : Fin v → ℕ, (∑ i, g i) + e = v → ∀ marks : Fin 2 → Fin v,
      ∃ r ∈ rows, Represents G g marks r

private def Canonical (P : Incidence → Prop) : Prop :=
  ∃ b s, P (incidence b s) ∧ ∀ c t, P (incidence c t) → incidence c t = incidence b s

private abbrev canonicalDecidable (P : Incidence → Prop) [DecidablePred P] :
    Decidable (Canonical P) := by
  unfold Canonical
  infer_instance

attribute [local instance] canonicalDecidable

private theorem double_pattern : ∀ t a b : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels (fun i ↦ if t = i then 1 else 0) twoImage a b σ r ∧
      [edge σ 0 1 2].Perm r.2 := by decide +kernel

private theorem parallel_pattern : ∀ a b : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels 0 twoImage a b σ r ∧
      [edge σ 0 1 1, edge σ 0 1 1].Perm r.2 := by decide +kernel

private theorem chain_pattern : ∀ (reverse : Bool) (t a b : Fin 3), Canonical fun r ↦
    ∃ σ : Fin 3 → Fin 3, Labels (fun i ↦ if t = i then 1 else 0) (chainImage reverse) a b σ r ∧
      [edge σ 0 1 1, edge σ 0 2 1].Perm r.2 := by decide +kernel

private theorem represents_order (p : Fin v ≃ Fin v) (G : FixedGraphSupport tables v e)
    (g : Fin v → ℕ) (marks : Fin 2 → Fin v) (r : Incidence) :
    Represents G g marks r ↔ ∃ σ : Fin v → Fin v,
      Labels (g ∘ p) ((fun k ↦ (G.image k).val) ∘ p)
        (p.symm (marks 0)) (p.symm (marks 1)) σ r ∧
      (List.ofFn fun j ↦ edge (σ ∘ p.symm) (G.endpoint j 0) (G.endpoint j 1) (G.cover j)).Perm
        r.2 := by
  constructor
  · rintro ⟨σ, h, he⟩
    refine ⟨σ ∘ p, ⟨h.1.comp p.bijective, h.2.1, ?_⟩, ?_⟩
    · intro i
      simpa only [Function.comp_apply, Equiv.symm_apply_eq] using h.2.2 (p i)
    · simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using he
  · rintro ⟨σ, h, he⟩
    refine ⟨σ ∘ p.symm, ⟨h.1.comp p.symm.bijective, h.2.1, ?_⟩, he⟩
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, p.symm.injective.eq_iff]
      using h.2.2 (p.symm i)

private theorem canonical_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    {P : Incidence → Prop} (h : Canonical P) : ∃! r, r ∈ rows ∧ P r := by
  obtain ⟨b, s, hs, hu⟩ := h
  have mem : incidence b s ∈ enumerate :=
    List.mem_flatMap.mpr ⟨b, by cases b <;> decide,
      List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩⟩
  refine ⟨_, ⟨hrows.mem_iff.mpr mem, hs⟩, ?_⟩
  rintro r ⟨hr, hP⟩
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (hrows.mem_iff.mp hr)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  exact hu c t hP

/-- Exactly one record represents each connected two-marked genus-one support.
The vertex numbering may be nonunique when both leaves are unmarked. -/
theorem covers_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0])
    (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v) (marks : Fin 2 → Fin v) :
    ∃! r, r ∈ rows ∧ Represents G g marks r := by
  apply canonical_unique hrows
  change Canonical (fun r ↦ Represents G g marks r)
  rcases counts G hG with ⟨rfl, rfl, hd⟩ | ⟨hv, rfl, hd⟩
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    obtain ⟨t, ht⟩ := one_genus (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      hd]
    exact double_pattern t (p.symm (marks 0)) (p.symm (marks 1))
  rcases hv with rfl | rfl
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    have ht : g ∘ p = 0 := by
      funext i
      have h := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (p i))
      change g (p i) = 0
      omega
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ (he 1), hd]
    exact parallel_pattern (p.symm (marks 0)) (p.symm (marks 1))
  · obtain ⟨p, reverse, hp, h₀, h₁⟩ := chain_order G hG
    obtain ⟨t, ht⟩ := one_genus (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ h₀,
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ h₁, hd]
    exact chain_pattern reverse t (p.symm (marks 0)) (p.symm (marks 1))

/-- The independent enumeration certifies completeness of any reordering. -/
theorem covers {rows : List Incidence} (hrows : rows.Perm enumerate) : Complete rows := by
  intro v e G hG g hg marks
  exact (covers_unique hrows G hG g hg marks).exists

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
