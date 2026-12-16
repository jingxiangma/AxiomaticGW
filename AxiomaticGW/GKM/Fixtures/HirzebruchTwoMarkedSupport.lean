/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSymmetry

/-! # One-marked genus-two fixed supports in class 2E on F₁

On a tree the contracted genera sum to two. A pair of parallel covers
contributes one cycle, leaving one elliptic vertex. The enumeration retains
every support before evaluating any insertion or cotangent power.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSupport

open CurveReplay.OneBlowup (tables)
open SingleCoverInventory (Incidence)
open HirzebruchTwoWindow (Labels Represents counts two_order chain_order twoImage chainImage
  one_genus edge edge_of_pair represents_order)
open HirzebruchTwoWindow.TwoMarked (graphSymmetries symmetryOf)

/-- The distinguished image `p` is 1 in the forward orientation and 3 in
the reverse orientation. Slots 0–6 have a genus-two vertex at `p`.
Slot 7 has two elliptic ends and the mark at `p`. In slots 8–10 one
elliptic leaf and the rational leaf map to `p`, while slots 11–12 have
a rational center at `p`. In the two cycles the elliptic vertex maps to
`p`. Vertex labels are ordered by genus, image and then old marks. -/
def incidence (reverse : Bool) (slot : Fin 15) : Incidence :=
  let p := if reverse then 3 else 1
  let q := if reverse then 1 else 3
  let chain (a b c : List ℕ) : Incidence :=
    if reverse then ([(0, q, b), (0, p, c), (2, p, a)], [(0, 1, 1), (0, 2, 1)])
    else ([(0, p, c), (0, q, b), (2, p, a)], [(0, 1, 1), (1, 2, 1)])
  let split (a b c : List ℕ) : Incidence :=
    if reverse then ([(0, p, c), (1, q, b), (1, p, a)], [(0, 1, 1), (1, 2, 1)])
    else ([(0, p, c), (1, p, a), (1, q, b)], [(0, 2, 1), (1, 2, 1)])
  match slot with
  | 0 => ([(0, q, []), (2, p, [1])], [(0, 1, 2)])
  | 1 => ([(0, q, [1]), (2, p, [])], [(0, 1, 2)])
  | 2 => chain [1] [] []
  | 3 => chain [] [1] []
  | 4 => chain [] [] [1]
  | 5 => ([(0, q, []), (0, q, []), (2, p, [1])], [(0, 2, 1), (1, 2, 1)])
  | 6 => ([(0, q, []), (0, q, [1]), (2, p, [])], [(0, 2, 1), (1, 2, 1)])
  | 7 => ([(1, 1, if reverse then [] else [1]), (1, 3, if reverse then [1] else [])],
      [(0, 1, 2)])
  | 8 => split [1] [] []
  | 9 => split [] [1] []
  | 10 => split [] [] [1]
  | 11 => ([(0, p, [1]), (1, q, []), (1, q, [])], [(0, 1, 1), (0, 2, 1)])
  | 12 => ([(0, p, []), (1, q, []), (1, q, [1])], [(0, 1, 1), (0, 2, 1)])
  | 13 => ([(0, q, []), (1, p, [1])], [(0, 1, 1), (0, 1, 1)])
  | 14 => ([(0, q, [1]), (1, p, [])], [(0, 1, 1), (0, 1, 1)])

/-- Both orientations with the full genus and marking data at each vertex. -/
def enumerate : List Incidence :=
  [false, true].flatMap fun r ↦ (List.finRange 15).map (incidence r)

/-- The two orientations give thirty distinct marked incidences. -/
theorem distinct : enumerate.Nodup := by decide +kernel

/-- The total denominator includes deck transformations of a double cover,
exchange of two unmarked identical leaves, or exchange of parallel covers. -/
def symmetry (i : Fin 15) : ℕ :=
  if i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 7 ∨ i = 11 ∨ 13 ≤ i.val then 2 else 1

/-- Check graph automorphisms and deck orders separately at each address. -/
theorem symmetry_factors (r : Bool) (i : Fin 15) :
    (graphSymmetries (incidence r i)).card = (if i = 5 ∨ i = 11 ∨ 13 ≤ i.val then 2 else 1) ∧
    ((incidence r i).2.map (·.2.2)).prod = (if i = 0 ∨ i = 1 ∨ i = 7 then 2 else 1) := by
  revert r i
  decide +kernel

/-- Each orientation has the same localization denominator at a fixed slot. -/
theorem symmetry_eq (r : Bool) (i : Fin 15) : symmetryOf (incidence r i) = symmetry i := by
  rw [symmetryOf, (symmetry_factors r i).1, (symmetry_factors r i).2]
  revert i
  decide +kernel

/-- Six double covers, twenty chains and four pairs of parallel edges.
Exactly fourteen of the thirty denominators are nontrivial. -/
theorem inventory_counts :
    enumerate.length = 30 ∧
    (enumerate.filter fun r ↦ r.2.length == 1).length = 6 ∧
    (enumerate.filter fun r ↦ r.1.length == 3).length = 20 ∧
    (enumerate.filter fun r ↦ r.1.length == 2 && r.2.length == 2).length = 4 ∧
    (enumerate.filter fun r ↦ symmetryOf r == 2).length = 14 := by
  decide +kernel

/-- All one-marked connected supports of the given degree and arithmetic
genus two occur, without any condition on the insertion at the mark. -/
def Complete (rows : List Incidence) : Prop :=
  ∀ {v e : ℕ} (G : FixedGraphSupport tables v e), G.degree = ![2, 0] →
    ∀ g : Fin v → ℕ, (∑ i, g i) + e = v + 1 → ∀ marks : Fin 1 → Fin v,
      ∃ r ∈ rows, Represents G g marks r

private def Canonical (P : Incidence → Prop) : Prop :=
  ∃ b s, P (incidence b s) ∧ ∀ c t, P (incidence c t) → incidence c t = incidence b s

private abbrev canonicalDecidable (P : Incidence → Prop) [DecidablePred P] :
    Decidable (Canonical P) := by
  unfold Canonical
  infer_instance

attribute [local instance] canonicalDecidable

private theorem canonical_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    {P : Incidence → Prop} (h : Canonical P) : ∃! r, r ∈ rows ∧ P r := by
  obtain ⟨b, s, hs, hu⟩ := h
  have mem : ∀ b s, incidence b s ∈ enumerate := by decide +kernel
  refine ⟨_, ⟨hrows.mem_iff.mpr (mem b s), hs⟩, ?_⟩
  rintro r ⟨hr, hP⟩
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (hrows.mem_iff.mp hr)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  exact hu c t hP

-- On either tree the arithmetic genus is the sum of the vertex genera.
private theorem tree_genera {v : ℕ} (g : Fin v → ℕ) (hg : ∑ i, g i = 2) :
    ∃ t : Fin v → Fin 3, g = (fun i ↦ (t i).val) ∧ ∑ i, (t i).val = 2 := by
  have h (i : Fin v) : g i < 3 := by
    have := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact ⟨fun i ↦ ⟨g i, h i⟩, rfl, hg⟩

private theorem double_pattern : ∀ (g : Fin 2 → Fin 3), (∑ i, (g i).val) = 2 →
    ∀ m : Fin 2, Canonical fun r ↦
      ∃ σ : Fin 2 → Fin 2, Labels (fun i ↦ (g i).val) twoImage m σ r ∧
        [edge σ 0 1 2].Perm r.2 := by decide +kernel

private theorem parallel_pattern : ∀ t m : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels (fun i ↦ if t = i then 1 else 0) twoImage m σ r ∧
      [edge σ 0 1 1, edge σ 0 1 1].Perm r.2 := by decide +kernel

private theorem chain_pattern : ∀ (g : Fin 3 → Fin 3), (∑ i, (g i).val) = 2 →
    ∀ (reverse : Bool) (m : Fin 3), Canonical fun r ↦
      ∃ σ : Fin 3 → Fin 3, Labels (fun i ↦ (g i).val) (chainImage reverse) m σ r ∧
        [edge σ 0 1 1, edge σ 0 2 1].Perm r.2 := by decide +kernel

/-- Each connected support determines exactly one exchange record, even
when its marked graph admits more than one compatible numbering. -/
theorem covers_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    {v e : ℕ} (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0])
    (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v + 1) (marks : Fin 1 → Fin v) :
    ∃! r, r ∈ rows ∧ Represents G g marks r := by
  apply canonical_unique hrows
  change Canonical (fun r ↦ Represents G g marks r)
  rcases counts G hG with ⟨rfl, rfl, hd⟩ | ⟨hv, rfl, hd⟩
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    obtain ⟨t, ht, hs⟩ := tree_genera (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      hd]
    exact double_pattern t hs (p.symm (marks 0))
  rcases hv with rfl | rfl
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    obtain ⟨t, ht⟩ := one_genus (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ (he 1), hd]
    exact parallel_pattern t (p.symm (marks 0))
  · obtain ⟨p, reverse, hp, h₀, h₁⟩ := chain_order G hG
    obtain ⟨t, ht, hs⟩ := tree_genera (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ h₀,
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ h₁, hd]
    exact chain_pattern t hs reverse (p.symm (marks 0))

/-- The order of the submitted rows does not affect coverage. -/
theorem covers {rows : List Incidence} (hrows : rows.Perm enumerate) : Complete rows := by
  intro v e G hG g hg marks
  exact (covers_unique hrows G hG g hg marks).exists

-- Witness the converse with the three underlying graphs, before assigning
-- contracted genera and the mark. A chain has two choices of central image.
private def parallel : FixedGraphSupport tables 2 2 where
  endpoint _ p := p
  image := ![1, 3]
  edgeIndex _ := 2
  cover _ := 1
  incident _ := Or.inl ⟨rfl, rfl⟩
  connected := by decide +kernel

private def chain (reverse : Bool) : FixedGraphSupport tables 3 2 where
  endpoint := ![![0, 1], ![0, 2]]
  image := if reverse then ![3, 1, 1] else ![1, 3, 3]
  edgeIndex _ := 2
  cover _ := 1
  incident j := by cases reverse <;> fin_cases j <;> decide +kernel
  connected := by decide +kernel

private def Witness {v e : ℕ} (G : FixedGraphSupport tables v e) (r : Incidence) : Prop :=
  G.degree = ![2, 0] ∧ ∃ (g : Fin v → Fin 3) (m : Fin v),
    (∑ i, (g i).val) + e = v + 1 ∧ Represents G (fun i ↦ (g i).val) (fun _ ↦ m) r

private abbrev witnessDecidable {v e : ℕ} (G : FixedGraphSupport tables v e) (r : Incidence) :
    Decidable (Witness G r) := by
  unfold Witness Represents
  infer_instance

attribute [local instance] witnessDecidable

private theorem witnesses : ∀ b s, let r := incidence b s
    Witness (FixedGraphSupport.singleCover tables 2 2 false) r ∨ Witness parallel r ∨
      ∃ c, Witness (chain c) r := by decide +kernel

/-- Every submitted record in the identified frame comes from an actual
connected marked support with the specified genus and full curve class. -/
theorem realized {rows : List Incidence} (hrows : rows.Perm enumerate)
    {r : Incidence} (hr : r ∈ rows) :
    ∃ (v e : ℕ) (G : FixedGraphSupport tables v e) (g : Fin v → ℕ) (marks : Fin 1 → Fin v),
      G.degree = ![2, 0] ∧ (∑ i, g i) + e = v + 1 ∧ Represents G g marks r := by
  suffices ∃ (v e : ℕ) (G : FixedGraphSupport tables v e), Witness G r by
    obtain ⟨v, e, G, hd, g, m, hg, h⟩ := this
    exact ⟨v, e, G, fun i ↦ (g i).val, fun _ ↦ m, hd, hg, h⟩
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp (hrows.mem_iff.mp hr)
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
  rcases witnesses b s with h | h | ⟨c, h⟩ <;> exact ⟨_, _, _, h⟩

end AxiomaticGW.GKM.HirzebruchTwoMarkedSupport
