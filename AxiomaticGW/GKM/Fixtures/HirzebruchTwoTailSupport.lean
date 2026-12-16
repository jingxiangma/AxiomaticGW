/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoSupport

/-! # Two ordered markings on genus-zero supports in class 2E on F₁

A genus-zero support is a tree. A double cover has two placements of the
second marking relative to the first. A chain has five ordered placements
modulo exchange of its two leaves. All placements are retained even if a
particular positive cotangent power kills their contributions.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoPoint
open CurveReplay.OneBlowup (tables)
open SingleCoverInventory (Incidence)

variable {v e : ℕ}

/-- Exchange numbering as in `check_gkm_hirzebruch_tails.predictions`. The first
mark fixes the orientation of a double cover, and the center fixes that of a
chain. Vertices are sorted by image and then by their lists of old marks. -/
def incidence (reverse : Bool) (slot : Fin 7) : Incidence :=
  let double (a b : List ℕ) : Incidence :=
    if reverse then ([(0, 1, b), (0, 3, a)], [(0, 1, 2)])
    else ([(0, 1, a), (0, 3, b)], [(0, 1, 2)])
  let chain (a b c : List ℕ) : Incidence :=
    if reverse then ([(0, 1, b), (0, 1, c), (0, 3, a)], [(0, 2, 1), (1, 2, 1)])
    else ([(0, 1, a), (0, 3, b), (0, 3, c)], [(0, 1, 1), (0, 2, 1)])
  match slot with
  | 0 => double [1] [2]
  | 1 => double [1, 2] []
  | 2 => chain [1] [] [2]
  | 3 => chain [2] [] [1]
  | 4 => chain [] [1] [2]
  | 5 => chain [] [] [1, 2]
  | 6 => chain [1, 2] [] []

/-- Both wall orientations, each with two double and five chain incidences. -/
def enumerate : List Incidence :=
  [false, true].flatMap fun b ↦ (List.finRange 7).map (incidence b)

/-- No repeated exchange records. -/
theorem distinct : enumerate.Nodup := by decide +kernel

/-- A bijection of rational vertices preserving images and each ordered marking. -/
abbrev Labels (f : Fin v → ℕ) (a b : Fin v) (σ : Fin v → Fin v) (r : Incidence) : Prop :=
  Function.Bijective σ ∧ r.1.length = v ∧
    ∀ i, r.1[(σ i).val]? = some (0, f i, (if a = i then [1] else []) ++
      (if b = i then [2] else []))

/-- The incidence records all vertices and edges, forgetting only the numbering
of the graph and the orientation of each covered edge. -/
def Represents (G : FixedGraphSupport tables v e) (marks : Fin 2 → Fin v) (r : Incidence) : Prop :=
  ∃ σ : Fin v → Fin v, Labels (fun i ↦ (G.image i).val) (marks 0) (marks 1) σ r ∧
    (List.ofFn fun j ↦ edge σ (G.endpoint j 0) (G.endpoint j 1) (G.cover j)).Perm r.2

private def Canonical (P : Incidence → Prop) : Prop :=
  ∃ r ∈ enumerate, P r ∧ ∀ s ∈ enumerate, P s → s = r

private abbrev canonicalDecidable (P : Incidence → Prop) [DecidablePred P] :
    Decidable (Canonical P) := by
  unfold Canonical
  infer_instance

attribute [local instance] canonicalDecidable

private theorem double_pattern : ∀ a b : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels twoImage a b σ r ∧ [edge σ 0 1 2].Perm r.2 := by
  decide +kernel

private theorem chain_pattern : ∀ (reverse : Bool) (a b : Fin 3), Canonical fun r ↦
    ∃ σ : Fin 3 → Fin 3, Labels (chainImage reverse) a b σ r ∧
      [edge σ 0 1 1, edge σ 0 2 1].Perm r.2 := by decide +kernel

private theorem represents_order (p : Fin v ≃ Fin v) (G : FixedGraphSupport tables v e)
    (marks : Fin 2 → Fin v) (r : Incidence) :
    Represents G marks r ↔ ∃ σ : Fin v → Fin v,
      Labels ((fun k ↦ (G.image k).val) ∘ p) (p.symm (marks 0)) (p.symm (marks 1)) σ r ∧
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
  obtain ⟨r, hr, hp, hu⟩ := h
  exact ⟨r, ⟨hrows.mem_iff.mpr hr, hp⟩, fun s hs ↦ hu s (hrows.mem_iff.mp hs.1) hs.2⟩

/-- Every rational support with both marks has a unique exchange incidence.
The vertex bijection need not be unique when the two leaves are unmarked. -/
theorem covers_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    (G : FixedGraphSupport tables (e + 1) e) (hG : G.degree = ![2, 0])
    (marks : Fin 2 → Fin (e + 1)) : ∃! r, r ∈ rows ∧ Represents G marks r := by
  apply canonical_unique hrows
  change Canonical (fun r ↦ Represents G marks r)
  rcases counts G hG with ⟨_, rfl, hd⟩ | ⟨_, rfl, hd⟩
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    simp only [represents_order p, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0), hd]
    exact double_pattern (p.symm (marks 0)) (p.symm (marks 1))
  · obtain ⟨p, reverse, hp, h₀, h₁⟩ := chain_order G hG
    simp only [represents_order p, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ h₀,
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ h₁, hd]
    exact chain_pattern reverse (p.symm (marks 0)) (p.symm (marks 1))

/-- Before fixing the number of vertices, the genus-zero equation rules out
cycles and forces every vertex genus to vanish. -/
theorem covers_of_genus_zero {rows : List Incidence} (hrows : rows.Perm enumerate)
    (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0])
    (g : Fin v → ℕ) (hg : (∑ i, g i) + e + 1 = v) (marks : Fin 2 → Fin v) :
    g = 0 ∧ ∃! r, r ∈ rows ∧ Represents G marks r := by
  have hv : v = e + 1 := by
    rcases counts G hG with h | h <;> omega
  subst v
  refine ⟨?_, covers_unique hrows G hG marks⟩
  funext i
  have h := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  change g i = 0
  omega

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoPoint
