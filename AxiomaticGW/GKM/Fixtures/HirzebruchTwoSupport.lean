/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverInventory
public import AxiomaticGW.GKM.Fixtures.ExceptionalAxisTransport

/-! # Marked genus-one fixed supports in class 2E on the first Hirzebruch surface

There is a single exceptional wall. A connected support is a double cover,
a chain of two simple covers or a pair of parallel edges. Markings distinguish
the two ends of a chain when the genus is on one of them, even though their
target images are the same.
-/

@[expose] public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow
open CurveReplay.OneBlowup (tables)
open SingleCoverInventory (Incidence)

variable {v e : ℕ}

/-- The distinguished image is 1 or, for the reverse orientation, 3. It carries
the elliptic vertex in the trees and the sole mark in the cycle. Rational vertices
precede the elliptic one, with ties resolved by image and then marking. -/
def incidence (reverse : Bool) (slot : Fin 8) : Incidence :=
  let p := if reverse then 3 else 1
  let q := if reverse then 1 else 3
  let chain (a b c : List ℕ) : Incidence :=
    if reverse then ([(0, q, b), (0, p, c), (1, p, a)], [(0, 1, 1), (0, 2, 1)])
    else ([(0, p, c), (0, q, b), (1, p, a)], [(0, 1, 1), (1, 2, 1)])
  match slot with
  | 0 => ([(0, q, []), (1, p, [1])], [(0, 1, 2)])
  | 1 => ([(0, q, [1]), (1, p, [])], [(0, 1, 2)])
  | 2 => chain [1] [] []
  | 3 => chain [] [1] []
  | 4 => chain [] [] [1]
  | 5 => ([(0, q, []), (0, q, []), (1, p, [1])], [(0, 2, 1), (1, 2, 1)])
  | 6 => ([(0, q, []), (0, q, [1]), (1, p, [])], [(0, 2, 1), (1, 2, 1)])
  | 7 => ([(0, 1, if reverse then [] else [1]), (0, 3, if reverse then [1] else [])],
      [(0, 1, 1), (0, 1, 1)])

/-- The sixteen incidences in orientation and slot order. -/
def enumerate : List Incidence :=
  [false, true].flatMap fun b ↦ (List.finRange 8).map (incidence b)

/-- Every address has a different exchange record. -/
theorem distinct : enumerate.Nodup := by decide +kernel

/-- The full degree singles out the exceptional wall and a total of two sheets. -/
theorem wall (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0]) :
    (∀ i, G.edgeIndex i = 2) ∧ ∑ i, (G.cover i : ℕ) = 2 :=
  (ExceptionalAxisTransport.oneBlowup_class_iff 2 G).mp (hG.trans (by decide +kernel))

/-- The two endpoint pairs agree up to exchanging the flags. -/
abbrev Pair {α : Type} (a b x y : α) :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

private theorem images (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0]) (i : Fin e) :
    Pair (G.image (G.endpoint i 0)) (G.image (G.endpoint i 1)) 1 3 := by
  have h := G.incident i
  rw [(wall G hG).1 i] at h
  exact h

private theorem ends (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0]) (i : Fin e) :
    G.endpoint i 0 ≠ G.endpoint i 1 := by
  intro he
  have h := images G hG i
  rw [he] at h
  rcases h with h | h <;> omega

private theorem bound (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0]) :
    v ≤ e + 1 := by
  let gr := StableGraphCode.incidenceGraph G.endpoint
  let f : Fin e → gr.edgeSet := fun j ↦ ⟨s(G.endpoint j 0, G.endpoint j 1),
    (SimpleGraph.mem_edgeSet _).mpr ⟨ends G hG j, Or.inl ⟨j, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨a, ha⟩
    induction a using Sym2.inductionOn with
    | _ x y =>
      have h : gr.Adj x y := (SimpleGraph.mem_edgeSet _).mp ha
      rcases h.2 with ⟨j, hj | hj⟩ | ⟨j, hj | hj⟩ <;>
        refine ⟨j, Subtype.ext ?_⟩ <;> dsimp only [f] <;> rw [hj.1, hj.2] <;>
        exact Sym2.eq_swap ..
  simpa only [Nat.card_fin] using G.connected.card_vert_le_card_edgeSet_add_one.trans
    (Nat.add_le_add_right (Nat.card_le_card_of_surjective f onto) 1)

/-- Either a single double cover, two parallel simple covers, or two simple
covers on three vertices. The count already follows before assigning genera. -/
theorem counts (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0]) :
    (v = 2 ∧ e = 1 ∧ ∀ i, (G.cover i : ℕ) = 2) ∨
    ((v = 2 ∨ v = 3) ∧ e = 2 ∧ ∀ i, (G.cover i : ℕ) = 1) := by
  have hs := (wall G hG).2
  have he : e ≤ 2 := by
    calc
      e = ∑ _ : Fin e, 1 := by simp
      _ ≤ ∑ j, (G.cover j : ℕ) := Finset.sum_le_sum fun j _ ↦ (G.cover j).pos
      _ = 2 := hs
  have hp : 0 < e := by
    by_contra! hz
    obtain rfl : e = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    omega
  have hv : 2 ≤ v := by
    have h := ends G hG ⟨0, hp⟩
    omega
  have hu := bound G hG
  rcases show e = 1 ∨ e = 2 by omega with rfl | rfl
  · rw [Fin.sum_univ_one] at hs
    exact Or.inl ⟨by omega, rfl, fun i ↦ (Subsingleton.elim (0 : Fin 1) i) ▸ hs⟩
  · rw [Fin.sum_univ_two] at hs
    have h₀ := (G.cover 0).pos
    have h₁ := (G.cover 1).pos
    refine Or.inr ⟨by omega, rfl, ?_⟩
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

/-- Unordered endpoints in the new numbering. Repeated edges remain separate list entries. -/
def edge (σ : Fin v → Fin v) (x y : Fin v) (d : ℕ) : ℕ × ℕ × ℕ :=
  (min (σ x).val (σ y).val, max (σ x).val (σ y).val, d)

/-- A vertex renumbering must preserve all genus, fixed-image and marking labels. -/
abbrev Labels (g f : Fin v → ℕ) (m : Fin v) (σ : Fin v → Fin v) (r : Incidence) : Prop :=
  Function.Bijective σ ∧ r.1.length = v ∧
    ∀ i, r.1[(σ i).val]? = some (g i, f i, if m = i then [1] else [])

/-- Agreement of a marked graph with one incidence up to vertex numbering,
edge order and the choice of direction of each source edge. -/
def Represents (G : FixedGraphSupport tables v e) (g : Fin v → ℕ) (marks : Fin 1 → Fin v)
    (r : Incidence) : Prop :=
  ∃ σ : Fin v → Fin v, Labels g (fun i ↦ (G.image i).val) (marks 0) σ r ∧
    (List.ofFn fun j ↦ edge σ (G.endpoint j 0) (G.endpoint j 1) (G.cover j)).Perm r.2

/-- Every one-marked connected support satisfying the genus-one equation has an
incidence in the list, independently of the value of any insertion. -/
def Complete (rows : List Incidence) : Prop :=
  ∀ {v e : ℕ} (G : FixedGraphSupport tables v e), G.degree = ![2, 0] →
    ∀ g : Fin v → ℕ, (∑ i, g i) + e = v → ∀ marks : Fin 1 → Fin v,
      ∃ r ∈ rows, Represents G g marks r

private theorem chain_shape : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) →
    ∃ p : Fin 3 → Fin 3, Function.Bijective p ∧ Pair a b (p 0) (p 1) ∧ Pair c d (p 0) (p 2) := by
  decide +kernel

/-- If the support is a genus-one tree, exactly one vertex carries the genus. -/
theorem one_genus (g : Fin v → ℕ) (hg : ∑ i, g i = 1) :
    ∃ t, g = fun i ↦ if t = i then 1 else 0 := by
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, g i ≠ 0 by omega)
  have hle := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
  refine ⟨t, ?_⟩
  funext i
  split
  · subst i
    omega
  · rename_i h
    have hp := Finset.sum_le_sum_of_subset (Finset.subset_univ ({t, i} : Finset (Fin v)))
      (f := g)
    rw [Finset.sum_pair h] at hp
    omega

/-- After renumbering, a pair in either orientation gives the same covered edge. -/
theorem edge_of_pair (p : Fin v ≃ Fin v) (σ : Fin v → Fin v) {a b i j : Fin v}
    (h : Pair a b (p i) (p j)) (d : ℕ) :
    edge (σ ∘ p.symm) a b d = edge σ i j d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [edge, Function.comp_apply, Equiv.symm_apply_apply]
  rw [min_comm, max_comm]

private theorem labels_of_order (p : Fin v ≃ Fin v) {g f : Fin v → ℕ} {m : Fin v}
    {σ : Fin v → Fin v} {r : Incidence}
    (h : Labels (g ∘ p) (f ∘ p) (p.symm m) σ r) : Labels g f m (σ ∘ p.symm) r := by
  refine ⟨h.1.comp p.symm.bijective, h.2.1, ?_⟩
  intro i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, p.symm.injective.eq_iff]
    using h.2.2 (p.symm i)

/-- The two fixed images in increasing order. -/
def twoImage : Fin 2 → ℕ := ![1, 3]

/-- The fixed images of a two-edge chain in center-first order. -/
def chainImage (reverse : Bool) : Fin 3 → ℕ :=
  if reverse then ![3, 1, 1] else ![1, 3, 3]

/-- Order a two-vertex support by image, preserving every covered edge. -/
theorem two_order (G : FixedGraphSupport tables 2 e) (hG : G.degree = ![2, 0])
    (j : Fin e) : ∃ p : Fin 2 ≃ Fin 2, (fun k ↦ (G.image k).val) ∘ p = twoImage ∧
      ∀ i, Pair (G.endpoint i 0) (G.endpoint i 1) (p 0) (p 1) := by
  obtain ⟨a, b, ha, hb⟩ : ∃ a b, G.image a = 1 ∧ G.image b = 3 := by
    rcases images G hG j with h | h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h.2, h.1⟩
  have hab : a ≠ b := by
    intro h
    rw [h] at ha
    omega
  have bij : ∀ a b : Fin 2, a ≠ b → Function.Bijective ![a, b] := by decide +kernel
  let p := Equiv.ofBijective ![a, b] (bij a b hab)
  refine ⟨p, ?_, ?_⟩
  · funext i
    fin_cases i
    · change (G.image a).val = 1
      rw [ha]
      rfl
    · change (G.image b).val = 3
      rw [hb]
      rfl
  · intro i
    have hne := ends G hG i
    change Pair _ _ a b
    unfold Pair
    omega

/-- Order the center first and then the leaf of each edge in source-edge order. -/
theorem chain_order (G : FixedGraphSupport tables 3 2) (hG : G.degree = ![2, 0]) :
    ∃ (p : Fin 3 ≃ Fin 3) (reverse : Bool),
      (fun k ↦ (G.image k).val) ∘ p = chainImage reverse ∧
      Pair (G.endpoint 0 0) (G.endpoint 0 1) (p 0) (p 1) ∧
      Pair (G.endpoint 1 0) (G.endpoint 1 1) (p 0) (p 2) := by
  have all (i : Fin 3) : i = G.endpoint 0 0 ∨ i = G.endpoint 0 1 ∨
      i = G.endpoint 1 0 ∨ i = G.endpoint 1 1 := by
    have path := (StableGraphCode.reachable_iff G.endpoint _ _).mp
      (G.connected.preconnected (G.endpoint 0 0) i)
    induction path with
    | refl => exact Or.inl rfl
    | tail _ step _ =>
      obtain ⟨j, hj | hj⟩ := step <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.reduceFinMk] at hj <;> omega
  obtain ⟨u, hu, h₀, h₁⟩ := chain_shape _ _ _ _ (ends G hG 0) (ends G hG 1) all
  let p := Equiv.ofBijective u hu
  have hi : Pair (G.image (p 0)) (G.image (p 1)) 1 3 ∧
      Pair (G.image (p 0)) (G.image (p 2)) 1 3 := by
    change Pair (G.image (u 0)) (G.image (u 1)) 1 3 ∧ Pair (G.image (u 0)) (G.image (u 2)) 1 3
    have h := images G hG 0
    have k := images G hG 1
    constructor
    · rcases h₀ with h₀ | h₀ <;> rw [h₀.1, h₀.2] at h <;> unfold Pair at * <;> omega
    · rcases h₁ with h₁ | h₁ <;> rw [h₁.1, h₁.2] at k <;> unfold Pair at * <;> omega
  refine ⟨p, decide (G.image (p 0) = 3), ?_, h₀, h₁⟩
  unfold Pair at hi
  funext i
  unfold chainImage
  have last (a b c : ℕ) : ![a, b, c] 2 = c := rfl
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;>
    fin_cases i <;> simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      last, Fin.zero_eta, Fin.reduceFinMk] <;> omega

private def Canonical (P : Incidence → Prop) : Prop :=
  ∃ b s, P (incidence b s) ∧ ∀ c t, P (incidence c t) → incidence c t = incidence b s

private abbrev canonicalDecidable (P : Incidence → Prop) [DecidablePred P] :
    Decidable (Canonical P) := by
  unfold Canonical
  infer_instance

attribute [local instance] canonicalDecidable

private theorem double_pattern : ∀ t m : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels (fun i ↦ if t = i then 1 else 0) twoImage m σ r ∧
      [edge σ 0 1 2].Perm r.2 := by decide +kernel

private theorem parallel_pattern : ∀ m : Fin 2, Canonical fun r ↦
    ∃ σ : Fin 2 → Fin 2, Labels 0 twoImage m σ r ∧
      [edge σ 0 1 1, edge σ 0 1 1].Perm r.2 := by decide +kernel

private theorem chain_pattern : ∀ (reverse : Bool) (t m : Fin 3), Canonical fun r ↦
    ∃ σ : Fin 3 → Fin 3, Labels (fun i ↦ if t = i then 1 else 0) (chainImage reverse) m σ r ∧
      [edge σ 0 1 1, edge σ 0 2 1].Perm r.2 := by decide +kernel

/-- Reorder the vertices before testing a one-marked incidence. This change
of numbering preserves the representation for any distribution of genera. -/
theorem represents_order (p : Fin v ≃ Fin v) (G : FixedGraphSupport tables v e)
    (g : Fin v → ℕ) (marks : Fin 1 → Fin v) (r : Incidence) :
    Represents G g marks r ↔ ∃ σ : Fin v → Fin v,
      Labels (g ∘ p) ((fun k ↦ (G.image k).val) ∘ p) (p.symm (marks 0)) σ r ∧
      (List.ofFn fun j ↦ edge (σ ∘ p.symm) (G.endpoint j 0) (G.endpoint j 1) (G.cover j)).Perm
        r.2 := by
  constructor
  · rintro ⟨σ, h, he⟩
    refine ⟨σ ∘ p, ⟨h.1.comp p.bijective, h.2.1, ?_⟩, ?_⟩
    · intro i
      simpa only [Function.comp_apply, Equiv.symm_apply_eq] using h.2.2 (p i)
    · simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using he
  · rintro ⟨σ, h, he⟩
    exact ⟨_, labels_of_order p h, he⟩

private theorem canonical_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    {P : Incidence → Prop} (h : Canonical P) : ∃! r, r ∈ rows ∧ P r := by
  obtain ⟨b, s, hs, hu⟩ := h
  have mem : ∀ b s, incidence b s ∈ enumerate := by decide +kernel
  refine ⟨_, ⟨hrows.mem_iff.mpr (mem b s), hs⟩, ?_⟩
  rintro r ⟨hr, hP⟩
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp (hrows.mem_iff.mp hr)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
  exact hu c t hP

/-- Uniqueness of the incidence, allowing different relabellings of the same
support when it has a nontrivial automorphism. -/
theorem covers_unique {rows : List Incidence} (hrows : rows.Perm enumerate)
    (G : FixedGraphSupport tables v e) (hG : G.degree = ![2, 0])
    (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v) (marks : Fin 1 → Fin v) :
    ∃! r, r ∈ rows ∧ Represents G g marks r := by
  apply canonical_unique hrows
  change Canonical (fun r ↦ Represents G g marks r)
  rcases counts G hG with ⟨rfl, rfl, hd⟩ | ⟨hv, rfl, hd⟩
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    obtain ⟨t, ht⟩ := one_genus (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      hd]
    exact double_pattern t (p.symm (marks 0))
  rcases hv with rfl | rfl
  · obtain ⟨p, hp, he⟩ := two_order G hG 0
    have ht : g ∘ p = 0 := by
      funext i
      have h := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (p i))
      change g (p i) = 0
      omega
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ (he 0),
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ (he 1), hd]
    exact parallel_pattern (p.symm (marks 0))
  · obtain ⟨p, reverse, hp, h₀, h₁⟩ := chain_order G hG
    obtain ⟨t, ht⟩ := one_genus (g ∘ p) ((Equiv.sum_comp p g).trans (by omega))
    simp only [represents_order p, ht, hp, List.ofFn_succ, List.ofFn_zero, edge_of_pair p _ h₀,
      show Fin.succ (0 : Fin 1) = 1 from rfl, edge_of_pair p _ h₁, hd]
    exact chain_pattern reverse t (p.symm (marks 0))

/-- Any exchange list equal up to order to the independently enumerated rows
covers every connected marked genus-one support at the full class 2E. -/
theorem covers {rows : List Incidence} (hrows : rows.Perm enumerate) : Complete rows := by
  intro v e G hG g hg marks
  exact (covers_unique hrows G hG g hg marks).exists

end AxiomaticGW.GKM.HirzebruchTwoWindow
