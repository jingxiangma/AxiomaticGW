/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnitAssembly
public import Mathlib.Data.Finset.Option

/-! # The parent partition of a marked separating divisor

Forgetting the distinguished marking erases it independently from the two
sets of legs. Whenever both resulting vertices are stable this partitions
the marked bridge orbits according to their unique downstairs stratum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit
open GiventalDivisorStrata GiventalNodeFactorization
open scoped Sym2

variable {S A B A' B' : Type} [Fintype S]
variable {l r l' r' d : ℕ}

/-- Forget the new marking on each component of an unordered bridge partition. -/
def forgetPartition (p : Sym2 (ℕ × Finset (Option S))) : Sym2 (ℕ × Finset S) :=
  p.map (fun a ↦ (a.1, a.2.eraseNone))

/-- A unit placed on the first component, with arbitrary original marking labels. -/
def leftLabels (e : A ⊕ B ≃ S) : Option A ⊕ B ≃ Option S :=
  (optionSumEquivLeft A B).symm.trans e.optionCongr

/-- A unit placed on the second component, with arbitrary original marking labels. -/
def rightLabels (e : A ⊕ B ≃ S) : A ⊕ Option B ≃ Option S :=
  (optionSumEquivRight A B).symm.trans e.optionCongr

private theorem forget_partition_of_side {X Y : Type}
    (f : X ⊕ Y ≃ Option S) (e : A ⊕ B ≃ S) (he : ∀ s, side f (some s) = side e s) :
    forgetPartition (partition l r f) = partition l r e := by
  have eq (i : Fin 2) : ((part l r f i).1, (part l r f i).2.eraseNone) = part l r e i := by
    refine Prod.ext rfl ?_
    ext s
    simp only [part, Finset.mem_eraseNone, Finset.mem_filter, Finset.mem_univ, true_and, he]
  exact congrArg₂ Sym2.mk (eq 0) (eq 1)

/-- Both stable placements have exactly the original partition after forgetting. -/
theorem forget_placements (e : A ⊕ B ≃ S) :
    forgetPartition (partition l r (leftLabels e)) = partition l r e ∧
      forgetPartition (partition l r (rightLabels e)) = partition l r e := by
  constructor <;> apply forget_partition_of_side <;> intro s
  · change Sum.elim _ _ (optionSumEquivLeft A B (some (e.symm s))) = _
    unfold side
    cases e.symm s <;> rfl
  · change Sum.elim _ _ (optionSumEquivRight A B (some (e.symm s))) = _
    unfold side
    cases e.symm s <;> rfl

open Classical in
/-- The set of partitions of all stable placements over a specified ordered
presentation. A graph orbit repeated by the endpoint exchange appears once. -/
def placementPartitions (l r : ℕ) (e : A ⊕ B ≃ S) : Finset (Sym2 (ℕ × Finset (Option S))) :=
  {partition l r (leftLabels e), partition l r (rightLabels e)}

section Disjoint
variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- Distinct downstairs bridge orbits have disjoint fibres of stable marked
placements, even if they use different labellings or component genus orderings. -/
theorem disjoint_placements (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (a' : StableArity l' (Option A')) (b' : StableArity r' (Option B'))
    (e : A ⊕ B ≃ S) (e' : A' ⊕ B' ≃ S) (hg : l + r = d) (hg' : l' + r' = d)
    (hne : TautologicalStratum.mk ((bridge a b).graph.relabel e)
        ((bridge a b).graph_totalGenus.trans hg) ≠
      TautologicalStratum.mk ((bridge a' b').graph.relabel e')
        ((bridge a' b').graph_totalGenus.trans hg')) :
    Disjoint (placementPartitions l r e) (placementPartitions l' r' e') := by
  classical
  have erase {p : Sym2 (ℕ × Finset (Option S))} {L R : ℕ} {X Y : Type}
      (u : X ⊕ Y ≃ S) (hp : p ∈ placementPartitions L R u) :
      forgetPartition p = partition L R u := by
    rcases Finset.mem_insert.mp hp with h | h
    · exact h ▸ (forget_placements u).1
    · exact (Finset.mem_singleton.mp h) ▸ (forget_placements u).2
  rw [Finset.disjoint_left]
  intro p h h'
  apply hne
  exact (bridge_stratum_eq_iff a b a' b' e e' hg hg').mpr ((erase e h).symm.trans (erase e' h'))

end Disjoint

/-- Canonical ordered presentation of the surviving legs. -/
def oldLabels (f : A ⊕ B ≃ Option S) :
    {s : S // side f (some s) = 0} ⊕ {s : S // side f (some s) ≠ 0} ≃ S :=
  Equiv.sumCompl _

omit [Fintype S] in
private theorem old_side (f : A ⊕ B ≃ Option S) (s : S) :
    side (oldLabels f) s = side f (some s) := by
  by_cases hs : side f (some s) = 0
  · rw [hs]
    change Sum.elim _ _ ((Equiv.sumCompl _).symm s) = 0
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x ↦ side f (some x) = 0) hs]
    rfl
  · have h₁ : side f (some s) = 1 := by
      have hlt := (side f (some s)).isLt
      omega
    rw [h₁]
    change Sum.elim _ _ ((Equiv.sumCompl _).symm s) = 1
    rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x ↦ side f (some x) = 0) hs]
    rfl

/-- Removing the new marking and putting it back on its recorded side recovers
the entire original labelled partition. This includes the rational tail case
before checking stability of the remaining legs. -/
theorem mem_old_placements (f : A ⊕ B ≃ Option S) :
    partition l r f ∈ placementPartitions l r (oldLabels f) := by
  classical
  have uniquePart {X Y : Type} (p : X ⊕ Y ≃ Option S) (h : ∀ t, side f t = side p t) :
      partition l r f = partition l r p := by
    have hp (i : Fin 2) : part l r f i = part l r p i := by
      refine Prod.ext rfl ?_
      ext t
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, h]
    exact congrArg₂ Sym2.mk (hp 0) (hp 1)
  by_cases h : side f none = 0
  · apply Finset.mem_insert.mpr
    left
    apply uniquePart
    rintro (_|s)
    · exact h
    · rw [← old_side f s]
      change Sum.elim _ _ ((oldLabels f).symm s) =
        Sum.elim _ _ (optionSumEquivLeft _ _ (some ((oldLabels f).symm s)))
      cases (oldLabels f).symm s <;> rfl
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_singleton.mpr
    apply uniquePart
    rintro (_|s)
    · change side f none = 1
      have hlt := (side f none).isLt
      omega
    · rw [← old_side f s]
      change Sum.elim _ _ ((oldLabels f).symm s) =
        Sum.elim _ _ (optionSumEquivRight _ _ (some ((oldLabels f).symm s)))
      cases (oldLabels f).symm s <;> rfl

omit [Fintype S] in
open Classical in
/-- A stable one-edge component becomes unstable on erasing the new marking
exactly when it is rational and its two external legs are the unit and a unique
old marking. The node supplies the third special point. -/
theorem unstable_iff_collision (g : ℕ) (x : Finset (Option S)) (stable : 2 ≤ 2 * g + x.card) :
    ¬ 2 ≤ 2 * g + x.eraseNone.card ↔ g = 0 ∧ ∃ s : S, x = {none, some s} := by
  classical
  constructor
  · intro fail
    have hg : g = 0 := by omega
    subst g
    have hn : none ∈ x := by
      by_contra hn
      have he := Finset.card_eraseNone_of_not_mem hn
      omega
    have hc := Finset.card_eraseNone_of_mem hn
    have h₁ : x.eraseNone.card = 1 := by omega
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h₁
    refine ⟨rfl, s, ?_⟩
    ext q
    cases q with
    | none => simp only [hn, Finset.mem_insert_self]
    | some t =>
      rw [← Finset.mem_eraseNone, hs]
      simp only [Finset.mem_singleton, Finset.mem_insert, reduceCtorEq, Option.some.injEq, false_or]
  · rintro ⟨rfl,s,rfl⟩
    have hn : none ∈ ({none, some s} : Finset (Option S)) := Finset.mem_insert_self ..
    rw [Finset.card_eraseNone_of_mem hn]
    have hn' : none ∉ ({some s} : Finset (Option S)) := by
      simp only [Finset.mem_singleton, reduceCtorEq, not_false_eq_true]
    rw [Finset.card_insert_of_notMem hn', Finset.card_singleton]
    decide


open PsiBoundaryExpansion
section WithLabelEquality
variable [DecidableEq S]

omit [Fintype S] in
private theorem tail_side (s : S) (x : Option S) :
    side (tailLabels s) x = 1 ↔ x = none ∨ x = some s := by
  cases x with
  | none => exact iff_of_true rfl (Or.inl rfl)
  | some t =>
    change Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)
      (if ht : t = s then .inr false else .inl ⟨t, ht⟩ : {i : S // i ≠ s} ⊕ Bool) = 1 ↔ _
    by_cases ht : t = s
    · rw [dif_pos ht]
      exact iff_of_true rfl (Or.inr (congrArg some ht))
    · rw [dif_neg ht]
      exact iff_of_false (show (0 : Fin 2) ≠ 1 by decide)
        (by simp only [reduceCtorEq, Option.some.injEq, ht, or_self, not_false_eq_true])

open Classical in
private theorem part_collision_iff {V : Type} (f : A ⊕ V ≃ Option S)
    (i : Fin 2) (s : S) : (part l r f i).2 = {none, some s} ↔
      ∀ x : Option S, (side f x = i ↔ side (tailLabels s) x = 1) := by
  constructor
  · intro he x
    have h := Finset.ext_iff.mp he x
    simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, tail_side] using h
  · intro h
    ext x
    simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, tail_side] using h x

private theorem other {i j : Fin 2} (h : i = 1 ↔ j = 1) : i = 0 ↔ j = 0 := by
  revert i j
  decide

open Classical in
/-- A rational two-leg part in either orientation is exactly the labelled
collision stratum used by the graph-class sum. -/
theorem bridge_eq_tail (f : A ⊕ B ≃ Option S) [Fintype A] [Fintype B]
    (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (st : StableArity (l + r) S) (s : S)
    (hs : (l = 0 ∧ (part l r f 0).2 = {none, some s}) ∨
      (r = 0 ∧ (part l r f 1).2 = {none, some s})) :
    ((bridge a b).stratum.relabel f) = (tailExpression (l + r) S st s).stratum := by
  change TautologicalStratum.mk ((bridge a b).graph.relabel f) _ =
    TautologicalStratum.mk
      ((bridge (tailMainStable st s) tailStable).graph.relabel (tailLabels s)) _
  rw [bridge_stratum_eq_iff a b (tailMainStable st s) tailStable f (tailLabels s) rfl rfl,
    partition, partition, Sym2.eq_iff]
  rcases hs with ⟨rfl,he⟩ | ⟨rfl,he⟩
  · right
    have h := (part_collision_iff f 0 s).mp he
    constructor
    · refine Prod.ext rfl ?_
      ext x
      simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and] using h x
    · refine Prod.ext (Nat.zero_add r).symm ?_
      ext x
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
      have hh := h x
      generalize side f x = i at *
      generalize side (tailLabels s) x = j at *
      fin_cases i <;> fin_cases j <;> simp_all
  · left
    have h := (part_collision_iff f 1 s).mp he
    constructor
    · refine Prod.ext rfl ?_
      ext x
      simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and] using other (h x)
    · refine Prod.ext rfl ?_
      ext x
      simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and] using h x


omit [DecidableEq S] in
private theorem part_card_left [Fintype A] (e : A ⊕ B ≃ S) :
    (part l r e 0).2.card = Fintype.card A := by
  classical
  rw [← Finset.card_univ (α := A)]
  symm
  apply Finset.card_bij (fun x _ ↦ e (.inl x))
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [side, e.symm_apply_apply]; rfl⟩
  · intro _ _ _ _ he
    exact Sum.inl.inj (e.injective he)
  · intro x hx
    have hx := (Finset.mem_filter.mp hx).2
    cases q : e.symm x with
    | inl a => exact ⟨a, Finset.mem_univ _, (e.symm_apply_eq.mp q).symm⟩
    | inr b =>
      change Sum.elim _ _ (e.symm x) = 0 at hx
      rw [q] at hx
      exact ((show (1 : Fin 2) ≠ 0 by decide) hx).elim

omit [DecidableEq S] in
private theorem part_card_right [Fintype B] (e : A ⊕ B ≃ S) :
    (part l r e 1).2.card = Fintype.card B := by
  classical
  rw [← Finset.card_univ (α := B)]
  symm
  apply Finset.card_bij (fun x _ ↦ e (.inr x))
  · intro x _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [side, e.symm_apply_apply]; rfl⟩
  · intro _ _ _ _ he
    exact Sum.inr.inj (e.injective he)
  · intro x hx
    have hx := (Finset.mem_filter.mp hx).2
    cases q : e.symm x with
    | inl a =>
      change Sum.elim _ _ (e.symm x) = 1 at hx
      rw [q] at hx
      exact ((show (0 : Fin 2) ≠ 1 by decide) hx).elim
    | inr b => exact ⟨b, Finset.mem_univ _, (e.symm_apply_eq.mp q).symm⟩

open Classical in
/-- Every marked stable bridge with stable base arity is either one of the
two placements of a stable bridge or an actual labelled rational-tail orbit.
The supplied downstairs labelling in the stable case is its canonical split
by the two sets of surviving labels. -/
theorem parent_or_collision [Fintype A] [Fintype B] (f : A ⊕ B ≃ Option S)
    (a : StableArity l (Option A)) (b : StableArity r (Option B)) (st : StableArity (l + r) S) :
    (StableArity l (Option {s : S // side f (some s) = 0}) ∧
      StableArity r (Option {s : S // side f (some s) ≠ 0}) ∧
      partition l r f ∈ placementPartitions l r (oldLabels f)) ∨
    ∃ s : S, (bridge a b).stratum.relabel f = (tailExpression (l + r) S st s).stratum := by
  classical
  have hL : Fintype.card {s : S // side f (some s) = 0} = (part l r f 0).2.eraseNone.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [part, Finset.mem_eraseNone, Finset.mem_filter, Finset.mem_univ, true_and]
  have hR : Fintype.card {s : S // side f (some s) ≠ 0} = (part l r f 1).2.eraseNone.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [part, Finset.mem_eraseNone, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize side f (some x) = i
    revert i
    decide
  by_cases hl : 2 ≤ 2 * l + (part l r f 0).2.eraseNone.card
  · by_cases hr : 2 ≤ 2 * r + (part l r f 1).2.eraseNone.card
    · left
      simp only [StableArity, Fintype.card_option, hL, hR]
      exact ⟨by omega, by omega, mem_old_placements f⟩
    · right
      have hb : 2 ≤ 2 * r + (part l r f 1).2.card := by
        rw [part_card_right]
        simp only [StableArity, Fintype.card_option] at b
        omega
      obtain ⟨hr,s,hs⟩ := (unstable_iff_collision _ _ hb).mp hr
      exact ⟨s, bridge_eq_tail f a b st s (Or.inr ⟨hr,hs⟩)⟩
  · right
    have ha : 2 ≤ 2 * l + (part l r f 0).2.card := by
      rw [part_card_left]
      simp only [StableArity, Fintype.card_option] at a
      omega
    obtain ⟨hl,s,hs⟩ := (unstable_iff_collision _ _ ha).mp hl
    exact ⟨s, bridge_eq_tail f a b st s (Or.inl ⟨hl,hs⟩)⟩


end WithLabelEquality

/-- Add the distinguished marking to this component. -/
def markPart (x : ℕ × Finset S) : ℕ × Finset (Option S) :=
  (x.1, Finset.insertNone x.2)

/-- Embed just the original markings on this component. -/
def oldPart (x : ℕ × Finset S) : ℕ × Finset (Option S) :=
  (x.1, x.2.map Function.Embedding.some)

open Classical in
/-- Attach the new marking to either member of an unordered pair of components. -/
def liftPartition (p : Sym2 (ℕ × Finset S)) : Finset (Sym2 (ℕ × Finset (Option S))) :=
  Sym2.lift ⟨fun x y ↦ {s(markPart x, oldPart y), s(oldPart x, markPart y)}, fun x y ↦ by
    dsimp only
    rw [Sym2.eq_swap (a := markPart y), Sym2.eq_swap (a := oldPart y), Finset.pair_comm]⟩ p

/-- The placement set depends only on the unordered old partition. -/
theorem placementPartitions_eq (e : A ⊕ B ≃ S) :
    placementPartitions l r e = liftPartition (partition l r e) := by
  classical
  have eL (s : S) : side (leftLabels e) (some s) = side e s := by
    change Sum.elim _ _ (optionSumEquivLeft A B (some (e.symm s))) = _
    unfold side
    cases e.symm s <;> rfl
  have eR (s : S) : side (rightLabels e) (some s) = side e s := by
    change Sum.elim _ _ (optionSumEquivRight A B (some (e.symm s))) = _
    unfold side
    cases e.symm s <;> rfl
  have on {V W : Type} (f : V ⊕ W ≃ Option S) (i : Fin 2) (hon : side f none = i)
      (ho : ∀ s, side f (some s) = side e s) : part l r f i = markPart (part l r e i) := by
    refine Prod.ext rfl ?_
    ext t
    cases t with
    | none => simp only [part, markPart, Finset.mem_filter, Finset.mem_univ, true_and, hon,
        Finset.none_mem_insertNone]
    | some s => simp only [part, markPart, Finset.mem_filter, Finset.mem_univ, true_and, ho,
        Finset.some_mem_insertNone]
  have off {V W : Type} (f : V ⊕ W ≃ Option S) (i : Fin 2) (hoff : side f none ≠ i)
      (ho : ∀ s, side f (some s) = side e s) : part l r f i = oldPart (part l r e i) := by
    refine Prod.ext rfl ?_
    ext t
    cases t with
    | none => simp only [part, oldPart, Finset.mem_filter, Finset.mem_univ, true_and, hoff,
        Finset.mem_map, Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false]
    | some s => simp only [part, oldPart, Finset.mem_filter, Finset.mem_univ, true_and, ho,
        Finset.mem_map, Function.Embedding.some_apply, Option.some.injEq, exists_eq_right]
  ext x
  simp only [placementPartitions, liftPartition, partition, Sym2.lift_mk, Finset.mem_insert,
    Finset.mem_singleton]
  rw [on (leftLabels e) 0 rfl eL, off (leftLabels e) 1 (show (0 : Fin 2) ≠ 1 by decide) eL,
    off (rightLabels e) 0 (show (1 : Fin 2) ≠ 0 by decide) eR, on (rightLabels e) 1 rfl eR]

/-- Every component of an unordered one-node partition remains stable. -/
def stablePartition (p : Sym2 (ℕ × Finset S)) : Prop :=
  ∀ x ∈ p, 2 ≤ 2 * x.1 + x.2.card

theorem stable_partition [Fintype A] [Fintype B] (e : A ⊕ B ≃ S)
    (a : StableArity l (Option A)) (b : StableArity r (Option B)) :
    stablePartition (partition l r e) := by
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · rw [part_card_left]
    change 2 ≤ 2 * l + Fintype.card A
    simp only [StableArity, Fintype.card_option] at a
    omega
  · rw [part_card_right]
    change 2 ≤ 2 * r + Fintype.card B
    simp only [StableArity, Fintype.card_option] at b
    omega

/-- Forgetting the distinguished leg makes the rational part of a collision
unstable. Hence a stable marked bridge and a collision have disjoint keys. -/
theorem tail_partition_unstable [DecidableEq S] (s : S) :
    ¬stablePartition (forgetPartition (partition d 0 (tailLabels s))) := by
  classical
  intro h
  have bad := h _ (Sym2.mem_mk_right _ _)
  change 2 ≤ 2 * 0 + (part d 0 (tailLabels s) 1).2.eraseNone.card at bad
  have hs : (part d 0 (tailLabels s) 1).2 = {none, some s} :=
    (part_collision_iff (tailLabels s) 1 s).mpr fun _ ↦ Iff.rfl
  have ha : 2 ≤ 2 * 0 + (part d 0 (tailLabels s) 1).2.card := by
    rw [part_card_right]
    decide
  exact (unstable_iff_collision _ _ ha).mpr ⟨rfl,s,hs⟩ bad

end AxiomaticGW.GKM.GiventalDivisorUnit
