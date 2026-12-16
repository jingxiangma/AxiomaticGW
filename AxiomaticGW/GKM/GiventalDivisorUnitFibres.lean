/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnitPartition

/-! # Stable marked fibres over the nodal divisor orbits

A choice of labelled presentation of each downstairs divisor gives a finite
set of placed strata upstairs. These sets are independent of the presentations,
pairwise disjoint, and cover exactly the complement of the collision sections.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit
open GiventalDivisorStrata GiventalNodeFactorization TautologicalStratum
open GiventalTailSewing PsiBoundaryExpansion

variable {d : ℕ} {S : Type} [Fintype S]

/-- A presentation of a one-node stratum at a fixed arithmetic genus. -/
inductive NodeChart (d : ℕ) (S : Type) [Fintype S] : Type 1
  | loop (l : ℕ) (s : StableArity l (Option (Option S))) (hg : l + 1 = d)
  | bridge {A B : Type} [Fintype A] [Fintype B] (l r : ℕ) (e : A ⊕ B ≃ S)
      (a : StableArity l (Option A)) (b : StableArity r (Option B)) (hg : l + r = d)

namespace NodeChart

/-- The actual quotient stratum of the chosen presentation. -/
def stratum : NodeChart d S → TautologicalStratum d S
  | .loop _ s q => mk (GiventalNodeFactorization.loop s).graph
      ((GiventalNodeFactorization.loop s).graph_totalGenus.trans q)
  | @NodeChart.bridge _ _ _ _ _ _ _ _ _ e a b q =>
    mk ((GiventalNodeFactorization.bridge a b).graph.relabel e)
      ((GiventalNodeFactorization.bridge a b).graph_totalGenus.trans q)

/-- A loop has no separating partition. A bridge has its unordered
genus-labelled partition, including components without external marks. -/
def key : NodeChart d S → Option (Sym2 (ℕ × Finset S))
  | .loop .. => none
  | @NodeChart.bridge _ _ _ _ _ _ _ l r e _ _ _ => some (partition l r e)

/-- Equality of charted strata at fixed genus is decided by their node keys. -/
theorem stratum_eq_iff (x y : NodeChart d S) : x.stratum = y.stratum ↔ x.key = y.key := by
  cases x with
  | loop l s q =>
    cases y with
    | loop L t v =>
      have he : l = L := by omega
      subst L
      exact iff_of_true rfl rfl
    | bridge L R f a b v =>
      refine iff_of_false (fun he ↦ ?_) (fun h ↦ by cases h)
      exact (show (1 : ℕ) ≠ 2 by decide) (congrArg vertexCount he)
  | bridge l r e a b q =>
    cases y with
    | loop L s v =>
      refine iff_of_false (fun he ↦ ?_) (fun h ↦ by cases h)
      exact (show (2 : ℕ) ≠ 1 by decide) (congrArg vertexCount he)
    | bridge _ _ f a' b' q' =>
      exact (bridge_stratum_eq_iff a b a' b' e f q q').trans ⟨congrArg some, Option.some.inj⟩

open Classical in
/-- Mark each component once, then take the set of distinct quotient orbits. -/
def placements : NodeChart d S → Finset (TautologicalStratum d (Option S))
  | .loop l s q => {(NodeChart.loop l s.option q).stratum}
  | @NodeChart.bridge _ _ _ _ _ _ _ l r e a b q =>
    {(NodeChart.bridge l r (leftLabels e) a.option b q).stratum,
     (NodeChart.bridge l r (rightLabels e) a b.option q).stratum}

open Classical in
private def markedKeys :
    Option (Sym2 (ℕ × Finset S)) → Finset (Option (Sym2 (ℕ × Finset (Option S))))
  | none => {none}
  | some p => (liftPartition p).map Function.Embedding.some

/-- Membership in a placement fibre depends only on the two quotient keys. -/
private theorem mem_placements (x : NodeChart d S) (y : NodeChart d (Option S)) :
    y.stratum ∈ x.placements ↔ y.key ∈ markedKeys x.key := by
  classical
  cases x with
  | loop l s q =>
    exact Finset.mem_singleton.trans ((y.stratum_eq_iff (.loop l s.option q)).trans
      Finset.mem_singleton.symm)
  | bridge l r e a b q =>
    change _ ↔ y.key ∈ (liftPartition (partition l r e)).map _
    rw [← placementPartitions_eq e]
    simp only [placements, placementPartitions, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_map, Function.Embedding.some_apply, stratum_eq_iff, key]
    constructor
    · rintro (he|he)
      · exact ⟨_, Or.inl rfl, he.symm⟩
      · exact ⟨_, Or.inr rfl, he.symm⟩
    · rintro ⟨_, he|he, hkey⟩
      · exact Or.inl (hkey.symm.trans (congrArg some he))
      · exact Or.inr (hkey.symm.trans (congrArg some he))

/-- Every member of the placement set is itself charted by a one-node graph. -/
theorem exists_chart_of_mem (x : NodeChart d S) {z : TautologicalStratum d (Option S)}
    (hz : z ∈ x.placements) : ∃ y : NodeChart d (Option S), y.stratum = z := by
  classical
  cases x with
  | loop l s q =>
    exact ⟨.loop l s.option q, (Finset.mem_singleton.mp hz).symm⟩
  | bridge l r e a b q =>
    rcases Finset.mem_insert.mp hz with he|he
    · exact ⟨.bridge l r (leftLabels e) a.option b q, he.symm⟩
    · exact ⟨.bridge l r (rightLabels e) a b.option q, (Finset.mem_singleton.mp he).symm⟩

/-- Rechoosing a representative of a base orbit gives the same marked fibre. -/
theorem placements_congr {x y : NodeChart d S} (he : x.stratum = y.stratum) :
    x.placements = y.placements := by
  have hkey := (x.stratum_eq_iff y).mp he
  ext z
  constructor
  · intro hz
    obtain ⟨w,rfl⟩ := x.exists_chart_of_mem hz
    rwa [mem_placements, ← hkey, ← mem_placements]
  · intro hz
    obtain ⟨w,rfl⟩ := y.exists_chart_of_mem hz
    rwa [mem_placements, hkey, ← mem_placements]


/-- Nodal divisor charts exhaust the nodal part of the quotient enumerator. -/
theorem exists_of_nodal (st : StableArity d S) {z : TautologicalStratum d S}
    (hz : z ∈ nodalDivisors d S) : ∃ x : NodeChart d S, x.stratum = z := by
  obtain ⟨hz,hnode⟩ := Finset.mem_filter.mp hz
  cases (mem_divisors st z).mp hz with
  | kappa => exact (hnode rfl).elim
  | psi => exact (hnode rfl).elim
  | irr l s => exact ⟨.loop l s rfl,rfl⟩
  | sep l r e a b => exact ⟨.bridge l r e a b rfl,rfl⟩

theorem mem_nodal (st : StableArity d S) (x : NodeChart d S) :
    x.stratum ∈ nodalDivisors d S := by
  cases x with
  | loop l s q =>
    subst d
    exact Finset.mem_filter.mpr ⟨(mem_divisors st _).mpr (.irr l s), Nat.one_ne_zero⟩
  | bridge l r e a b q =>
    subst d
    exact Finset.mem_filter.mpr ⟨(mem_divisors st _).mpr (.sep l r e a b), Nat.one_ne_zero⟩

private theorem forget_key (x : NodeChart d S) (y : NodeChart d (Option S))
    (hy : y.stratum ∈ x.placements) : y.key.map forgetPartition = x.key := by
  classical
  cases x with
  | loop l s q =>
    have h := (y.stratum_eq_iff (.loop l s.option q)).mp (Finset.mem_singleton.mp hy)
    rw [h]
    rfl
  | bridge l r e a b q =>
    rcases Finset.mem_insert.mp hy with he|he
    · have h := (y.stratum_eq_iff (.bridge l r (leftLabels e) a.option b q)).mp he
      rw [h]
      exact congrArg some (forget_placements e).1
    · have h := (y.stratum_eq_iff (.bridge l r (rightLabels e) a b.option q)).mp
        (Finset.mem_singleton.mp he)
      rw [h]
      exact congrArg some (forget_placements e).2

/-- Distinct old strata have disjoint upstairs orbit sets. -/
theorem disjoint {x y : NodeChart d S} (h : x.stratum ≠ y.stratum) :
    Disjoint x.placements y.placements := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨w,rfl⟩ := x.exists_chart_of_mem hx
  exact h ((x.stratum_eq_iff y).mpr ((x.forget_key w hx).symm.trans (y.forget_key w hy)))

variable [DecidableEq S]

private def tailChart (st : StableArity d S) (i : S) : NodeChart d (Option S) :=
  .bridge d 0 (tailLabels i) (tailMainStable st i) tailStable rfl

/-- Stable placements avoid every marked collision stratum. -/
theorem avoid_collision (x : NodeChart d S) (st : StableArity d S)
    {z : TautologicalStratum d (Option S)} (hz : z ∈ x.placements) :
    z ∉ collisionStrata st := by
  intro hc
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp hc
  have hy : (tailChart st i).stratum ∈ x.placements := by
    rw [show (tailChart st i).stratum = z from he]
    exact hz
  have h := x.forget_key _ hy
  cases x with
  | loop l s q => cases h
  | bridge l r e a b q =>
    change some (forgetPartition (partition d 0 (tailLabels i))) = some (partition l r e) at h
    exact tail_partition_unstable i ((Option.some.inj h).symm ▸ stable_partition e a b)

/-- Every upstairs nodal orbit outside the collision sections has a stable parent. -/
theorem exists_parent (st : StableArity d S) {z : TautologicalStratum d (Option S)}
    (hz : z ∈ nodalDivisors d (Option S)) (hc : z ∉ collisionStrata st) :
    ∃ x : NodeChart d S, z ∈ x.placements := by
  classical
  obtain ⟨y,rfl⟩ := exists_of_nodal st.option hz
  cases y with
  | loop l s q =>
    subst d
    have sl : StableArity l (Option (Option S)) := by
      simp only [StableArity, Fintype.card_option] at st ⊢
      omega
    exact ⟨.loop l sl rfl, Finset.mem_singleton_self _⟩
  | bridge l r e a b q =>
    subst d
    rcases parent_or_collision e a b st with ⟨sl,sr,hp⟩ | ⟨s,he⟩
    · refine ⟨.bridge l r (oldLabels e) sl sr rfl, (mem_placements _ _).mpr ?_⟩
      change some (partition l r e) ∈ (liftPartition (partition l r (oldLabels e))).map _
      rw [← placementPartitions_eq (oldLabels e)]
      exact Finset.mem_map.mpr ⟨_,hp,rfl⟩
    · apply (hc _).elim
      exact Finset.mem_map.mpr ⟨s,Finset.mem_univ _,he.symm⟩

open Classical in
/-- Summing the comparison on each individual nodal chart gives the sum
over all distinct stable placements. The input equality is tested on bare
one-node charts, independent of how their external markings are presented. -/
theorem sum_fibres {M : Type*} [AddCommMonoid M] (st : StableArity d S)
    (f : TautologicalStratum d S → M) (u : TautologicalStratum d (Option S) → M)
    (hf : ∀ x : NodeChart d S, f x.stratum = ∑ z ∈ x.placements, u z) :
    (∑ z ∈ nodalDivisors d S, f z) =
      ∑ z ∈ nodalDivisors d (Option S) \ collisionStrata st, u z := by
  classical
  let xs := nodalDivisors d S
  let rep (x : xs) := (exists_of_nodal st x.property).choose
  have rep_eq (x : xs) : (rep x).stratum = x.val := (exists_of_nodal st x.property).choose_spec
  have cover : xs.attach.biUnion (fun x ↦ (rep x).placements) =
      nodalDivisors d (Option S) \ collisionStrata st := by
    ext z
    rw [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨x,_,hz⟩
      obtain ⟨w,rfl⟩ := (rep x).exists_chart_of_mem hz
      exact ⟨w.mem_nodal st.option, (rep x).avoid_collision st hz⟩
    · rintro ⟨hz,hc⟩
      obtain ⟨x,hx⟩ := exists_parent st hz hc
      let y : xs := ⟨x.stratum,x.mem_nodal st⟩
      exact ⟨y,Finset.mem_attach _ _, (placements_congr (rep_eq y)).symm ▸ hx⟩
  rw [← cover, Finset.sum_biUnion, ← Finset.sum_attach xs f]
  · apply Finset.sum_congr rfl
    intro x _
    rw [← rep_eq x]
    exact hf _
  · intro x _ y _ h
    exact disjoint (fun he ↦ h (Subtype.ext ((rep_eq x).symm.trans (he.trans (rep_eq y)))))

end NodeChart
end AxiomaticGW.GKM.GiventalDivisorUnit
