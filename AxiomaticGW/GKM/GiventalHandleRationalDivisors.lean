/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorIndex
public import AxiomaticGW.GKM.SurfacePacketEllipticFirstOrder

/-! # The rational divisor frame with two ordered node markings

A rational bridge is determined by the markings on the vertex of the first
branch. If the two branches are together, the other vertex is a stable tail
of old markings. If they are apart, both vertices contain an old marking and
the proper branch-labelled partitions enumerate exactly these orbits.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleRationalDivisors

open GiventalEllipticSelfPullback GiventalEllipticDivisorShapes GiventalEllipticTailCut
open GiventalRationalTailRestriction GiventalDivisorStrata TautologicalStratum
open scoped Sym2

variable {S : Type} [Fintype S] [DecidableEq S]

private abbrev Marks (S : Type) := Option (Option S)

/-- A tail disjoint from both ordered node flags is a subset of at least two old marks. -/
abbrev Tail (S : Type) := {t : Finset S // 2 ≤ t.card}

/-- The two rational vertices with their original tail labels and both node flags on the left. -/
def sameSplit (t : Tail S) : Split (Option (Option S)) :=
  let h : StableArity 1 (Option {x : S // x ∉ t.val}) := by
    simp only [StableArity, Fintype.card_option]; omega
  let k : StableArity 0 (Option {x : S // x ∈ t.val}) := by
    simp only [StableArity, Fintype.card_option, Fintype.card_coe]; have := t.property; omega
  ⟨Option (Option {x : S // x ∉ t.val}), {x : S // x ∈ t.val},
    StableArity.double_option_iff.mpr h, k, cutLabels (tailEquiv t.val)⟩

/-- The rational graph of the elliptic tail index after adjoining both flags to the main side. -/
def sameSide (t : Tail S) : TautologicalStratum 0 (Option (Option S)) :=
  (sameSplit t).expression.stratum

private def first (q : Split (Marks S)) (u : Marks S) : Bool := q.side u == q.side none

private def group (q : Split (Marks S)) (b : Bool) : Finset (Marks S) :=
  Finset.univ.filter (fun u ↦ first q u = b)

omit [DecidableEq S] in
private theorem mem_group (q : Split (Marks S)) (b : Bool) (u : Marks S) :
    u ∈ group q b ↔ first q u = b  := by
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq S] in
private theorem partition_group (q : Split (Marks S)) :
    partition 0 0 q.labels = s((0, group q true), (0, group q false)) := by
  have side' (u : Marks S) :
      side q.labels u = (if q.side u then 1 else 0 : Fin 2) := by
    unfold side Split.side
    cases q.labels.symm u <;> rfl
  have part' (j : Fin 2) : part 0 0 q.labels j = (0, group q ((j == 1) == q.side none)) := by
    apply Prod.ext
    · fin_cases j <;> rfl
    · ext u
      change u ∈ Finset.univ.filter (fun x ↦ side q.labels x = j) ↔ u ∈ group q _
      rw [Finset.mem_filter, mem_group]
      simp only [Finset.mem_univ, true_and, side', first]
      fin_cases j <;> cases q.side u <;> cases q.side none <;> decide
  rw [partition, part', part']
  cases q.side none
  · rfl
  · exact Sym2.eq_swap

omit [DecidableEq S] in
private theorem stratum_iff (q r : Split (Marks S)) :
    q.expression.stratum = r.expression.stratum ↔ ∀ u, first q u = first r u := by
  rw [show q.expression.stratum = r.expression.stratum ↔ partition 0 0 q.labels =
    partition 0 0 r.labels from bridge_stratum_eq_iff q.hl q.hr r.hl r.hr _ _ rfl rfl,
    partition_group, partition_group, Sym2.eq_iff]
  constructor
  · rintro (⟨eq,_⟩|⟨eq,_⟩)
    · have he : group q true = group r true := congrArg Prod.snd eq
      intro u
      have h := Finset.ext_iff.mp he u
      rw [mem_group, mem_group] at h
      exact (show ∀ a b : Bool, (a = true ↔ b = true) → a = b by decide) _ _ h
    · have he : group q true = group r false := congrArg Prod.snd eq
      have h := (Finset.ext_iff.mp he none).mp ((mem_group _ _ _).mpr (beq_self_eq_true _))
      have hbad := (mem_group _ _ _).mp h
      simp only [first, beq_self_eq_true, reduceCtorEq] at hbad
  · intro h
    left
    have he (b : Bool) : group q b = group r b := by
      ext u
      rw [mem_group, mem_group, h]
    exact ⟨congrArg (fun v ↦ ((0 : ℕ), v)) (he true),
      congrArg (fun v ↦ ((0 : ℕ), v)) (he false)⟩

omit [DecidableEq S] in
private theorem group_two (q : Split (Marks S)) (b : Bool) : 2 ≤ (group q b).card := by
  have L : 2 ≤ Fintype.card q.left := by
    have h := q.hl
    simp only [StableArity, Fintype.card_option] at h
    omega
  have R : 2 ≤ Fintype.card q.right := by
    have h := q.hr
    simp only [StableArity, Fintype.card_option] at h
    omega
  by_cases eq : (false == q.side none) = b
  · let f (v : q.left) : ↥(group q b) := ⟨q.labels (.inl v), (mem_group ..).mpr (by
      simpa only [first, Split.side, Equiv.symm_apply_apply, Sum.isRight_inl] using eq)⟩
    have inj : Function.Injective f := fun x y h ↦ Sum.inl.inj (q.labels.injective
      (congrArg Subtype.val h))
    exact L.trans ((Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_coe _))
  · have hi : (true == q.side none) = b :=
      (show ∀ a b : Bool, (false == a) ≠ b → (true == a) = b by decide) _ _ eq
    let f (v : q.right) : ↥(group q b) := ⟨q.labels (.inr v), (mem_group ..).mpr (by
      simpa only [first, Split.side, Equiv.symm_apply_apply, Sum.isRight_inr] using hi)⟩
    have inj : Function.Injective f := fun x y h ↦ Sum.inr.inj (q.labels.injective
      (congrArg Subtype.val h))
    exact R.trans ((Fintype.card_le_of_injective f inj).trans_eq (Fintype.card_coe _))

private theorem canonical_old (t : Tail S) (u : S) :
    first (sameSplit t) (some (some u)) = !decide (u ∈ t.val) := by
  let q := sameSplit t
  have noneL : q.labels.symm none = .inl none := q.labels.symm_apply_eq.mpr rfl
  change ((q.labels.symm (some (some u))).isRight == (q.labels.symm none).isRight) = _
  rw [noneL]
  by_cases hu : u ∈ t.val
  · have v : q.labels.symm (some (some u)) = .inr ⟨u,hu⟩ := q.labels.symm_apply_eq.mpr rfl
    simp only [v, hu, decide_true]; rfl
  · have v : q.labels.symm (some (some u)) = .inl (some (some ⟨u,hu⟩)) :=
      q.labels.symm_apply_eq.mpr rfl
    simp only [v, hu, decide_false]; rfl

private theorem canonical_second (t : Tail S) : first (sameSplit t) (some none) = true := rfl

omit [Fintype S] [DecidableEq S] in
private theorem opposite_second (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    first (labelled n e i) (some none) = false :=
  beq_eq_false_iff_ne.mpr (labelled_branches n e i).symm

private theorem same_injective : Function.Injective (sameSide (S := S)) := by
  intro t u h
  apply Subtype.ext
  ext x
  have hx := (stratum_iff (sameSplit t) (sameSplit u)).mp h (some (some x))
  rw [canonical_old, canonical_old] at hx
  by_cases ht : x ∈ t.val <;> by_cases hu : x ∈ u.val <;> simp_all

private theorem split_cases (n : ℕ) (e : Old n ≃ S) (q : Split (Marks S)) :
    (∃ t : Tail S, sameSide t = q.expression.stratum) ∨
      ∃ i : Index n, (labelled n e i).expression.stratum = q.expression.stratum := by
  classical
  by_cases together : first q (some none) = true
  · left
    let t := Finset.univ.filter (fun x : S ↦ first q (some (some x)) = false)
    let incl : S ↪ Marks S := Function.Embedding.some.trans Function.Embedding.some
    have he : group q false = t.map incl := by
      ext u
      rw [mem_group, Finset.mem_map]
      rcases u with _ | (_ | x)
      · simp only [first, beq_self_eq_true, incl, Function.Embedding.trans_apply,
          Function.Embedding.some_apply, reduceCtorEq, and_false, exists_false]
      · simp only [together, incl, Function.Embedding.trans_apply, Function.Embedding.some_apply,
          reduceCtorEq, Option.some.injEq, and_false, exists_false]
      · constructor
        · intro h
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
        · rintro ⟨v, hv, eq⟩
          have key : v = x := Option.some.inj (Option.some.inj eq)
          subst v
          exact (Finset.mem_filter.mp hv).2
    have ht := group_two q false
    rw [he, Finset.card_map] at ht
    refine ⟨⟨t,ht⟩, (stratum_iff (sameSplit ⟨t,ht⟩) q).mpr ?_⟩
    rintro (_ | (_ | x))
    · simp only [first, beq_self_eq_true]
    · exact (canonical_second _).trans together.symm
    · rw [canonical_old]
      change (!decide (x ∈ t)) = _
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
      cases first q (some (some x)) <;> rfl
  · right
    let f (x : S) := first q (some (some x))
    have onto : Function.Surjective f := by
      intro b
      by_contra! h
      have sub : group q b ⊆ {if b then none else some none} := by
        intro u hu
        have hmem := (mem_group q b u).mp hu
        rcases u with _ | (_ | x)
        · simp only [first, beq_self_eq_true] at hmem
          subst b; simp only [↓reduceIte, Finset.mem_singleton]
        · cases b
          · exact Finset.mem_singleton_self _
          · exact (together hmem).elim
        · exact (h x hmem).elim
      have hc := Finset.card_le_card sub
      rw [Finset.card_singleton] at hc
      have := group_two q b
      omega
    obtain ⟨i,hi,_⟩ := labelled_partition_unique n e f onto
    refine ⟨i,(stratum_iff _ _).mpr ?_⟩
    rintro (_ | (_ | s))
    · simp only [first, beq_self_eq_true]
    · exact (opposite_second n e i).trans (Bool.eq_false_of_not_eq_true together).symm
    · exact hi s

private abbrev Slot (S : Type) (n : ℕ) := Option (Marks S) ⊕ (Tail S ⊕ Index n)

private def orbit (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S) :
    Slot S n → TautologicalStratum 0 (Marks S) :=
  Sum.elim (GiventalDivisorUnit.smoothShape (StableArity.double_option_iff.mpr s))
    (Sum.elim sameSide (fun i ↦ (labelled n e i).expression.stratum))

omit [DecidableEq S] in
private theorem split_edge (q : Split (Marks S)) : q.expression.stratum.edgeCount = 1 := rfl

private theorem orbit_injective (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S) :
    Function.Injective (orbit s n e) := by
  have edge (u : Option (Marks S)) : (orbit s n e (.inl u)).edgeCount = 0 := by cases u <;> rfl
  have nod (v : Tail S ⊕ Index n) : (orbit s n e (.inr v)).edgeCount = 1 := by
    cases v <;> apply split_edge
  have mixed (t : Tail S) (j : Index n) : sameSide t ≠ (labelled n e j).expression.stratum := by
    intro h
    have v := (stratum_iff (sameSplit t) (labelled n e j)).mp h (some none)
    rw [canonical_second, opposite_second] at v
    contradiction
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (GiventalDivisorUnit.smoothShape_injective _ h)
  · exact False.elim (Nat.zero_ne_one ((edge a).symm.trans ((congrArg edgeCount h).trans (nod b))))
  · exact False.elim (Nat.zero_ne_one ((edge b).symm.trans ((congrArg edgeCount h.symm).trans
      (nod a))))
  · apply congrArg Sum.inr
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (same_injective h)
    · exact (mixed a b h).elim
    · exact (mixed b a h.symm).elim
    · exact congrArg Sum.inr (stratum_injective n e h)

private theorem orbit_shape (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S) (i : Slot S n) :
    Shape (Marks S) 0 (orbit s n e i) := by
  have bridge (q : Split (Marks S)) : Shape (Marks S) 0 q.expression.stratum :=
    .sep 0 0 q.labels q.hl q.hr
  rcases i with (_ | u) | (t | k)
  · exact .kappa 0 (StableArity.double_option_iff.mpr s)
  · exact .psi 0 (StableArity.double_option_iff.mpr s) u
  · exact bridge (sameSplit t)
  · exact bridge (labelled n e k)

private theorem shape_has_orbit (s : StableArity 1 S) (n : ℕ) (e : Old n ≃ S)
    {g : ℕ} {x : TautologicalStratum g (Marks S)} (hx : Shape (Marks S) g x) (hg : g = 0) :
    ∃ i : Slot S n, orbit s n e i = hg ▸ x := by
  cases hx with
  | kappa g hs =>
    subst g
    exact ⟨.inl none,rfl⟩
  | psi g hs u =>
    subst g
    refine ⟨.inl (some u), ?_⟩
    apply congrArg (oneVertex 0 _ _ 0)
    funext v
    by_cases h : v = u <;> simp only [h, if_true, if_false]
  | irr l hs => omega
  | @sep A B _ _ l r f h k =>
    obtain ⟨rfl,rfl⟩ : l = 0 ∧ r = 0 := by omega
    let q : Split (Marks S) := ⟨A,B,h,k,f⟩
    obtain ⟨t, ht⟩ | ⟨j,hj⟩ := split_cases n e q
    · exact ⟨.inr (.inl t), ht⟩
    · exact ⟨.inr (.inr j), hj⟩

/-- Enumerate the labelled rational normalization through codimension one. Each
smooth decoration and each unordered bridge orbit occurs with coefficient one. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (s : StableArity 1 S)
    (n : ℕ) (e : Old n ≃ S) (f : TautologicalStratum 0 (Option (Option S)) → A) :
    let v := StableArity.double_option_iff.mpr s
    (∑ x ∈ boundedStrata (Option (Option S)) 0 1, f x) =
      f (fundamental 0 _ v) + f (kappaGenerator 0 _ v 1) +
        (∑ i : S, f (oneVertex 0 _ v 0 (Pi.single (some (some i)) 1))) +
        (∑ t : Tail S, f (sameSide t)) +
        (∑ b : Bool, f (oneVertex 0 _ v 0 (Pi.single (if b then none else some none) 1))) +
        ∑ i : Index n, f (labelled n e i).expression.stratum := by
  classical
  let v := StableArity.double_option_iff.mpr s
  let q := fundamental 0 (Marks S) v
  let points := boundedStrata (Marks S) 0 1
  have hq : q ∈ points := (mem_boundedStrata _ _ _ _).mpr ((fundamental_codimension ..).trans_le
    (by decide))
  have full : points.erase q = Finset.univ.map ⟨orbit s n e,orbit_injective s n e⟩ := by
    ext x
    rw [Finset.mem_erase, Finset.mem_map]
    change (x ≠ q ∧ x ∈ boundedStrata _ _ _) ↔ _
    rw [mem_boundedStrata]
    constructor
    · rintro ⟨hne, hd⟩
      have h1 : x.codimension = 1 := Nat.le_antisymm hd (Nat.pos_of_ne_zero fun hz ↦
        hne (GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero v x hz.le))
      obtain ⟨i,hi⟩ := shape_has_orbit s n e (classify v x h1) rfl
      exact ⟨i,Finset.mem_univ _,hi⟩
    · rintro ⟨i,_,rfl⟩
      have hi := (codimension_eq_one_iff v _).mpr (orbit_shape s n e i)
      exact ⟨fun he ↦ Nat.one_ne_zero (hi.symm.trans ((congrArg codimension he).trans
        (fundamental_codimension ..))), hi.le⟩
  have psi (u : Marks S) :
      GiventalDivisorUnit.smoothShape v (some u) = oneVertex 0 _ v 0 (Pi.single u 1) := by
    apply congrArg (oneVertex 0 _ v 0)
    funext w
    by_cases h : w = u
    · subst w; simp only [Pi.single_eq_same, if_true]
    · simp only [if_neg h, Pi.single_eq_of_ne h]
  dsimp only
  change (∑ x ∈ points, f x) = _
  rw [← Finset.add_sum_erase points f hq, full, Finset.sum_map]
  change f q + (∑ i : Slot S n, f (orbit s n e i)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, orbit,
    Sum.elim_inl, Sum.elim_inr, psi, Bool.false_eq_true, ↓reduceIte]
  change f q + (f (kappaGenerator 0 _ v 1) +
    (f (oneVertex 0 _ v 0 (Pi.single none 1)) +
      (f (oneVertex 0 _ v 0 (Pi.single (some none) 1)) + _)) + _) = _
  ac_rfl

end AxiomaticGW.GKM.GiventalHandleRationalDivisors
