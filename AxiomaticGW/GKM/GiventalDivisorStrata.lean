/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization
public import Mathlib.Data.Sym.Sym2

/-! # Labelled strata in codimension one

A divisor is a κ₁ or marked ψ on a corolla, a nonseparating node, or a
separating node. On a separating edge the external marking partition and the
genus on each component are retained.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorStrata
open TautologicalStratum GiventalNodeFactorization
variable {S : Type} [Fintype S]

/-- The four types of genus-indexed divisor representatives, using the graph-action
node constructors and an explicit equivalence back to the original marking labels. -/
inductive Shape (S : Type) [Fintype S] : (g : ℕ) → TautologicalStratum g S → Prop
  | kappa (g : ℕ) (st : StableArity g S) :
    Shape S g (oneVertex g S st (Finsupp.single 1 1) (fun _ ↦ 0))
  | psi [DecidableEq S] (g : ℕ) (st : StableArity g S) (s : S) :
    Shape S g (oneVertex g S st 0 (fun t ↦ if t = s then 1 else 0))
  | irr (l : ℕ) (st : StableArity l (Option (Option S))) :
    Shape S (l+1) (loop st).stratum
  | sep {A B : Type} [Fintype A] [Fintype B] (l r : ℕ) (e : A ⊕ B ≃ S)
      (hl : StableArity l (Option A)) (hr : StableArity r (Option B)) :
    Shape S (l+r) ((bridge hl hr).stratum.relabel e)

private theorem unique_vertex (G : StableGraphCode S) (hv : G.vertexCount = 1)
    (v w : Fin G.vertexCount) : v = w :=
  (finCongr hv).injective (@Subsingleton.elim (Fin 1) _ _ _)

private theorem edgeless_eq_corolla (G : DecoratedStableGraph S) {genus : ℕ}
    (hG : G.graph.totalGenus = genus) (st : StableArity genus S)
    (he : G.graph.edgeCount = 0) (v : Fin G.graph.vertexCount) :
    mk G hG = oneVertex genus S st (G.kappaPower v) G.legPsiPower := by
  have hv : G.graph.vertexCount = 1 := by
    have := G.graph.vertexCount_le_edgeCount_add_one
    have := G.graph.vertexCount_pos
    omega
  have hgen (w : Fin G.graph.vertexCount) : genus = G.graph.genus w := by
    have hs := Finset.sum_eq_single_of_mem (f := G.graph.genus) w (Finset.mem_univ _)
      (fun z _ h ↦ (h (unique_vertex _ hv z w)).elim)
    simpa only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, hs, he, hv,
      Nat.zero_add, Nat.sub_self, Nat.add_zero] using hG.symm
  apply Quotient.sound
  exact ⟨{
    graphIso := {
      vertexEquiv := finCongr hv
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun j _ ↦ Fin.elim0 (finCongr he j)
      genus_comm := hgen }
    kappaPower_comm := fun w k ↦ congrArg (fun z ↦ G.kappaPower z k) (unique_vertex _ hv v w)
    legPsiPower_comm := fun _ ↦ rfl
    halfEdgePsiPower_comm := fun j _ ↦ Fin.elim0 (finCongr he j) }⟩

/-- Every decorated edgeless input is a smooth vertex with its own positive kappa
multi-index and its original labelled cotangent exponents. -/
theorem exists_oneVertex_of_edgeCount_zero {g : ℕ} (s : StableArity g S)
    (x : TautologicalStratum g S) (hx : x.edgeCount = 0) :
    ∃ κ d, x = oneVertex g S s κ d := by
  induction x using Quotient.inductionOn with
  | _ p =>
    let v : Fin p.1.graph.vertexCount := ⟨0, p.1.graph.vertexCount_pos⟩
    exact ⟨p.1.kappaPower v, p.1.legPsiPower, edgeless_eq_corolla p.1 p.2 s hx v⟩

open Classical in
/-- Once the smooth-vertex calculation vanishes for every decoration, a finite
sum depends only on the inputs with at least one internal edge. -/
theorem sum_nodal {g : ℕ} {M : Type*} [AddCommMonoid M] (s : StableArity g S)
    (xs : Finset (TautologicalStratum g S)) (f : TautologicalStratum g S → M)
    (hf : ∀ κ d, f (oneVertex g S s κ d) = 0) :
    ∑ x ∈ xs, f x = ∑ x ∈ xs with 0 < x.edgeCount, f x := by
  classical
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x hx h
  have hz : x.edgeCount = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h (Finset.mem_filter.mpr ⟨hx, hp⟩))
  obtain ⟨κ, d, rfl⟩ := exists_oneVertex_of_edgeCount_zero s x hz
  exact hf κ d

private theorem edgeless_shape (G : DecoratedStableGraph S) {genus : ℕ}
    (hG : G.graph.totalGenus = genus) (st : StableArity genus S)
    (he : G.graph.edgeCount = 0) (hd : G.codimension = 1) : Shape S genus (mk G hG) := by
  classical
  let v := (⟨0, G.graph.vertexCount_pos⟩ : Fin G.graph.vertexCount)
  have hf : G.kappaPower v = Finsupp.single 1 (G.kappaPower v 1) := by
    ext k
    by_cases h : k = 1
    · subst k; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h]
      apply G.kappaPower_eq_zero_of_codimension_lt
      have hk : (k : ℕ) ≠ 1 := fun e ↦ h (Subtype.ext e)
      have := k.pos
      omega
  have hc := edgeless_eq_corolla G hG st he v
  rw [hc, hf]
  have hd' := congrArg TautologicalStratum.codimension hc
  change G.codimension = _ at hd'
  rw [hd, hf, oneVertex_codimension] at hd'
  simp only [Finsupp.sum_single_index, mul_zero, PNat.val_ofNat, one_mul] at hd'
  by_cases hk : G.kappaPower v 1 = 0
  · rw [hk, Finsupp.single_zero]
    have hp : (∑ s, G.legPsiPower s) = 1 := by omega
    obtain ⟨s, hs⟩ : ∃ s, G.legPsiPower s ≠ 0 := by
      by_contra! hn
      simp only [hn, Finset.sum_const_zero] at hp
      omega
    have hu := Finset.sum_le_one_iff.mp hp.le
    have hψ : G.legPsiPower = fun t ↦ if t = s then 1 else 0 := by
      funext t
      by_cases h : t = s
      · subst t
        simpa only [ite_true] using (hu s s (Finset.mem_univ _) (Finset.mem_univ _) hs hs).2
      · rw [if_neg h]
        exact not_ne_iff.mp fun ht ↦ h (hu t s (Finset.mem_univ _) (Finset.mem_univ _) ht hs).1
    rw [hψ]
    exact .psi genus st s
  · have hk' : G.kappaPower v 1 = 1 := by omega
    have hz : (∑ s, G.legPsiPower s) = 0 := by omega
    have hψ : G.legPsiPower = fun _ ↦ 0 :=
      funext fun s ↦ Finset.sum_eq_zero_iff.mp hz s (Finset.mem_univ _)
    rw [hk', hψ]
    exact .kappa genus st

private theorem undecorated (G : DecoratedStableGraph S)
    (he : G.graph.edgeCount = 1) (hd : G.codimension = 1) :
    (∀ v, G.kappaPower v = 0) ∧ (∀ s, G.legPsiPower s = 0) ∧
      ∀ e i, G.halfEdgePsiPower e i = 0 := by
  rw [DecoratedStableGraph.codimension, he] at hd
  have hk : G.kappaCodimension = 0 := by omega
  have hl : G.legPsiCodimension = 0 := by omega
  have hf : G.halfEdgePsiCodimension = 0 := by omega
  refine ⟨fun v ↦ ?_, fun s ↦ Finset.sum_eq_zero_iff.mp hl s (Finset.mem_univ _),
    fun e i ↦ ?_⟩
  · ext k
    have hv := Finset.sum_eq_zero_iff.mp hk v (Finset.mem_univ _)
    have h := Finsupp.single_le_sum (G.kappaPower v) (g := fun j p ↦ (j : ℕ) * p)
      (fun _ _ ↦ Nat.zero_le _) k
    simp only [Finsupp.sum_single_index, Nat.mul_zero, hv, Nat.le_zero] at h
    exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt k.pos)
  · exact Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hf e (Finset.mem_univ _)) i
      (Finset.mem_univ _)

private theorem loop_shape (G : DecoratedStableGraph S) {genus : ℕ}
    (hG : G.graph.totalGenus = genus) (st : StableArity genus S)
    (he : G.graph.edgeCount = 1) (hv : G.graph.vertexCount = 1)
    (hd : G.codimension = 1) : Shape S genus (mk G hG) := by
  let v := (⟨0, G.graph.vertexCount_pos⟩ : Fin G.graph.vertexCount)
  have hs := Finset.sum_eq_single_of_mem (f := G.graph.genus) v (Finset.mem_univ _)
    (fun w _ h ↦ (h (unique_vertex _ hv w v)).elim)
  have hg : G.graph.genus v + 1 = genus := by
    simpa only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, hs, hv, he] using hG
  cases hg
  have ht : StableArity (G.graph.genus v) (Option (Option S)) := by
    simp only [StableArity, Fintype.card_option] at st ⊢
    omega
  suffices eq : mk G hG = (loop ht).stratum from eq.symm ▸ Shape.irr _ ht
  apply Quotient.sound
  have ⟨hk, hl, hf⟩ := undecorated G he hd
  change Nonempty (G.Iso (loop ht).graph)
  exact ⟨{
    graphIso := {
      vertexEquiv := finCongr hv
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun _ _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      genus_comm := fun w ↦ congrArg G.graph.genus (unique_vertex _ hv v w) }
    kappaPower_comm := fun w k ↦ by change 0 = G.kappaPower w k; rw [hk w]; rfl
    legPsiPower_comm := fun s ↦ (hl s).symm
    halfEdgePsiPower_comm := fun e i ↦ by
      have z (e' : Fin 1) (u : Fin 2) : (loop ht).graph.halfEdgePsiPower e' u = 0 := by
        fin_cases e'; fin_cases u <;> rfl
      exact (z _ _).trans (hf e i).symm }⟩

private theorem endpoints_ne (G : StableGraphCode S) (he : G.edgeCount = 1)
    (hv : G.vertexCount = 2) (e : Fin G.edgeCount) : G.endpoint e 0 ≠ G.endpoint e 1 := by
  intro hh
  have hall (j : Fin G.edgeCount) : j = e :=
    (finCongr he).injective (@Subsingleton.elim (Fin 1) _ _ _)
  have triv (v w : Fin G.vertexCount) : v = w := by
    induction G.connected v w with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨j, hj⟩ := step
      rw [hall j, hh] at hj
      rcases hj with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> exact ih.trans (hx.symm.trans hy)
  let eV := finCongr hv
  have bad : (0 : Fin 2) = 1 :=
    eV.symm.injective (triv (eV.symm 0) (eV.symm 1))
  exact (by decide : (0 : Fin 2) ≠ 1) bad

private theorem bridge_flags {A B : Type} [Fintype A] [Fintype B] {l r : ℕ}
    (a : StableArity l (Option A)) (b : StableArity r (Option B)) (e : A ⊕ B ≃ S)
    (j : Fin 1) (i : Fin 2) : ((bridge a b).graph.relabel e).graph.endpoint j i = i := by
  fin_cases j; fin_cases i <;> rfl

private theorem bridge_bare {A B : Type} [Fintype A] [Fintype B] {l r : ℕ}
    (a : StableArity l (Option A)) (b : StableArity r (Option B)) (e : A ⊕ B ≃ S) :
    let G := (bridge a b).graph.relabel e
    (∀ v, G.kappaPower v = 0) ∧ (∀ s, G.legPsiPower s = 0) ∧
      ∀ j i, G.halfEdgePsiPower j i = 0 := by
  apply undecorated _ rfl
  change ((bridge a b).stratum.relabel e).codimension = 1
  rw [relabel_codimension]
  change ((fundamental l _ a).separating (fundamental r _ b)).codimension = 1
  simp only [separating_codimension, fundamental_codimension, Nat.zero_add]

private theorem separating_shape (G : DecoratedStableGraph S) {genus : ℕ}
    (hG : G.graph.totalGenus = genus) (he : G.graph.edgeCount = 1)
    (hv : G.graph.vertexCount = 2) (hd : G.codimension = 1) : Shape S genus (mk G hG) := by
  classical
  let e₀ := (finCongr he).symm 0
  have single (e : Fin G.graph.edgeCount) : e = e₀ :=
    (finCongr he).injective (@Subsingleton.elim (Fin 1) _ _ _)
  have hn := endpoints_ne G.graph he hv e₀
  let V : Fin 2 ≃ Fin G.graph.vertexCount := Equiv.ofBijective (G.graph.endpoint e₀)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact (hn hab).elim | exact (hn hab.symm).elim,
      by simp only [Fintype.card_fin, hv]⟩)
  let L (b : Fin 2) := {s : S // G.graph.legVertex s = V b}
  let genusAt (b : Fin 2) := G.graph.genus (V b)
  have st (b : Fin 2) : StableArity (genusAt b) (Option (L b)) := by
    letI : Unique {p : Fin G.graph.edgeCount × Fin 2 // G.graph.endpoint p.1 p.2 = V b} := {
      default := ⟨(e₀,b), rfl⟩
      uniq := fun ⟨⟨e,t⟩,ht⟩ ↦ by
        apply Subtype.ext
        apply Prod.ext (single e)
        apply V.injective
        change G.graph.endpoint e₀ t = V b
        simpa only [single e] using ht }
    simpa only [StableArity, Fintype.card_option, Nat.add_assoc, Fintype.card_unique, genusAt, L]
      using G.graph.stable (V b)
  let labels : L 0 ⊕ L 1 ≃ S := Equiv.ofBijective (Sum.elim Subtype.val Subtype.val) ⟨by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subtype.ext hab)
    · exact (hn (a.property.symm.trans ((congrArg G.graph.legVertex hab).trans b.property))).elim
    · exact (hn (b.property.symm.trans
        ((congrArg G.graph.legVertex hab.symm).trans a.property))).elim
    · exact congrArg Sum.inr (Subtype.ext hab),
    fun s ↦ by
      obtain ⟨b,hb⟩ := V.surjective (G.graph.legVertex s)
      fin_cases b
      · exact ⟨.inl ⟨s,hb.symm⟩,rfl⟩
      · exact ⟨.inr ⟨s,hb.symm⟩,rfl⟩⟩
  have hsum : (∑ v, G.graph.genus v) = genusAt 0 + genusAt 1 := by
    rw [← Fin.sum_univ_two genusAt]
    exact Fintype.sum_equiv V.symm _ _
      (fun v ↦ congrArg G.graph.genus (V.apply_symm_apply v).symm)
  have hg : genusAt 0 + genusAt 1 = genus := by
    simpa only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, he, hv, hsum,
      Nat.reduceAdd, Nat.sub_self, Nat.add_zero] using hG
  cases hg
  let H := (bridge (st 0) (st 1)).graph.relabel labels
  have eq : mk G hG = (bridge (st 0) (st 1)).stratum.relabel labels := by
    apply Quotient.sound
    change Nonempty (G.Iso H)
    have ⟨hk, hl, hf⟩ := undecorated G he hd
    have hgen (b : Fin 2) : H.graph.genus b = genusAt b := by fin_cases b <;> rfl
    have ⟨hkap, hleg, hhalf⟩ := bridge_bare (st 0) (st 1) labels
    exact ⟨{
      graphIso := {
        vertexEquiv := V.symm
        edgeEquiv := finCongr he
        branchEquiv := fun _ ↦ Equiv.refl _
        legVertex_comm := fun s ↦ by
          obtain ⟨a,rfl⟩ := labels.surjective s
          change V.symm (G.graph.legVertex (labels a)) =
            (bridge (st 0) (st 1)).graph.graph.legVertex (labels.symm (labels a))
          rw [labels.symm_apply_apply]
          cases a with
          | inl a => exact V.symm_apply_eq.mpr a.property
          | inr a => exact V.symm_apply_eq.mpr a.property
        endpoint_comm := fun e b ↦ by
          change V.symm (G.graph.endpoint e b) =
            ((bridge (st 0) (st 1)).graph.relabel labels).graph.endpoint _ b
          rw [bridge_flags, single e]
          exact V.symm_apply_apply b
        genus_comm := fun v ↦ (hgen _).trans (congrArg G.graph.genus (V.apply_symm_apply v)) }
      kappaPower_comm := fun v k ↦ by rw [hkap, hk v]
      legPsiPower_comm := fun s ↦ (hleg s).trans (hl s).symm
      halfEdgePsiPower_comm := fun e b ↦ (hhalf _ _).trans (hf e b).symm }⟩
  exact eq.symm ▸ Shape.sep _ _ labels (st 0) (st 1)

/-- Eliminate a codimension-one orbit into its actual corolla or one-node gluing
representative. Each component of a separating representative carries its
actual marking labels and satisfies pointed stability. -/
theorem classify {genus : ℕ} (st : StableArity genus S) (x : TautologicalStratum genus S)
    (hd : x.codimension = 1) : Shape S genus x := by
  induction x using Quotient.inductionOn with
  | h P =>
    obtain ⟨G,hG⟩ := P
    change Shape S genus (mk G hG)
    change G.codimension = 1 at hd
    have he := G.edgeCount_le_codimension
    by_cases h₀ : G.graph.edgeCount = 0
    · exact edgeless_shape G hG st h₀ hd
    · have h₁ : G.graph.edgeCount = 1 := by omega
      have hv := G.graph.vertexCount_le_edgeCount_add_one
      have hp := G.graph.vertexCount_pos
      by_cases hv₁ : G.graph.vertexCount = 1
      · exact loop_shape G hG st h₁ hv₁ hd
      · exact separating_shape G hG h₁ (by omega) hd

/-- The four constructors describe precisely the codimension-one stratum orbits. -/
theorem codimension_eq_one_iff {genus : ℕ} (st : StableArity genus S)
    (x : TautologicalStratum genus S) : x.codimension = 1 ↔ Shape S genus x := by
  refine ⟨classify st x, ?_⟩
  intro h
  cases h with
  | kappa => simp [oneVertex_codimension]
  | psi => simp [oneVertex_codimension]
  | irr l a =>
    change (fundamental l _ a).nonseparating.codimension = 1
    simp only [nonseparating_codimension, fundamental_codimension, Nat.zero_add]
  | sep l r e a b =>
    rw [relabel_codimension]
    change ((fundamental l _ a).separating (fundamental r _ b)).codimension = 1
    simp only [separating_codimension, fundamental_codimension, Nat.zero_add]

section Partition
open scoped Sym2

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {l r l' r' : ℕ}

/-- The endpoint of a labelled marking in an oriented presentation of a bridge. -/
def side (e : A ⊕ B ≃ S) (s : S) : Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (e.symm s)

/-- The genus and finite set of original marking labels at one endpoint. -/
def part (l r : ℕ) (e : A ⊕ B ≃ S) (i : Fin 2) : ℕ × Finset S :=
  ((![l,r] : Fin 2 → ℕ) i, Finset.univ.filter (fun s ↦ side e s = i))

/-- The unordered genus-labelled partition includes empty sides and remembers
which genus belongs with each subset. -/
def partition (l r : ℕ) (e : A ⊕ B ≃ S) : Sym2 (ℕ × Finset S) :=
  s(part l r e 0, part l r e 1)

private theorem perm_cases (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by revert σ; decide

private theorem unordered_pairs_iff {V : Type*} (a b : Fin 2 → V) :
    s(a 0,a 1) = s(b 0,b 1) ↔ ∃ σ : Equiv.Perm (Fin 2), ∀ i, a i = b (σ i) := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩)
    · exact ⟨Equiv.refl _, fun i ↦ by fin_cases i <;> assumption⟩
    · refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
      fin_cases i
      · change a 0 = b ((Equiv.swap (0 : Fin 2) 1) 0)
        rw [Equiv.swap_apply_left]; exact h₀
      · change a 1 = b ((Equiv.swap (0 : Fin 2) 1) 1)
        rw [Equiv.swap_apply_right]; exact h₁
  · rintro ⟨σ,h⟩
    rcases perm_cases σ with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact Or.inl ⟨(h 0).trans (congrArg b h₀), (h 1).trans (congrArg b h₁)⟩
    · exact Or.inr ⟨(h 0).trans (congrArg b h₀), (h 1).trans (congrArg b h₁)⟩

private theorem node_legs (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (e : A ⊕ B ≃ S) (s : S) : ((bridge a b).graph.relabel e).graph.legVertex s = side e s := by
  change (bridge a b).graph.graph.legVertex (e.symm s) = Sum.elim _ _ (e.symm s)
  cases e.symm s <;> rfl

private theorem node_genus (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (e : A ⊕ B ≃ S) (i : Fin 2) :
    ((bridge a b).graph.relabel e).graph.genus i = (part l r e i).1 :=
  by fin_cases i <;> rfl

/-- Two oriented presentations represent the same labelled bridge orbit exactly
when their unordered pairs of genera and original marking sets coincide. -/
theorem bridge_orbit_iff (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (a' : StableArity l' (Option A')) (b' : StableArity r' (Option B'))
    (e : A ⊕ B ≃ S) (f : A' ⊕ B' ≃ S) :
    ((bridge a b).graph.relabel e).Isomorphic ((bridge a' b').graph.relabel f) ↔
      partition l r e = partition l' r' f := by
  classical
  change _ ↔ s(part l r e 0, part l r e 1) = s(part l' r' f 0, part l' r' f 1)
  rw [unordered_pairs_iff]
  constructor
  · rintro ⟨φ⟩
    let σ : Equiv.Perm (Fin 2) := φ.graphIso.vertexEquiv
    have hl (s : S) : σ (side e s) = side f s := by
      rw [← node_legs a b, ← node_legs a' b']; exact φ.graphIso.legVertex_comm s
    refine ⟨σ, fun i ↦ Prod.ext ?_ ?_⟩
    · rw [← node_genus a b, ← node_genus a' b']
      exact (φ.graphIso.genus_comm i).symm
    · ext s
      change s ∈ Finset.univ.filter _ ↔ s ∈ Finset.univ.filter _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hl, σ.injective.eq_iff]
  · rintro ⟨σ,hσ⟩
    have hl (s : S) : side f s = σ (side e s) := by
      have hm : s ∈ (part l r e (side e s)).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      rw [hσ] at hm
      exact (Finset.mem_filter.mp hm).2
    let G := (bridge a b).graph.relabel e
    let H := (bridge a' b').graph.relabel f
    change Nonempty (G.Iso H)
    have ⟨hκ,hψ,hf⟩ := bridge_bare a b e
    have ⟨hκ',hψ',hf'⟩ := bridge_bare a' b' f
    exact ⟨{
      graphIso := {
        vertexEquiv := σ
        edgeEquiv := Equiv.refl _
        branchEquiv := fun _ ↦ σ
        legVertex_comm := fun s ↦ (congrArg σ (node_legs a b e s)).trans
          ((hl s).symm.trans (node_legs a' b' f s).symm)
        endpoint_comm := fun j i ↦ (congrArg σ (bridge_flags a b e j i)).trans
          (bridge_flags a' b' f j (σ i)).symm
        genus_comm := fun i ↦ (node_genus a' b' f (σ i)).trans
          ((congrArg Prod.fst (hσ i)).symm.trans (node_genus a b e i).symm) }
      kappaPower_comm := fun i k ↦ by rw [hκ', hκ]
      legPsiPower_comm := fun s ↦ (hψ' s).trans (hψ s).symm
      halfEdgePsiPower_comm := fun j i ↦ (hf' j (σ i)).trans (hf j i).symm }⟩

/-- The unordered partition criterion descends to equality in any common arithmetic
genus. Each side of the equality is the actual relabelled gluing graph. -/
theorem bridge_stratum_eq_iff {genus : ℕ}
    (a : StableArity l (Option A)) (b : StableArity r (Option B))
    (a' : StableArity l' (Option A')) (b' : StableArity r' (Option B'))
    (e : A ⊕ B ≃ S) (f : A' ⊕ B' ≃ S)
    (hg : l + r = genus) (hg' : l' + r' = genus) :
    mk ((bridge a b).graph.relabel e) ((bridge a b).graph_totalGenus.trans hg) =
      mk ((bridge a' b').graph.relabel f) ((bridge a' b').graph_totalGenus.trans hg') ↔
      partition l r e = partition l' r' f := by
  exact Quotient.eq.trans (bridge_orbit_iff a b a' b' e f)

end Partition

/-- The finite set of degree-one orbits in the repository's graph enumerator.
Filtering after quotienting counts each labelled bridge partition only once. -/
def divisors (S : Type) [Fintype S] (genus : ℕ) : Finset (TautologicalStratum genus S) := by
  classical
  exact (boundedStrata S genus 1).filter (fun x ↦ x.codimension = 1)

/-- Membership of the enumerated divisor sector is exactly the four-case
classification, at every stable arity. -/
theorem mem_divisors {genus : ℕ} (st : StableArity genus S) (x : TautologicalStratum genus S) :
    x ∈ divisors S genus ↔ Shape S genus x := by
  classical
  rw [divisors, Finset.mem_filter, mem_boundedStrata, ← codimension_eq_one_iff st x]
  exact ⟨And.right, fun h ↦ ⟨h.le,h⟩⟩

/-- The complete first-order graph class is the fundamental term plus a finite
sum over these divisor orbits. All original automorphism factors remain in
the stratum coefficients. The identity holds at every stable arity, including
when its dimension exceeds one. -/
theorem graphClass_one {A I W L : Type*} [CommRing A] [Algebra ℚ A] [Fintype I]
    [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
    (J : GiventalGraphAction.Factors 1 A I W) (out : A → L) (genus : ℕ)
    (st : StableArity genus S) (Z : StrataRealization C genus S) (a : S → W) :
    J.graphClass out genus Z a =
      out (J.stratumCoefficient (fundamental genus S st) a) •
        Z.map (StrataModule.basis (fundamental genus S st)) +
      ∑ x ∈ divisors S genus,
        out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x) := by
  classical
  let t := fundamental genus S st
  have ht : t ∈ boundedStrata S genus 1 :=
    (mem_boundedStrata S genus 1 t).mpr ((fundamental_codimension ..).trans_le (by decide))
  have he : (boundedStrata S genus 1).erase t = divisors S genus := by
    ext x
    rw [Finset.mem_erase, mem_boundedStrata, mem_divisors st, ← codimension_eq_one_iff st]
    constructor
    · rintro ⟨hne,hd⟩
      exact Nat.le_antisymm hd (Nat.pos_of_ne_zero fun hz ↦ hne
        (GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero st x hz.le))
    · intro hd
      refine ⟨fun hx ↦ ?_, hd.le⟩
      rw [hx, fundamental_codimension] at hd
      contradiction
  unfold GiventalGraphAction.Factors.graphClass
  rw [← Finset.add_sum_erase (boundedStrata S genus 1) _ ht, he]

end AxiomaticGW.GKM.GiventalDivisorStrata
