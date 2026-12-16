/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels

/-! # A bound on the number of top graph orbits at five rational markings

In genus zero every connected graph with at most two edges is a path.
Choose an orientation before decorating it. For a single edge the first
vertex has three labels. For a two-edge path the first leaf contains
the smallest label away from the centre. Counting the possible leg maps
and decorations separately avoids comparing all numbered graph presentations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopFrame

open TautologicalStratum StableGraphCode DecoratedStableGraph

private def path (e : ℕ) (j : Fin e) (i : Fin 2) : Fin (e + 1) :=
  if i = 0 then j.castSucc else j.succ

private abbrev Legs (e : ℕ) := Fin 5 → Fin (e + 1)

private def canonical (e : ℕ) (a : Legs e) : Prop :=
  if e = 1 then (Finset.univ.filter (fun x ↦ a x = 0)).card = 3 else
  if e = 2 then (a 0 = 0 ∨ a 0 = 1 ∧ a 1 = 0) else True

private instance (e : ℕ) (a : Legs e) : Decidable (canonical e a) := by
  unfold canonical
  infer_instance

private def choices (e : ℕ) : Finset (Legs e) :=
  Finset.univ.filter fun a ↦ (Candidate.mk a (path e) 0).Valid 0 ∧ canonical e a

private def powers (e : ℕ) :=
  (decorations (Fin 5) (e + 1) e 2 (2 - e)).filter fun d ↦ e + decorationDegree d = 2

-- Only the leg assignments and weighted exponent tuples are enumerated here.
set_option maxRecDepth 10000 in
private theorem choice_counts :
    (choices 0).card = 1 ∧ (choices 1).card = 10 ∧ (choices 2).card = 15 := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem power_counts :
    (powers 0).card = 22 ∧ (powers 1).card = 9 ∧ (powers 2).card = 1 := by
  simp only [powers, decorations_eq_standard]
  decide +kernel

private theorem path_exists {e v : ℕ} (he : e ≤ 2) (hv : v = e + 1)
    (q : Fin e → Fin 2 → Fin v) (h : (incidenceGraph q).Connected) :
    ∃ (V : Fin v ≃ Fin (e + 1)) (J : Equiv.Perm (Fin e)) (H : Fin e → Equiv.Perm (Fin 2)),
      ∀ j i, V (q j i) = path e (J j) (H j i) := by
  subst v
  revert q
  interval_cases e <;> decide +kernel

private theorem align {e : ℕ} (he : e ≤ 2) (a : Legs e)
    (h : (Candidate.mk a (path e) 0).Stable) :
    ∃ (V : Equiv.Perm (Fin (e + 1))) (J : Equiv.Perm (Fin e)) (H : Fin e → Equiv.Perm (Fin 2)),
      (∀ j i, V (path e j i) = path e (J j) (H j i)) ∧ V ∘ a ∈ choices e := by
  revert a
  interval_cases e <;> decide +kernel

private def shape {e : ℕ} (a : ↥(choices e)) : StableGraphCode (Fin 5) :=
  (Candidate.mk a.val (path e) 0).toGraph (Finset.mem_filter.mp a.property).2.1

private theorem shape_iso (G : StableGraphCode (Fin 5)) (hg : G.totalGenus = 0)
    (he : G.edgeCount ≤ 2) :
    ∃ a : ↥(choices G.edgeCount), Nonempty (G.Iso (shape a)) := by
  obtain ⟨hs, hβ⟩ := Nat.add_eq_zero_iff.mp hg
  have gen (v) : G.genus v = 0 := Finset.sum_eq_zero_iff.mp hs v (Finset.mem_univ _)
  have hv := Nat.le_antisymm G.vertexCount_le_edgeCount_add_one (Nat.sub_eq_zero_iff_le.mp hβ)
  obtain ⟨V, J, H, step⟩ := path_exists he hv G.endpoint G.incidenceGraph_connected
  let a := V ∘ G.legVertex
  have stablePath : (Candidate.mk a (path G.edgeCount) 0).Stable := by
    intro w
    obtain ⟨v, rfl⟩ := V.surjective w
    have legs : Fintype.card {s // G.legVertex s = v} = Fintype.card {s // a s = V v} :=
      Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ V.injective.eq_iff.symm)
    have flags : Fintype.card {p : Fin G.edgeCount × Fin 2 // G.endpoint p.1 p.2 = v} =
        Fintype.card {p : Fin G.edgeCount × Fin 2 // path G.edgeCount p.1 p.2 = V v} := by
      apply Fintype.card_congr
      refine Equiv.subtypeEquiv (J.prodShear H) ?_
      intro p
      change G.endpoint p.1 p.2 = v ↔ path _ (J p.1) (H p.1 p.2) = V v
      rw [← step, V.injective.eq_iff]
    have st := G.stable v
    rw [gen, legs, flags] at st
    exact st
  obtain ⟨v, j, b, flip, ha⟩ := align he a stablePath
  exact ⟨⟨v ∘ a, ha⟩, ⟨{
    vertexEquiv := V.trans v
    edgeEquiv := J.trans j
    branchEquiv := fun t ↦ (H t).trans (b (J t))
    legVertex_comm := fun _ ↦ rfl
    endpoint_comm := fun t i ↦ (congrArg v (step t i)).trans (flip (J t) (H t i))
    genus_comm := fun x ↦ (gen x).symm }⟩⟩

private theorem shape_genus {e : ℕ} (a : ↥(choices e)) : (shape a).totalGenus = 0 :=
  Candidate.toGraph_totalGenus _ _

private def transport (G : DecoratedStableGraph (Fin 5)) {H : StableGraphCode (Fin 5)}
    (φ : G.graph.Iso H) : DecoratedStableGraph (Fin 5) where
  graph := H
  kappaPower v := G.kappaPower (φ.vertexEquiv.symm v)
  legPsiPower := G.legPsiPower
  halfEdgePsiPower j i := G.halfEdgePsiPower (φ.edgeEquiv.symm j)
    ((φ.branchEquiv (φ.edgeEquiv.symm j)).symm i)

private def transportIso (G : DecoratedStableGraph (Fin 5)) {H : StableGraphCode (Fin 5)}
    (φ : G.graph.Iso H) : G.Iso (transport G φ) where
  graphIso := φ
  kappaPower_comm := fun v i ↦
    congrArg (fun w ↦ G.kappaPower w i) (φ.vertexEquiv.symm_apply_apply v)
  legPsiPower_comm := fun _ ↦ rfl
  halfEdgePsiPower_comm := by
    intro j i
    change G.halfEdgePsiPower (φ.edgeEquiv.symm (φ.edgeEquiv j))
      ((φ.branchEquiv (φ.edgeEquiv.symm (φ.edgeEquiv j))).symm (φ.branchEquiv j i)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private def encode {e : ℕ} (a : ↥(choices e)) (d : DecorationIndex (Fin 5) (e + 1) e 2 → ℕ) :
    TautologicalStratum 0 (Fin 5) :=
  let c := Candidate.ofGraph (shape a)
  let h := Candidate.ofGraph_valid (shape a) (shape_genus a)
  TautologicalStratum.mk (toDecoration c h d) (toDecoration_totalGenus c h d)

private def sector (e : ℕ) : Finset (TautologicalStratum 0 (Fin 5)) :=
  ((choices e).attach.product (powers e)).image (Function.uncurry encode)

private theorem sector_bound (e : ℕ) : (sector e).card ≤ (choices e).card * (powers e).card := by
  refine Finset.card_image_le.trans ?_
  change ((choices e).attach ×ˢ powers e).card ≤ _
  rw [Finset.card_product, Finset.card_attach]

private theorem sector_mem (G : DecoratedStableGraph (Fin 5)) (hg : G.graph.totalGenus = 0)
    (hd : G.codimension = 2) :
    TautologicalStratum.mk G hg ∈ sector G.graph.edgeCount := by
  obtain ⟨a, ⟨φ⟩⟩ := shape_iso G.graph hg (G.edgeCount_le_codimension.trans_eq hd)
  let H := transport G φ
  have hi : G.Iso H := transportIso G φ
  have hgen : H.graph.totalGenus = 0 := shape_genus a
  have hdeg : H.codimension = 2 := hi.codimension_eq.symm.trans hd
  have decode := toDecoration_decorationVector H hgen hdeg.le
  have grade : G.graph.edgeCount + decorationDegree (decorationVector H 2) = 2 := by
    have h := toDecoration_codimension (Candidate.ofGraph H.graph)
      (Candidate.ofGraph_valid H.graph hgen) (decorationVector H 2)
    rw [decode, hdeg] at h
    exact h.symm
  have hp : decorationVector H 2 ∈ powers G.graph.edgeCount := by
    apply Finset.mem_filter.mpr
    have budget : decorationDegree (decorationVector H 2) ≤ 2 - G.graph.edgeCount :=
      Nat.le_sub_of_add_le ((Nat.add_comm _ _).trans grade).le
    exact ⟨(mem_decorations ..).mpr budget, grade⟩
  refine Finset.mem_image.mpr ⟨(a, decorationVector H 2),
    Finset.mem_product.mpr ⟨Finset.mem_attach _ _, hp⟩, ?_⟩
  apply Quotient.sound
  change Nonempty ((toDecoration (Candidate.ofGraph H.graph)
    (Candidate.ofGraph_valid H.graph hgen) (decorationVector H 2)).Iso G)
  rw [decode]
  exact ⟨hi.symm⟩

private theorem count_three_sectors {X : Type} (F : ℕ → Finset X)
    (s : Finset X) (h : ∀ x ∈ s, ∃ e ≤ 2, x ∈ F e)
    (b₀ : (F 0).card ≤ 22) (b₁ : (F 1).card ≤ 90) (b₂ : (F 2).card ≤ 15) :
    s.card ≤ 127 := by
  classical
  have sub : s ⊆ F 0 ∪ F 1 ∪ F 2 := by
    intro x hx
    obtain ⟨e, he, hx⟩ := h x hx
    rw [Finset.mem_union, Finset.mem_union]
    interval_cases e
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have b₀₁ : (F 0 ∪ F 1).card ≤ 112 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add b₀ b₁)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add b₀₁ b₂))

private theorem cover (x : TautologicalStratum 0 (Fin 5)) (hd : x.codimension = 2) :
    ∃ e ≤ 2, x ∈ sector e := by
  induction x using Quotient.inductionOn with
  | h p =>
    obtain ⟨G, hg⟩ := p
    change G.codimension = 2 at hd
    exact ⟨G.graph.edgeCount, G.edgeCount_le_codimension.trans_eq hd, sector_mem G hg hd⟩

/-- Every formal top stratum is represented by a smooth decorated vertex,
a decorated bridge or a two-node tree. The three sectors contribute at most
22, 90 and 15 columns, respectively. -/
theorem count_le :
    ((boundedStrata (Fin 5) 0 2).filter (fun x ↦ x.codimension = 2)).card ≤ 127 := by
  refine count_three_sectors sector _ (fun x hx ↦ cover x (Finset.mem_filter.mp hx).2) ?_ ?_ ?_
  · simpa only [choice_counts.1, power_counts.1, one_mul] using sector_bound 0
  · simpa only [choice_counts.2.1, power_counts.2.1] using sector_bound 1
  · simpa only [choice_counts.2.2, power_counts.2.2, mul_one] using sector_bound 2

end AxiomaticGW.GKM.GiventalFivePointTopFrame
