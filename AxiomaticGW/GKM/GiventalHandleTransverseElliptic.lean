/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseExpansion

/-! # Identification of each elliptic transverse cut with its labelled divisor

Both sides are compared in the stable-graph quotient, with the old markings and
the two ordered gluing markings fixed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleTransverse
open GiventalBoundaryContraction GiventalBoundaryLifts GiventalNodeOrbits
open GiventalRefinementHandleRealization GiventalRefinementTerms GiventalRefinementOrbits
open GiventalEllipticSelfPullback
variable {S : Type} [Fintype S]

private theorem leg (q : Split (Option (Option S))) (u : Option (Option S)) :
    q.expression.graph.graph.legVertex u = (if q.side u then 1 else 0 : Fin 2) := by
  change (GiventalNodeFactorization.bridge q.hl q.hr).graph.graph.legVertex (q.labels.symm u) =
    (if (q.labels.symm u).isRight then 1 else 0 : Fin 2)
  cases q.labels.symm u <;> rfl

private theorem bridge_endpoint (q : Split (Option (Option S))) (e : Fin 1) (b : Fin 2) :
    q.expression.graph.graph.endpoint e b = b := by fin_cases e; fin_cases b <;> rfl

private theorem cut_partition (Γ : StableGraphCode S) (t : Flag (bare Γ))
    (hc : Γ.ConnectedAway t.1) (sh : Shape Γ) (hg : Γ.totalGenus = 1)
    (n : ℕ) (e : Old n ≃ S) (i : Index n)
    (side : ∀ s, ((labelled n e i).side (some (some s)) == (labelled n e i).side none) =
      firstSide t (Γ.legVertex s)) :
    cutStratum 0 (term (bare Γ) t 0) = some (labelled n e i).expression.stratum := by
  classical
  let D := decorate (bare Γ) 0
  let C := orderedCut (G := D) t hc
  let q := labelled n e i
  obtain ⟨par,zero,_⟩ := elliptic (G := D) sh hg
  obtain ⟨edges,ends,opposite⟩ := cut_parallel (G := D) t hc sh.1 par
  have Cfirst := (cut_markings (G := D) t hc).1
  have Cold := (cut_markings (G := D) t hc).2.2
  let a := Equiv.ofBijective (Γ.endpoint t.1) (par t.1)
  let v : Fin C.graph.vertexCount ≃ Fin 2 :=
    a.symm.trans (Equiv.swap t.2 (q.expression.graph.graph.legVertex none))
  have first : v (C.graph.legVertex none) = q.expression.graph.graph.legVertex none := by
    change Equiv.swap t.2 _ (a.symm ((orderedCut (G := D) t hc).graph.legVertex none)) = _
    rw [Cfirst]
    change Equiv.swap _ _ (a.symm (a t.2)) = _
    rw [a.symm_apply_apply, Equiv.swap_apply_left]
  have legs (u : Option (Option S)) : v (C.graph.legVertex u) =
      q.expression.graph.graph.legVertex u := by
    apply (show ∀ a b c : Fin 2, ((a = c) ↔ (b = c)) → a = b by decide +kernel)
      _ _ (q.expression.graph.graph.legVertex none)
    rw [← first, v.injective.eq_iff, first]
    rcases u with _ | (_ | s)
    · exact iff_of_true rfl rfl
    · have diff := labelled_branches n e i
      rw [leg, leg]
      have neq (b c : Bool) (h : b ≠ c) :
          (if c then 1 else 0 : Fin 2) ≠ (if b then 1 else 0) := by
        revert b c; decide +kernel
      exact iff_of_false opposite.symm (neq _ _ diff)
    · change (orderedCut (G := D) t hc).graph.legVertex (some (some s)) = _ ↔ _
      rw [Cold, Cfirst, leg, leg]
      have bit (b c : Bool) : ((if b then 1 else 0 : Fin 2) = (if c then 1 else 0)) ↔
          (b == c) = true := by revert b c; decide
      rw [bit]
      change Γ.legVertex s = atFlag (bare Γ) t ↔
        ((labelled n e i).side (some (some s)) == (labelled n e i).side none) = true
      rw [side s]
      exact decide_eq_true_iff.symm
  rw [term, cutStratum_mk 0 D t hg hc]
  apply congrArg some
  apply TautologicalStratum.mk_eq_mk
  let b (j : Fin C.graph.edgeCount) := (Equiv.ofBijective (C.graph.endpoint j) (ends j)).trans v
  refine ⟨{
    graphIso := {
      vertexEquiv := v
      edgeEquiv := finCongr edges
      branchEquiv := b
      legVertex_comm := legs
      endpoint_comm := fun j z ↦ (bridge_endpoint q (finCongr edges j) (b j z)).symm
      genus_comm := ?_ }
    legPsiPower_comm := ?_
    halfEdgePsiPower_comm := ?_
    kappaPower_comm := ?_ }⟩
  · intro x
    have z (w : Fin 2) : q.expression.graph.graph.genus w = 0 := by fin_cases w <;> rfl
    exact (z (v x)).trans (zero x).symm
  · intro x j
    have k (w : Fin 2) : q.expression.graph.kappaPower w j = 0 := by fin_cases w <;> rfl
    exact k (v x)
  · intro u
    rw [orderedCut_legPsi]
    have hz : q.expression.graph.legPsiPower u = 0 := by
      change (GiventalNodeFactorization.bridge q.hl q.hr).graph.legPsiPower (q.labels.symm u) = 0
      cases q.labels.symm u <;> rfl
    change q.expression.graph.legPsiPower u = _
    rw [hz]
    rcases u with _ | (_ | s) <;> rfl
  · intro j z
    have half (k : Fin 1) (c : Fin 2) : q.expression.graph.halfEdgePsiPower k c = 0 := by
      fin_cases k; fin_cases c <;> rfl
    exact half (finCongr edges j) (b j z)

/-- Equality of actual stable strata, including ordered normalized markings and all
decorations, identifies the index of each elliptic transverse term uniquely. -/
theorem cut_elliptic_unique (Γ : StableGraphCode S) (t : Flag (bare Γ))
    (hc : Γ.ConnectedAway t.1) (sh : Shape Γ) (hg : Γ.totalGenus = 1)
    (n : ℕ) (e : Old n ≃ S) :
    ∃! i : Index n, cutStratum 0 (term (bare Γ) t 0) =
      some (labelled n e i).expression.stratum := by
  obtain ⟨i,hi,_⟩ := elliptic_partition (G := bare Γ) t sh hg n e
  have cut := cut_partition Γ t hc sh hg n e i hi
  exact ⟨i,cut,fun j hj ↦ stratum_injective n e (Option.some.inj (hj.symm.trans cut))⟩

/-- The canonical ordered handle flag of the graph obtained by regluing a labelled
rational divisor. Its first branch is the first new marking of the normalization. -/
def gluedFlag (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    Flag (bare (labelled n e i).expression.nonseparating.graph.graph) :=
  (Fin.last _, 0)

/-- Every geometric index is attained by the canonical ordered cut of its own
reglued parallel incidence. -/
theorem cut_elliptic_labelled (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    cutStratum 0 (term (bare (labelled n e i).expression.nonseparating.graph.graph)
      (gluedFlag n e i) 0) = some (labelled n e i).expression.stratum := by
  let q := labelled n e i
  let Γ := q.expression.nonseparating.graph.graph
  exact cut_partition Γ (gluedFlag n e i)
    (StableGraphCode.connectedAway_glued q.expression.graph.graph) (labelled_shape n e i)
    q.expression.nonseparating.graph_totalGenus n e i (fun s ↦ by
      change (q.side (some (some s)) == q.side none) = decide
        (q.expression.graph.graph.legVertex (some (some s)) =
          q.expression.graph.graph.nonseparating.endpoint (Fin.last _) 0)
      rw [StableGraphCode.nonseparating_endpoint_last_zero, leg, leg]
      exact (show ∀ a b : Bool, (a == b) =
        decide ((if a then 1 else 0 : Fin 2) = (if b then 1 else 0)) by decide +kernel) _ _)

end AxiomaticGW.GKM.GiventalHandleTransverse
