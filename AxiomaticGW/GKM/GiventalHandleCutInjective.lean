/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementHandleRealization

/-! # Recovering a marked graph from its ordered connected cut

Gluing the two new labels retains the new edge together with the branch formerly
labelled `none`. This recovers the full marked isomorphism class, including every
original decoration, from a successful cut.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleCutInjective

open GiventalNodeOrbits GiventalRefinementOrbits GiventalRefinementHandleRealization
variable {S : Type} [Fintype S] {g : ℕ}

/-- The new nonseparating edge with its branch coming from the marking `none`. -/
def newFlag (D : DecoratedStableGraph (Option (Option S))) : Flag D.nonseparating :=
  (Fin.last D.graph.edgeCount, 0)

/-- Extending a labelled graph isomorphism preserves the appended edge and its first branch. -/
theorem extend_flag {D E : DecoratedStableGraph (Option (Option S))} (a : D.Iso E) :
    flagIso a.nonseparating (newFlag D) = newFlag E := by
  apply Prod.ext
  · change ((finSuccEquivLast.trans a.graphIso.edgeEquiv.optionCongr).trans finSuccEquivLast.symm)
      (Fin.last _) = Fin.last _
    rw [Equiv.trans_apply, Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
      Option.map_none, finSuccEquivLast_symm_none]
  · change Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
      (Equiv.refl _) a.graphIso.branchEquiv
      (Fin.last _) 0 = 0
    rw [Fin.lastCases_last, Equiv.refl_apply]

/-- Glue two ordered external markings and keep the first flag of the new edge.
The construction descends to normalization strata with their fixed labels. -/
def reglueClass (x : TautologicalStratum g (Option (Option S))) : MarkedClass S :=
  Quotient.liftOn x (fun P ↦ Quotient.mk _ ⟨P.1.nonseparating, newFlag P.1⟩)
    (fun _ _ ⟨a⟩ ↦ Quotient.sound ⟨a.nonseparating, extend_flag a⟩)

/-- The graph isomorphism from gluing after a successful cut also preserves
the selected branch, including when it had index one before cutting. -/
theorem reglue_flag {G : DecoratedStableGraph S} (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    flagIso (reglue t h) (newFlag (orderedCut t h)) = t := by
  obtain ⟨e,b⟩ := t
  fin_cases b
  · exact Prod.ext (StableGraphCode.cutEdgeNumbering_last e) rfl
  · apply Prod.ext (StableGraphCode.cutEdgeNumbering_last e)
    change Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
      (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _) (Fin.last _) 0 = 1
    rw [Fin.lastCases_last, Equiv.swap_apply_left]

/-- Regluing recovers a marked class whenever its ordered cut returns a stratum. -/
theorem reglue_of_cut {q : MarkedClass S} {x : TautologicalStratum g (Option (Option S))}
    (hx : cutStratum g q = some x) : reglueClass x = q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    change cutRepresentative g z.graph z.boundary = some x at hx
    unfold cutRepresentative at hx
    split_ifs at hx with h
    cases Option.some.inj hx
    exact Quotient.sound ⟨reglue z.boundary h.2, reglue_flag z.boundary h.2⟩

/-- Two decorated marked graphs giving the same connected ordered cut are equal. -/
theorem cut_injective {q r : MarkedClass S} {x : TautologicalStratum g (Option (Option S))}
    (hq : cutStratum g q = some x) (hr : cutStratum g r = some x) : q = r :=
  (reglue_of_cut hq).symm.trans (reglue_of_cut hr)

end AxiomaticGW.GKM.GiventalHandleCutInjective
