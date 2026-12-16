/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.LegPsi

/-! # Cotangent powers at the leg exposed by normalization

On each component of a separating cut, the newly exposed flag has label
`none`. Raising or lowering its power leaves all old markings unchanged.
The automorphism factor is unchanged because the exposed leg is labelled.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNodeLeg

open TautologicalStratum (mk)

/-- The monomial of degree `r` supported at the new node marking. -/
def added (S : Type) (r : ℕ) : Option S → ℕ :=
  Option.elim' r (fun _ ↦ 0)

theorem sum_added (S : Type) [Fintype S] (r : ℕ) : ∑ s, added S r s = r := by
  rw [Fintype.sum_option]
  change r + (∑ _ : S, 0) = r
  rw [Finset.sum_const_zero, Nat.add_zero]

variable {S : Type} [Fintype S] (G : DecoratedStableGraph (Option S))

/-- Subtract from the exposed flag alone, with natural-number truncation. -/
def lower (r : ℕ) : DecoratedStableGraph (Option S) :=
  { G with
    legPsiPower := Option.elim' (G.legPsiPower none - r) (fun s ↦ G.legPsiPower (some s)) }

/-- A newly inserted node power can always be removed. -/
theorem lower_addLegPsi (r : ℕ) : lower (G.addLegPsi (added S r)) r = G := by
  have hp : (lower (G.addLegPsi (added S r)) r).legPsiPower = G.legPsiPower := by
    funext s
    cases s with
    | none => exact Nat.add_sub_cancel _ _
    | some _ => rfl
  exact congrArg (fun p ↦ { G with legPsiPower := p }) hp

/-- An available node power can be removed and then restored. -/
theorem addLegPsi_lower (r : ℕ) (hr : r ≤ G.legPsiPower none) :
    (lower G r).addLegPsi (added S r) = G := by
  have hp : ((lower G r).addLegPsi (added S r)).legPsiPower = G.legPsiPower := by
    funext s
    cases s with
    | none => exact Nat.sub_add_cancel hr
    | some _ => rfl
  exact congrArg (fun p ↦ { G with legPsiPower := p }) hp

/-- Removing an available node power preserves the symmetry normalization. -/
theorem lower_automorphismCount (r : ℕ) (hr : r ≤ G.legPsiPower none) :
    (lower G r).automorphismCount = G.automorphismCount := by
  rw [← DecoratedStableGraph.addLegPsi_automorphismCount _ (added S r), addLegPsi_lower G r hr]

/-- The removed exponent accounts for exactly the drop in codimension. -/
theorem lower_codimension (r : ℕ) (hr : r ≤ G.legPsiPower none) :
    (lower G r).codimension + r = G.codimension := by
  have h := (lower G r).addLegPsi_codimension (added S r)
  rw [addLegPsi_lower G r hr, sum_added] at h
  exact h.symm

variable {g : ℕ}

/-- The node cotangent exponent on a stratum. -/
def power (x : TautologicalStratum g (Option S)) : ℕ :=
  Quotient.liftOn x (fun A ↦ A.1.legPsiPower none) fun _ _ h ↦ by
    obtain ⟨e⟩ := h
    exact (e.legPsiPower_comm none).symm

theorem power_mk (hg : G.graph.totalGenus = g) : power (mk G hg) = G.legPsiPower none := rfl

/-- Removal at the node descends to label-preserving isomorphism classes. -/
def lowerStratum (x : TautologicalStratum g (Option S)) (r : ℕ) :
    TautologicalStratum g (Option S) :=
  Quotient.map (fun A ↦ ⟨lower A.1 r, A.2⟩) (fun _ _ h ↦ by
    obtain ⟨e⟩ := h
    exact ⟨{ graphIso := e.graphIso
             kappaPower_comm := e.kappaPower_comm
             legPsiPower_comm := by
               rintro (_ | s)
               · exact congrArg (· - r) (e.legPsiPower_comm none)
               · exact e.legPsiPower_comm (some s)
             halfEdgePsiPower_comm := e.halfEdgePsiPower_comm }⟩) x

theorem lowerStratum_mk (hg : G.graph.totalGenus = g) (r : ℕ) :
    lowerStratum (mk G hg) r = mk (lower G r) hg := rfl

variable (x : TautologicalStratum g (Option S)) (r : ℕ)

/-- Multiplication increases the node exponent by the inserted power. -/
theorem power_addLegPsi : power (x.addLegPsi (added S r)) = power x + r := by
  refine Quotient.inductionOn x ?_
  intro A
  rfl

/-- The inserted node exponent is the full increase in codimension. -/
theorem degree_add : (x.addLegPsi (added S r)).codimension = x.codimension + r := by
  rw [TautologicalStratum.addLegPsi_codimension, sum_added]

/-- Removing the just-added node power recovers the original stratum. -/
theorem lowerStratum_addLegPsi : lowerStratum (x.addLegPsi (added S r)) r = x := by
  refine Quotient.inductionOn x ?_
  intro A
  apply congrArg (Quotient.mk _)
  exact Subtype.ext (lower_addLegPsi A.1 r)

/-- Every stratum carrying at least `r` node powers arises by insertion. -/
theorem addLegPsi_lowerStratum (hr : r ≤ power x) :
    (lowerStratum x r).addLegPsi (added S r) = x := by
  induction x using Quotient.inductionOn with
  | h A =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (addLegPsi_lower A.1 r hr)

/-- The node exponent is bounded by the total codimension, including on
a component with no surviving external markings. -/
theorem power_le : power x ≤ x.codimension := by
  have h := degree_add (lowerStratum x (power x)) (power x)
  rw [addLegPsi_lowerStratum x (power x) le_rfl] at h
  exact h.symm ▸ Nat.le_add_left _ _

end AxiomaticGW.GKM.GiventalNodeLeg
