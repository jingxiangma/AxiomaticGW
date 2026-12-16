/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.LegPsi

/-! # Separating external cotangents from a decorated stratum

External markings have fixed labels. Removing their cotangent powers leaves
the graph, its half-edge powers and all vertex κ decorations unchanged.
-/

@[expose] public section

namespace AxiomaticGW.TautologicalStratum
variable {S : Type} [Fintype S] {g : ℕ}

/-- Powers at the named external markings, independent of graph presentation. -/
def legPowers (x : TautologicalStratum g S) : S → ℕ :=
  Quotient.liftOn x (fun G ↦ G.1.legPsiPower) fun _ _ ⟨e⟩ ↦
    funext fun s ↦ (e.legPsiPower_comm s).symm

/-- Set just the external cotangent powers to zero. -/
def withoutLegPsi (x : TautologicalStratum g S) : TautologicalStratum g S :=
  Quotient.map (sa := decoratedStratumSetoid g S) (sb := decoratedStratumSetoid g S)
    (fun G ↦ ⟨{ G.1 with legPsiPower := 0 }, G.2⟩) (fun _ _ h ↦ by
      obtain ⟨e⟩ := h
      exact ⟨{
        graphIso := e.graphIso
        kappaPower_comm := e.kappaPower_comm
        legPsiPower_comm := fun _ ↦ rfl
        halfEdgePsiPower_comm := e.halfEdgePsiPower_comm }⟩) x

/-- Deleting and reinserting the labelled powers recovers the precise input stratum. -/
theorem withoutLegPsi_add (x : TautologicalStratum g S) :
    x.withoutLegPsi.addLegPsi x.legPowers = x := by
  induction x using Quotient.inductionOn with
  | _ G =>
    apply congrArg (Quotient.mk (decoratedStratumSetoid g S))
    apply Subtype.ext
    change DecoratedStableGraph.addLegPsi { G.1 with legPsiPower := 0 } G.1.legPsiPower = G.1
    simp only [DecoratedStableGraph.addLegPsi, Pi.zero_apply, Nat.zero_add]

/-- External cotangents have no effect on the node set. -/
theorem withoutLegPsi_edgeCount (x : TautologicalStratum g S) :
    x.withoutLegPsi.edgeCount = x.edgeCount := by
  induction x using Quotient.inductionOn with | _ G => rfl

/-- The difference of codimensions is exactly the total external cotangent power. -/
theorem withoutLegPsi_codimension (x : TautologicalStratum g S) :
    x.withoutLegPsi.codimension + ∑ s, x.legPowers s = x.codimension :=
  (addLegPsi_codimension x.withoutLegPsi x.legPowers).symm.trans
    (congrArg codimension x.withoutLegPsi_add)

end AxiomaticGW.TautologicalStratum
