/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBridgeTransport
public import AxiomaticGW.GKM.GiventalPrimitiveEllipticCut

/-! # The ordered pair of elliptic strata at a separating edge

The first component retains the original marking. The two new markings
correspond to the flags of the cut edge and retain their cotangent powers.
The order of this pair is independent of the numbering of those flags.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticPair

open GiventalPrimitiveEllipticCut (marked unmarked genus)
open GiventalBridgeTransport (side labels componentIso)
open TautologicalStratum (mk mk_eq_mk)

/-- Marked and unmarked elliptic strata, each with its additional node marking. -/
abbrev Pair := TautologicalStratum 1 (Option (Fin 1)) × TautologicalStratum 1 (Option (Fin 0))

theorem ne_swap : ∀ b : Fin 2, b ≠ Equiv.swap 0 1 b := by decide +kernel

variable (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)

/-- Cut a side and number just its old markings, keeping the new marking at none. -/
def component {e : Fin G.graph.edgeCount} (P : G.graph.BridgePartition e)
    (b : Fin 2) {n : ℕ} (a : P.Mark b ≃ Fin n) : TautologicalStratum 1 (Option (Fin n)) :=
  mk ((G.cutSeparating P b).relabel a.optionCongr) (genus G hg P b)

/-- The side containing the original marking comes first. -/
def pair (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) : Pair :=
  let P := G.graph.bridgePartition e he
  let b := P.side (G.graph.legVertex 0)
  let c := Equiv.swap 0 1 b
  (component G hg P b (marked G P b rfl), component G hg P c (unmarked G P c (ne_swap b)))

/-- Transport of the cut and renumbering of its old markings commute whenever
there is at most one old marking. -/
theorem component_iso {G H : DecoratedStableGraph (Fin 1)} (φ : G.Iso H)
    (hg : G.graph.totalGenus = 2) (hh : H.graph.totalGenus = 2) {e : Fin G.graph.edgeCount}
    (P : G.graph.BridgePartition e) (Q : H.graph.BridgePartition (φ.graphIso.edgeEquiv e))
    (b c : Fin 2) (hc : φ.graphIso.branchEquiv e b = c) {n : ℕ} [Subsingleton (Fin n)]
    (a : P.Mark b ≃ Fin n) (z : Q.Mark c ≃ Fin n) :
    component G hg P b a = component H hh Q c z := by
  subst c
  have h := (componentIso φ P Q b).relabel z.optionCongr
  have ha : (labels φ P Q b).trans z = a := Equiv.ext fun _ ↦ Subsingleton.elim _ _
  rw [DecoratedStableGraph.relabel_trans, ← Equiv.optionCongr_trans, ha] at h
  exact mk_eq_mk _ _ ⟨h⟩

/-- A graph isomorphism sends the ordered elliptic pair to the same pair,
even if it flips the two numbered flags of the distinguished edge. -/
theorem pair_iso {G H : DecoratedStableGraph (Fin 1)} (φ : G.Iso H)
    (hg : G.graph.totalGenus = 2) (hh : H.graph.totalGenus = 2) (e : Fin G.graph.edgeCount)
    (he : ¬ G.graph.ConnectedAway e) (he' : ¬ H.graph.ConnectedAway (φ.graphIso.edgeEquiv e)) :
    pair G hg e he = pair H hh (φ.graphIso.edgeEquiv e) he' := by
  let P := G.graph.bridgePartition e he
  let Q := H.graph.bridgePartition (φ.graphIso.edgeEquiv e) he'
  have hm : φ.graphIso.branchEquiv e (P.side (G.graph.legVertex 0)) =
      Q.side (H.graph.legVertex 0) := by
    rw [← φ.graphIso.legVertex_comm, side φ P Q]
  have swap : ∀ (σ : Equiv.Perm (Fin 2)) (b : Fin 2),
      σ (Equiv.swap 0 1 b) = Equiv.swap 0 1 (σ b) := by decide +kernel
  have hu := (swap (φ.graphIso.branchEquiv e) (P.side (G.graph.legVertex 0))).trans
    (congrArg (Equiv.swap 0 1) hm)
  exact Prod.ext (component_iso φ hg hh P Q _ _ hm _ _) (component_iso φ hg hh P Q _ _ hu _ _)

/-- Removing the bridge lowers the sum of codimensions by one. -/
theorem codimension (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) :
    G.codimension = (pair G hg e he).1.codimension + (pair G hg e he).2.codimension + 1 := by
  let P := G.graph.bridgePartition e he
  let b := P.side (G.graph.legVertex 0)
  have hs (d : Fin 2 → ℕ) : ∀ k, d k + d (Equiv.swap 0 1 k) = d 0 + d 1 := by
    intro k
    fin_cases k
    · rfl
    · exact Nat.add_comm _ _
  change G.codimension = ((G.cutSeparating P b).relabel _).codimension +
    ((G.cutSeparating P (Equiv.swap 0 1 b)).relabel _).codimension + 1
  rw [DecoratedStableGraph.relabel_codimension, DecoratedStableGraph.relabel_codimension,
    hs (fun k ↦ (G.cutSeparating P k).codimension), G.cutSeparating_codimension P]

end AxiomaticGW.GKM.GiventalEllipticPair
