/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.SeparatingCut
import AxiomaticGW.Tautological.GraphBounds

/-! # Separating edges of one-marked genus-two graphs

Each component of the cut carries its new node marking and at most one old
marking. Stability forces positive arithmetic genus on both sides, so both
components have genus one. No bound on the decorations is needed.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalPrimitiveEllipticCut

variable (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    {e : Fin G.graph.edgeCount} (P : G.graph.BridgePartition e) (b : Fin 2)

/-- Retained labels on the marked side, with the original label unchanged. -/
def marked (h : P.side (G.graph.legVertex 0) = b) : P.Mark b ≃ Fin 1 :=
  Equiv.subtypeUnivEquiv (fun s ↦ by rw [Subsingleton.elim s 0]; exact h)

/-- The opposite side has no old label. The new node marking is added by `Option`. -/
def unmarked (h : P.side (G.graph.legVertex 0) ≠ b) : P.Mark b ≃ Fin 0 := by
  letI : IsEmpty (P.Mark b) := ⟨fun s ↦ h (by rw [← Subsingleton.elim s.val 0]; exact s.property)⟩
  exact Equiv.equivOfIsEmpty _ _

/-- Precisely the side containing the original leg vertex retains the mark. -/
theorem mark_count :
    Fintype.card (P.Mark b) = if P.side (G.graph.legVertex 0) = b then 1 else 0 := by
  by_cases h : P.side (G.graph.legVertex 0) = b
  · rw [if_pos h, Fintype.card_congr (marked G P b h), Fintype.card_fin]
  · rw [if_neg h, Fintype.card_congr (unmarked G P b h), Fintype.card_fin]

include hg in
/-- Each component has arithmetic genus one, even if the component itself
contains loops or several vertices. -/
theorem genus : (G.cutSeparating P b).graph.totalGenus = 1 := by
  have pos (a : Fin 2) : 0 < (G.cutSeparating P a).graph.totalGenus := by
    have hv := (G.cutSeparating P a).graph.vertexCount_pos
    have hs := (G.cutSeparating P a).graph.vertexCount_add_two_le
    rw [Fintype.card_option, mark_count G P a] at hs
    split at hs <;> omega
  have hsum := G.cutSeparating_totalGenus P
  have h₀ := pos 0
  have h₁ := pos 1
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl <;> omega

end AxiomaticGW.GKM.GiventalPrimitiveEllipticCut
