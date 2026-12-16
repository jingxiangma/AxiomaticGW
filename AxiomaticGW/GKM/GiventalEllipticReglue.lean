/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBridgeSwap
public import AxiomaticGW.GKM.GiventalEllipticPair

/-! # Regluing at a distinguished elliptic node

The old mark determines which elliptic component comes first. An
isomorphism from the resulting ordered gluing to the original graph
must also take the new last edge to the distinguished edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticReglue

open TautologicalStratum (mk mk_eq_mk)
open GiventalEllipticPair (Pair component pair)
open GiventalBridgeSwap (swap edge_last relabel)
open GiventalPrimitiveEllipticCut (genus)

local notation "a" => (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)
local notation "Graph" => DecoratedStableGraph (Fin 1)

/-- The ordered source includes the powers at both attaching points. -/
def glue (p : Pair) : TautologicalStratum 2 (Fin 1) :=
  (p.1.separating p.2).relabel a

variable (G : Graph) (hg : G.graph.totalGenus = 2) (e : Fin G.graph.edgeCount)

/-- A presentation of the ordered pair that also remembers the chosen edge. -/
def Presents (p : Pair) : Prop :=
  ∃ (L : DecoratedStableGraph (Option (Fin 1))) (R : DecoratedStableGraph (Option (Fin 0)))
    (hl : L.graph.totalGenus = 1) (hr : R.graph.totalGenus = 1)
    (φ : ((L.separating R).relabel a).Iso G),
    p = (mk L hl, mk R hr) ∧ φ.graphIso.edgeEquiv (Fin.last _) = e

-- The old leg is unique. This identification is the identity on every
-- internal flag, even after exchanging the two components.
private def restore (b : Fin 1 ≃ Fin 1) : (G.relabel b).Iso G where
  graphIso := {
    vertexEquiv := Equiv.refl _
    edgeEquiv := Equiv.refl _
    branchEquiv := fun _ ↦ Equiv.refl _
    legVertex_comm := fun s ↦ congrArg G.graph.legVertex (Subsingleton.elim (b.symm s) s)
    endpoint_comm := fun _ _ ↦ rfl
    genus_comm := fun _ ↦ rfl }
  kappaPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := fun s ↦ congrArg G.legPsiPower (Subsingleton.elim s (b.symm s))
  halfEdgePsiPower_comm := fun _ _ ↦ rfl

private theorem oriented (P : G.graph.BridgePartition e) (b : Fin 2)
    (u : P.Mark b ≃ Fin 1) (v : P.Mark (Equiv.swap 0 1 b) ≃ Fin 0) :
    Presents G e (component G hg P b u, component G hg P (Equiv.swap 0 1 b) v) := by
  let L := G.cutSeparating P 0
  let R := G.cutSeparating P 1
  let back := G.reglueSeparatingCut P
  fin_cases b
  · let t := (u.sumCongr v).trans a
    let φ := ((relabel L R u v).relabel a).trans
      ((back.relabel t).trans (restore G (P.labels.symm.trans t)))
    exact ⟨_, _, genus G hg P 0, genus G hg P 1, φ, rfl, P.edge_last⟩
  · let t := (u.sumCongr v).trans a
    let b' := (Equiv.sumComm (P.Mark 1) (P.Mark 0)).symm.trans t
    have h : (Equiv.sumComm (P.Mark 1) (P.Mark 0)).trans b' = t := by
      exact Equiv.ext fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ((R.separating L).relabel t).Iso G,
        ψ.graphIso.edgeEquiv (Fin.last _) = e := by
      rw [← h]
      refine ⟨(((swap L R).trans back).relabel b').trans
        (restore G (P.labels.symm.trans b')), ?_⟩
      exact (congrArg P.edgeNumbering (edge_last L R)).trans P.edge_last
    exact ⟨_, _, genus G hg P 1, genus G hg P 0, ((relabel R L u v).relabel a).trans ψ,
      rfl, hψ⟩

/-- Regluing the ordered elliptic pair recovers the marked edge itself,
including when the original first branch was the unmarked one. -/
theorem presents (he : ¬ G.graph.ConnectedAway e) : Presents G e (pair G hg e he) :=
  oriented G hg e _ _ _ _

/-- Forgetting the edge after regluing recovers the entire target stratum. -/
theorem glue_pair (he : ¬ G.graph.ConnectedAway e) : glue (pair G hg e he) = mk G hg := by
  obtain ⟨L, R, hl, hr, φ, hp, _⟩ := presents G hg e he
  rw [hp]
  exact mk_eq_mk _ hg ⟨φ⟩

/-- Equal ordered pairs are related by an automorphism carrying one
distinguished edge to the other, including all flag decorations. -/
theorem same_orbit (he : ¬ G.graph.ConnectedAway e)
    (f : Fin G.graph.edgeCount) (hf : ¬ G.graph.ConnectedAway f)
    (h : pair G hg e he = pair G hg f hf) :
    ∃ φ : G.Iso G, φ.graphIso.edgeEquiv e = f := by
  obtain ⟨L, R, hl, hr, φ, hp, het⟩ := presents G hg e he
  obtain ⟨M, N, hm, hn, ψ, hq, hft⟩ := presents G hg f hf
  rw [hp, hq] at h
  obtain ⟨l⟩ : Nonempty (L.Iso M) := Quotient.exact (congrArg Prod.fst h)
  obtain ⟨r⟩ : Nonempty (R.Iso N) := Quotient.exact (congrArg Prod.snd h)
  let θ := (l.separating r).relabel a
  refine ⟨(φ.symm.trans θ).trans ψ, ?_⟩
  change ψ.graphIso.edgeEquiv (θ.graphIso.edgeEquiv (φ.graphIso.edgeEquiv.symm e)) = f
  have ht : θ.graphIso.edgeEquiv (Fin.last _) = Fin.last _ :=
    StableGraphCode.separatingEdgesEquiv_last l.graphIso.edgeEquiv r.graphIso.edgeEquiv
  rw [← het, Equiv.symm_apply_apply, ht, hft]

end AxiomaticGW.GKM.GiventalEllipticReglue
