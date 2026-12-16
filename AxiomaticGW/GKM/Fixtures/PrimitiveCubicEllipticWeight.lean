/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeCut
public import AxiomaticGW.GKM.GiventalEllipticPairGluing
import AxiomaticGW.GKM.GiventalEllipticReglue
import AxiomaticGW.GKM.GiventalPrimitiveCrossingIso

/-! # The primitive bridge coefficient on ordered elliptic strata

Transporting a separating edge preserves its crossing coefficient and the
product of the two decorated automorphism orders. We may therefore evaluate
an orbit of separating edges on the gluing of its marked and unmarked
elliptic components in this order, even if the original flags were reversed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticWeight

open EquivariantCoefficients Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalEllipticPair (Pair pair)
open PrimitiveCubicBridgeCut (pairWeight bridge)
open TautologicalStratum (mk)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)

local notation "Graph" => DecoratedStableGraph (Fin 1)
local notation "a" => fun _ : Fin 1 ↦ j
local notation "u" => (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)

/-- One summand in the unoriented edge orbit sum, including the symmetry
orders of the two decorated components. -/
def weight (G : Graph) (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) :
    Coefficient :=
  let P := G.graph.bridgePartition e he
  algebraMap ℚ Coefficient (((G.cutSeparating P 0).automorphismCount : ℚ) *
    ((G.cutSeparating P 1).automorphismCount : ℚ))⁻¹ *
    (∑ i, ∑ k, pairWeight X d G a e he i k)

private theorem orders {G H : Graph} (φ : G.Iso H) {e : Fin G.graph.edgeCount}
    (P : G.graph.BridgePartition e) (Q : H.graph.BridgePartition (φ.graphIso.edgeEquiv e)) :
    ((G.cutSeparating P 0).automorphismCount : ℚ) * (G.cutSeparating P 1).automorphismCount =
      ((H.cutSeparating Q 0).automorphismCount : ℚ) * (H.cutSeparating Q 1).automorphismCount := by
  have h := Fintype.prod_equiv (φ.graphIso.branchEquiv e)
    (fun b ↦ ((G.cutSeparating P b).automorphismCount : ℚ))
    (fun b ↦ ((H.cutSeparating Q b).automorphismCount : ℚ)) (fun b ↦ by
      have hb := (GiventalBridgeTransport.componentIso φ P Q b).automorphismCount_eq
      rw [DecoratedStableGraph.relabel_automorphismCount] at hb
      exact congrArg Nat.cast hb)
  simpa only [Fin.prod_univ_two] using h

/-- A change of graph presentation may exchange the components. The
permutation of the flags also exchanges the powers and projector indices. -/
theorem weight_iso {G H : Graph} (φ : G.Iso H) (e : Fin G.graph.edgeCount)
    (he : ¬ G.graph.ConnectedAway e) (he' : ¬ H.graph.ConnectedAway (φ.graphIso.edgeEquiv e))
    (hd : G.codimension ≤ 3) :
    weight X d j G e he = weight X d j H (φ.graphIso.edgeEquiv e) he' := by
  have hd' : H.codimension ≤ 3 := φ.codimension_eq ▸ hd
  dsimp only [weight]
  rw [orders φ (G.graph.bridgePartition e he) (H.graph.bridgePartition _ he'),
    ← bridge X d G hd a e he, ← bridge X d H hd' a _ he']
  exact congrArg (_ * ·) (GiventalPrimitiveCrossingIso.bridge_iso (curve_mem X d)
    (GiventalNovikovGraphAction.factors (certified_three X)) φ hd
    (fun _ ↦ forwardSeries X *ᵥ Pi.single j 1) (PrimitiveCubicClassicalFactors.edge_zero X) e)

/-- Evaluate the marked-first pair on the last edge of its separating gluing. -/
def ordered (p : Pair) : Coefficient :=
  let L := (Quotient.out p.1).1
  let R := (Quotient.out p.2).1
  weight X d j ((L.separating R).relabel u) (Fin.last _)
    (GiventalEllipticPairGluing.separating L R u)

/-- On the cubic range the edge weight is determined by the ordered pair alone. -/
theorem weight_eq (G : Graph) (hg : G.graph.totalGenus = 2) (e : Fin G.graph.edgeCount)
    (he : ¬ G.graph.ConnectedAway e) (hd : G.codimension ≤ 3) :
    weight X d j G e he = ordered X d j (pair G hg e he) := by
  obtain ⟨L, R, hl, hr, φ, hp, ht⟩ := GiventalEllipticReglue.presents G hg e he
  let p := pair G hg e he
  let M := (Quotient.out p.1).1
  let N := (Quotient.out p.2).1
  have hm : mk M (Quotient.out p.1).2 = p.1 := Quotient.out_eq p.1
  have hn : mk N (Quotient.out p.2).2 = p.2 := Quotient.out_eq p.2
  obtain ⟨l⟩ : Nonempty (L.Iso M) := Quotient.exact ((congrArg Prod.fst hp).symm.trans hm.symm)
  obtain ⟨r⟩ : Nonempty (R.Iso N) := Quotient.exact ((congrArg Prod.snd hp).symm.trans hn.symm)
  let θ := (l.separating r).relabel u
  have hθ : θ.graphIso.edgeEquiv (Fin.last _) = Fin.last _ :=
    StableGraphCode.separatingEdgesEquiv_last l.graphIso.edgeEquiv r.graphIso.edgeEquiv
  let ψ := φ.symm.trans θ
  have hψ : ψ.graphIso.edgeEquiv e = Fin.last _ := by
    change θ.graphIso.edgeEquiv (φ.graphIso.edgeEquiv.symm e) = _
    rw [← ht, Equiv.symm_apply_apply, hθ]
  have hs := GiventalEllipticPairGluing.separating M N u
  have hw := weight_iso X d j ψ e he (by rw [hψ]; exact hs) hd
  change _ = weight X d j ((M.separating N).relabel u) (Fin.last _) hs
  simpa only [hψ] using hw

end AxiomaticGW.GKM.PrimitiveCubicEllipticWeight
