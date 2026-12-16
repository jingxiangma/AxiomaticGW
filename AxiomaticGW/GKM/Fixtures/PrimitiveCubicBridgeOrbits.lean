/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGraphVariation
public import AxiomaticGW.GKM.GiventalPrimitiveBridgeOrder
public import AxiomaticGW.GKM.GiventalPrimitiveEllipticCut
import AxiomaticGW.GKM.GiventalPrimitiveCrossingIso

/-! # Primitive cubic bridge weights by unoriented edge orbit

The old markings are fixed by every graph automorphism. The two cut
components therefore supply the full symmetry denominator at each
separating edge orbit, even if the node powers agree. With one old mark
in genus two these are the two-point and one-point elliptic components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicBridgeOrbits

open EquivariantCoefficients Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalNodeOrbits (Aut)
open GiventalPrimitiveBridge (bridge)
open PrimitiveCubicGraphVariation (weight weight_eq)
open PrimitiveCubicBridgeCut (pairWeight)

variable {S : Type} [Fintype S]

/-- Orbits of separating edges, counted without an additional choice of branch. -/
abbrev Orbit (G : DecoratedStableGraph S) :=
  {q : MulAction.orbitRel.Quotient (Aut G) (Fin G.graph.edgeCount) //
    ¬ G.graph.ConnectedAway q.out}

open Classical in
/-- The second coordinate of the primitive graph weight is the sum of the
classical two-colour cut polynomials divided by the two component orders. -/
theorem weight_snd (X : SurfaceTarget) (d : Fin (count X)) [Nonempty S] [DecidableEq S]
    (G : DecoratedStableGraph S) (a : S → Index X) (hd : G.codimension ≤ 3) :
    (weight X d G a).2 =
      ∑ q : Orbit G,
        let P := G.graph.bridgePartition q.val.out q.property
        algebraMap ℚ Coefficient (((G.cutSeparating P 0).automorphismCount : ℚ) *
          ((G.cutSeparating P 1).automorphismCount : ℚ))⁻¹ *
          (∑ i, ∑ j, pairWeight X d G a q.val.out q.property i j) := by
  classical
  let J := GiventalNovikovGraphAction.factors (certified_three X)
  let A := fun s ↦ forwardSeries X *ᵥ Pi.single (a s) 1
  let f (e : Fin G.graph.edgeCount) : Coefficient := bridge (curve_mem X d) J G A e
  have hinv (φ : Aut G) (e) : f (φ • e) = f e :=
    (GiventalPrimitiveCrossingIso.bridge_iso (curve_mem X d) J φ hd A
      (PrimitiveCubicClassicalFactors.edge_zero X) e).symm
  have hoff (e) (he : G.graph.ConnectedAway e) : f e = 0 := by
    simp only [f, bridge, dif_pos he]
  rw [weight_eq X d G a hd]
  change algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹ * ∑ e, f e = _
  -- Use the same rational scalar action as the original graph denominator.
  letI : Module ℚ Coefficient := Algebra.toModule
  rw [← Algebra.smul_def]
  refine (GiventalPrimitiveBridgeOrder.unoriented_cut_sum G f hinv hoff).trans ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [Algebra.smul_def]
  exact congrArg (_ * ·) (PrimitiveCubicBridgeCut.bridge X d G hd a q.val.out q.property)

/-- Every orbit in the one-marked genus-two sum cuts into two genus-one
graphs. Exactly one retains the old leg in addition to its node marking. -/
theorem shape (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2) (q : Orbit G) :
    let P := G.graph.bridgePartition q.val.out q.property
    (∀ b, (G.cutSeparating P b).graph.totalGenus = 1) ∧
      ∃! b, Fintype.card (P.Mark b) = 1 := by
  intro P
  refine ⟨GiventalPrimitiveEllipticCut.genus G hg P, P.side (G.graph.legVertex 0), ?_, ?_⟩
  · simp only [GiventalPrimitiveEllipticCut.mark_count, if_true]
  · intro b hb
    rw [GiventalPrimitiveEllipticCut.mark_count] at hb
    split at hb
    · rename_i h
      exact h.symm
    · contradiction

end AxiomaticGW.GKM.PrimitiveCubicBridgeOrbits
