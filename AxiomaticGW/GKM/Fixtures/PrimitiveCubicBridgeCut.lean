/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassicalFactors
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEdgeSeries
public import AxiomaticGW.GKM.GiventalPrimitiveBridge
public import AxiomaticGW.GKM.GiventalPrimitiveCut

/-! # A primitive change of projector at a separating edge

The two components retain their old legs, translations and internal edges
at curve zero. The two new flags carry the classical inverse legs and the
primitive divided difference. Their order is inherited from the original
edge, whose second flag supplies the raised Euler weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicBridgeCut

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalGraphAction (jet_bounds)
open GiventalGraphNode (retained)
open GiventalPrimitiveColor (pair pair_endpoint)
open GenusTwoClassicalCubic (leg cubicLog)
open PrimitiveTaylorTranslation (offDiagonal)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne

variable (X : SurfaceTarget) (d : Fin (count X)) {S : Type} [Fintype S]
    (G : DecoratedStableGraph S) (hd : G.codimension ≤ 3) (a : S → Index X)
    (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) (i j : Index X)

local notation "J" => GiventalNovikovGraphAction.factors (certified_three X)
local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "c" => fun k ↦ leg (bernoulliOne X k) (cubicLog X k)

/-- Classical cut weights times the signed, raised two-flag polynomial.
The indices are ordered by the two original flags of the bridge. -/
def pairWeight : Coefficient :=
  let P := G.graph.bridgePartition e he
  let p := G.halfEdgePsiPower e 0
  let q := G.halfEdgePsiPower e 1
  retained B (G.cutSeparating P 0) some (fun _ ↦ i) (fun s ↦ (R).col (a s.val)) *
  retained B (G.cutSeparating P 1) some (fun _ ↦ j) (fun s ↦ (R).col (a s.val)) *
  ((request X).euler j * ∑ l ∈ Finset.range (p + 1), ∑ r ∈ Finset.range (q + 1),
    c i (p - l) * c j (q - r) *
      ((-1) ^ r * offDiagonal X (direction X d) (l + r + 1) i j))

include hd in
/-- The contribution of an ordered pair of distinct projectors before
applying the original decorated graph's automorphism factor. -/
theorem edgeTerm (hij : i ≠ j) :
    GiventalPrimitiveVariation.edgeTerm (curve_mem X d) J G (pair G.graph e he i j)
      (fun s ↦ forwardSeries X *ᵥ Pi.single (a s) 1) e =
    pairWeight X d G a e he i j := by
  have hv (v) := PrimitiveCubicClassicalFactors.vertex X (pair G.graph e he i j v)
    (G.graph.genus v) (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have hl (s) := PrimitiveCubicClassicalFactors.leg X (G.legPsiPower s)
    (((jet_bounds G).2.1 s).trans hd) (pair G.graph e he i j (G.graph.legVertex s)) (a s)
  have hk (k) := PrimitiveCubicClassicalFactors.edge X
    (G.halfEdgePsiPower k 0) (G.halfEdgePsiPower k 1) (((jet_bounds G).2.2 k).trans hd)
    (pair G.graph e he i j (G.graph.endpoint k 0)) (pair G.graph e he i j (G.graph.endpoint k 1))
  dsimp only [pairWeight]
  rw [GiventalPrimitiveVariation.edgeTerm, GiventalPrimitiveVariation.edge,
    pair_endpoint, pair_endpoint]
  refine congrArg₂ (· * ·) ?_
    (PrimitiveCubicEdgeSeries.edge_curve X d _ _ (((jet_bounds G).2.2 e).trans hd) i j hij)
  simp only [GiventalPrimitiveVariation.complement, GiventalPrimitiveVariation.vertex,
    GiventalPrimitiveVariation.leg, GiventalPrimitiveVariation.edge, hv, hl, hk]
  exact GiventalPrimitiveCut.separating B G e he i j (fun s ↦ (R).col (a s))

include hd in
/-- The mixed contribution can be summed over all projector pairs because
the primitive Taylor matrix has zero diagonal. -/
theorem bridge :
    GiventalPrimitiveBridge.bridge (curve_mem X d) J G
      (fun s ↦ forwardSeries X *ᵥ Pi.single (a s) 1) e =
      ∑ i, ∑ j, pairWeight X d G a e he i j := by
  rw [GiventalPrimitiveBridge.bridge, dif_neg he]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : u = v
  · subst v
    simp only [if_true, pairWeight, offDiagonal, mul_zero, Finset.sum_const_zero]
  · rw [if_neg h, edgeTerm X d G hd a e he u v h]

end AxiomaticGW.GKM.PrimitiveCubicBridgeCut
