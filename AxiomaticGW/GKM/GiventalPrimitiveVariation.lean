/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveCoefficient

/-! # One positive factor in a colored Novikov graph

At a nonzero curve with only the two trivial ordered splittings, the
coefficient is a sum over the site of the positive contribution. The
other factors are evaluated at curve zero, including the other edges
in a graph with parallel or self edges.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveVariation

open GiventalNovikovEdge (Coefficients rationalAlgebra)
open GiventalNovikovGraphAction (coeffAt)
open GiventalNovikovClassical (zeroCoeff)
open GiventalGraphAction (Factors jet_bounds)

variable {B K ι W : Type*} [AddCancelCommMonoid B] [CommRing K]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {β : B} (hb : β ∈ D.bounded E)
    (J : Factors N (Coefficients D K E) ι W)
    {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (c : Fin G.graph.vertexCount → ι) (a : S → W)

local notation "z" => zeroCoeff (K := K) D E

/-- A vertex includes all translations supported there. -/
def vertex (v : Fin G.graph.vertexCount) : Coefficients D K E :=
  J.vertex (c v) (G.graph.genus v) (G.kappaPower v)

/-- The leg includes the full Novikov dependence of the supplied insertion. -/
def leg (s : S) : Coefficients D K E :=
  J.leg (G.legPsiPower s) (c (G.graph.legVertex s)) (a s)

/-- Ordered two-flag weight at one edge. -/
def edge (e : Fin G.graph.edgeCount) : Coefficients D K E :=
  J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
    (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1))

/-- The classical weight of all factors other than the chosen edge. -/
def complement (e : Fin G.graph.edgeCount) : K :=
  (∏ v, z (vertex J G c v)) * (∏ s, z (leg J G c a s)) *
    ∏ k ∈ Finset.univ.erase e, z (edge J G c k)

/-- Only the specified edge carries the primitive curve class. -/
def edgeTerm (e : Fin G.graph.edgeCount) : K :=
  complement J G c a e * coeffAt ⟨β, hb⟩ (edge J G c e)

variable [DecidableEq B] (hne : β ≠ 0) (hs : D.splittings β = {(0, β), (β, 0)})

include hne hs in
/-- Keep the vertices and legs together, isolating each occurrence on a node. -/
theorem split :
    coeffAt ⟨β, hb⟩ (J.colored G c a) =
      coeffAt ⟨β, hb⟩ ((∏ v, vertex J G c v) * ∏ s, leg J G c a s) *
        (∏ e, z (edge J G c e)) + ∑ e, edgeTerm hb J G c a e := by
  change coeffAt ⟨β, hb⟩ (((∏ v, vertex J G c v) * ∏ s, leg J G c a s) *
    ∏ e, edge J G c e) = _
  rw [GiventalPrimitiveCoefficient.mul hb hne hs, map_prod, map_mul, map_prod, map_prod,
    GiventalPrimitiveCoefficient.prod hb hne hs, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [edgeTerm, complement, mul_comm (coeffAt _ _), ← mul_assoc]

include hne hs in
/-- Expand the contribution of each vertex, each marked leg and each edge.
All factors remain defined when a classical coefficient vanishes. -/
theorem colored [DecidableEq S] :
    coeffAt ⟨β, hb⟩ (J.colored G c a) =
      ((∑ v, coeffAt ⟨β, hb⟩ (vertex J G c v) *
          ∏ w ∈ Finset.univ.erase v, z (vertex J G c w)) *
        (∏ s, z (leg J G c a s)) +
       (∏ v, z (vertex J G c v)) *
        (∑ s, coeffAt ⟨β, hb⟩ (leg J G c a s) *
          ∏ t ∈ Finset.univ.erase s, z (leg J G c a t))) *
        (∏ e, z (edge J G c e)) + ∑ e, edgeTerm hb J G c a e := by
  rw [split hb J G c a hne hs, GiventalPrimitiveCoefficient.mul hb hne hs,
    map_prod, map_prod, GiventalPrimitiveCoefficient.prod hb hne hs,
    GiventalPrimitiveCoefficient.prod hb hne hs]

end AxiomaticGW.GKM.GiventalPrimitiveVariation
