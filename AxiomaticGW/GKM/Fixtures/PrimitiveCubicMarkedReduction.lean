/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeOrbits
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedStrata

/-! # Classical sources of a primitive one-marked genus-two packet

The first part uses classical projector classes, one distinguished kappa
insertion and multiplication by the exterior cotangent. The second part
runs over unoriented separating edge orbits with both elliptic component
orders. This identity still takes place on the target space of stable
curves. Comparing a cut sum with a geometric gluing is a separate step.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMarkedReduction

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicGraphVariation (weight stratum realize)
open PrimitiveCubicBridgeOrbits (Orbit weight_snd)
open PrimitiveCubicBridgeCut (pairWeight)
open PrimitiveCubicMarkedStrata (classicalPart unitClass markedClass first_class)
open PrimitiveCubicExpansion (motion)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    (G : DecoratedStableGraph (Fin 1))

local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "a" => fun _ : Fin 1 ↦ j

/-- Contributions grouped by the orbit of the distinguished edge. Both
cut graphs have genus one by `PrimitiveCubicBridgeOrbits.shape` in genus two. -/
def cuts : Coefficient := by
  classical
  exact ∑ q : Orbit G,
    let P := G.graph.bridgePartition q.val.out q.property
    algebraMap ℚ Coefficient (((G.cutSeparating P 0).automorphismCount : ℚ) *
      ((G.cutSeparating P 1).automorphismCount : ℚ))⁻¹ *
      (∑ i, ∑ k, pairWeight X d G a q.val.out q.property i k)

/-- The second coordinate has the same cut formula on every representative. -/
theorem second (hg : G.graph.totalGenus = 2) (hd : G.codimension ≤ 3) :
    (stratum X d a (TautologicalStratum.mk G hg)).2 = cuts X d j G := by
  have h : stratum X d a (TautologicalStratum.mk G hg) = weight X d G a := if_pos hd
  rw [h]
  exact weight_snd X d G a hd

variable {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 1))
    (P : PsiClasses C) (h : StableArity 2 (Fin 1))

/-- The sum of two-component contributions on the original target strata. -/
def elliptic : C.H 2 (Fin 1) :=
  ∑ x ∈ TautologicalStratum.boundedStrata (Fin 1) 2 3,
    cuts X d j (Quotient.out x).1 • Z.map (StrataModule.basis x)

/-- The result does not depend on the representatives chosen for the cuts. -/
theorem second_class : realize X d a Z Prod.snd = elliptic X d j Z := by
  unfold realize elliptic
  refine Finset.sum_congr ?_ fun x hx ↦ ?_
  · ext y
    rw [@TautologicalStratum.mem_boundedStrata (Fin 1) _ (Classical.decEq (Fin 1)),
      TautologicalStratum.mem_boundedStrata]
  · have hx' := (TautologicalStratum.mem_boundedStrata (Fin 1) 2 3 x).mp hx
    have he : TautologicalStratum.mk (Quotient.out x).1 (Quotient.out x).2 = x :=
      Quotient.out_eq x
    rw [← he] at hx'
    have hcut := second X d j _ (Quotient.out x).2 hx'
    rw [he] at hcut
    rw [hcut]

/-- A direct rewrite of the right side of `packet_decomposition` in the
claim-bound certificate. The only required realization law is for an
external cotangent line. No virtual localization input is used. -/
theorem reduction (hZ : Z.LegPsiCompatible P h) :
    realize X d a Z Prod.fst + realize X d a Z Prod.snd =
      (∑ i, (motion X (direction X d) ((R).col j) i • classicalPart X i Z 3 +
        R i j • unitClass X d i Z - markedClass X d i j Z P h)) + elliptic X d j Z := by
  rw [first_class X d j Z P h hZ, second_class]

end AxiomaticGW.GKM.PrimitiveCubicMarkedReduction
