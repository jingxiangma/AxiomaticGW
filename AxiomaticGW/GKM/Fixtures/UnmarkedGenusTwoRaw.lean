/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.SurfaceGenusTwoGeometry
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingElliptic

/-! # Ordered pushforwards for the unmarked genus-two Hodge calculation

The two divisor classes and their two decorated refinements come from the
same realization maps on the flag normalizations. No graph symmetry factor
is divided out by the realization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwoHodge

open EquivariantCoefficients GiventalGenusTwoBoundary TautologicalStratum
open GiventalEllipticTwoFrame (handleStable stable irreducible)
open GiventalGenusTwoHandleCut (labels image_irr)
open PrimitiveNovikovWindow (GenusTwoGeometry UnitGeometry)
open AdmcyclesGenusTwo (columns graph3 graph7)
open StrataModule (basis)
open scoped TensorProduct

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable
local notation "q" => GiventalGenusTwoHandle.flagsStable (Fin 0)
local notation "e₀" => Equiv.symm (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)

private theorem double_loop : columns 7 = (irreducible.relabel labels).nonseparating := by
  simp only [columns, graph7, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem decorated_bridge :
    columns 3 = ((oneVertex 1 _ t 0 (Pi.single none 1)).separating
      (fundamental 1 _ t)).relabel finSumFinEquiv := by
  simp only [columns, graph3, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

variable {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    (G : GiventalSmallSplits.Geometry Z)

local notation "M" => Z 2 (Fin 0)
local notation "F" => G.elliptic.sep
local notation "N" => G.elliptic.irr
local notation "ξ" => G.elliptic.psi.psi 1 (Option (Fin 0)) handleStable none
local notation "ρ" => C.rename 2 (Fin 0) (Fin 0 ⊕ Fin 0) s (handleStable.separating t) e₀

variable (hN : (Z 1 (Option (Option (Fin 0)))).NonseparatingCompatible
      (Z 2 (Fin 0)) G.elliptic.irr (GiventalGenusTwoHandle.stable (Fin 0)))

include hN in
/-- The irreducible divisor has two ordered flags on an elliptic curve. -/
theorem hirr : (M).map (basis irr) = (N).push 1 _ s 1 := by
  have h := G.relabel stable q labels (by decide) (fundamental 1 _ stable)
  rw [G.elliptic.elliptic_one, map_one,
    GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero q
      ((fundamental 1 _ stable).relabel labels) (by
        rw [relabel_codimension, fundamental_codimension])] at h
  change (M).map (basis (fundamental 1 _ q).nonseparating) = _
  rw [hN, h]

include hN in
/-- Column seven glues both pairs of ordered flags on the rational component. -/
theorem h7 : (M).map (basis (columns 7)) = (N).push 1 _ s ((N).push 0 _ q 1) := by
  rw [double_loop, hN, G.relabel stable q labels (by decide), image_irr G.elliptic,
    GiventalGenusTwoHandleMoments.line, smul_smul, map_div₀, map_one, map_ofNat,
    show (24 : Coefficient) * (1 / 24) = 1 by norm_num, one_smul]

variable {G} (J : GenusTwoGeometry G) (U : UnitGeometry G)
    (hF : (Z 1 (Option (Fin 0))).SeparatingCompatible (Z 1 (Option (Fin 0)))
      (Z 2 (Fin 0 ⊕ Fin 0)) G.elliptic.sep handleStable handleStable)

include J hF in
private theorem push_bridge (x y : TautologicalStratum 1 (Option (Fin 0))) :
    ρ ((M).map (basis ((x.separating y).relabel finSumFinEquiv))) =
      (F).push 1 1 _ _ t t (G.elliptic.ellipticComponent.map (basis x) ⊗ₜ[Coefficient]
        G.elliptic.ellipticComponent.map (basis y)) := by
  rw [← J.relabel, relabel_trans, Equiv.self_trans_symm, relabel_refl, hF, G.left]

include J hF in
/-- The separating divisor uses the fundamental class on each elliptic curve. -/
theorem hsep : ρ ((M).map (basis sep)) = (F).push 1 1 _ _ t t 1 := by
  change ρ ((M).map (basis (((fundamental 1 _ t).separating
    (fundamental 1 _ t)).relabel finSumFinEquiv))) = _
  rw [push_bridge J hF, G.elliptic.elliptic_component_one]
  rfl

include J U hF in
/-- Column three decorates the first ordered flag by its cotangent class. -/
theorem h3 : ρ ((M).map (basis (columns 3))) = (F).push 1 1 _ _ t t (ξ ⊗ₜ[Coefficient] 1) := by
  rw [decorated_bridge, push_bridge J hF, G.elliptic.elliptic_component_one,
    (GiventalGenusTwoSeparating.elliptic_realization G.elliptic G.operations (J.laws U)).2.1]

end AxiomaticGW.GKM.UnmarkedGenusTwoHodge
