/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFivePointCancellation
public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatSewing
public import AxiomaticGW.GKM.GiventalFivePointTopIntegral
public import AxiomaticGW.GKM.SurfaceFlatUnitTop

/-! # The quadratic flat unit on the five-pointed rational curve

The weighted cancellation holds for arbitrary moving insertions once
the first is the unit. At any retained energy this gives a vanishing
integral. Top-degree detection identifies the residual class after
transporting states from the accepted flat basis.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients EquivariantCalibrationReplay GiventalDivisorUnit
open GiventalNovikovGraphAction GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)
open GiventalFivePointTopFrame (stable)
open GiventalFivePointLabels (Marks total)

namespace SurfaceQuadratic

variable (X : SurfaceTarget) {E : ℕ}
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {τ : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R τ)
    (hunit : u = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i))
    {C : StableCurveCohomology Coefficient}
    {V : StrataRealization C 0 Marks} {W : StrataRealization C 0 (Option (Fin 3))}
    {T : StrataRealization C 0 (Option (Fin 2))} {Y : StrataRealization C 0 (Fin 5)}
    (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (G : GiventalFivePointGeometry.Geometry V W T)
    (vol : G.integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)

include vol in
/-- With a unit at mark zero the integrated graph action vanishes coefficientwise. -/
theorem fivePoint_unit_integral
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible Y total stable e)
    (B : GiventalFivePointVolumes.Operations G.forget G.psi stable Y)
    (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient) (ha : a 0 = 1) :
    G.integration.integrate 0 _ stable (graphClass jet β hb 0 Y a) = 0 := by
  letI : Algebra ℚ (Coefficients X.effective Coefficient E) :=
    rationalAlgebra X.effective Coefficient E
  rw [graphClass, GiventalFivePointTopIntegral.integrate_graph_map G vol rename B]
  exact fivePoint_unit_coefficient X jet a ha β hb

include hunit vol in
/-- The five-point tensor with its new marking set to the submitted unit is
the pullback of the four-point tensor, for every retained curve. -/
theorem fivePoint_unit {S : Type} [Fintype S]
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible (Z 0 (Fin 5)) total stable e)
    (B : GiventalFivePointVolumes.Operations G.forget G.psi stable (Z 0 (Fin 5)))
    (geom : FirstOrderUnitRealization G.forget G.sep G.irr G.psi Z 0)
    (s : StableArity 0 S) (e : Fin 5 ≃ Option S) (he : e 0 = none)
    (hZ : (Z 0 (Fin 5)).RelabelCompatible (Z 0 (Option S)) stable s.option e)
    (detect : ∀ x ∈ (C.H 0 (Option S)).degree 2,
      G.integration.integrate 0 _ s.option x = 0 → x = 0)
    (a : S → Index X → Coefficient) :
    f.flatTensor jet β hb 0 (Z 0 (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget 0 S s (f.flatTensor jet β hb 0 (Z 0 S) a) := by
  have hd : StableArity.dimension 0 (Option S) ≤ 2 := by
    rw [← StableArity.dimension_equiv e]
    decide
  refine f.flatTensor_unit_of_top_integral jet (by decide) _
    hunit β hb geom s hd detect stable e hZ ?_ a
  intro b hu
  rw [← he, Equiv.symm_apply_apply] at hu
  exact fivePoint_unit_integral X jet β hb G vol rename B b hu

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

/-! ## Specialization to the first positive window -/

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {V : StrataRealization C 0 Marks} {W : StrataRealization C 0 (Option (Fin 3))}
    {T : StrataRealization C 0 (Option (Fin 2))} {Y : StrataRealization C 0 (Fin 5)}
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    (G : GiventalFivePointGeometry.Geometry V W T)
    (vol : G.integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)

include vol in
/-- With a unit at mark zero the integrated graph action vanishes coefficientwise. -/
theorem fivePoint_unit_integral
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible Y total stable e)
    (B : GiventalFivePointVolumes.Operations G.forget G.psi stable Y)
    (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient) (ha : a 0 = 1) :
    G.integration.integrate 0 _ stable (graphClass (certified_two X) β hb 0 Y a) = 0 :=
  SurfaceQuadratic.fivePoint_unit_integral X (certified_two X) β hb G vol rename B a ha

include vol in
/-- The five-point tensor with its new marking set to the submitted unit is
the pullback of the four-point tensor, for every retained curve. -/
theorem quadraticTensor_fivePoint_unit {S : Type} [Fintype S]
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible (Z 0 (Fin 5)) total stable e)
    (B : GiventalFivePointVolumes.Operations G.forget G.psi stable (Z 0 (Fin 5)))
    (geom : FirstOrderUnitRealization G.forget G.sep G.irr G.psi Z 0)
    (s : StableArity 0 S) (e : Fin 5 ≃ Option S) (he : e 0 = none)
    (hZ : (Z 0 (Fin 5)).RelabelCompatible (Z 0 (Option S)) stable s.option e)
    (detect : ∀ x ∈ (C.H 0 (Option S)).degree 2,
      G.integration.integrate 0 _ s.option x = 0 → x = 0)
    (a : S → Index X → Coefficient) :
    quadraticTensor X β hb 0 (Z 0 (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget 0 S s (quadraticTensor X β hb 0 (Z 0 S) a) :=
  SurfaceQuadratic.fivePoint_unit X (frame X) (certified_two X) (surfaceUnit_flat X)
    β hb G vol rename B geom s e he hZ detect a

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
