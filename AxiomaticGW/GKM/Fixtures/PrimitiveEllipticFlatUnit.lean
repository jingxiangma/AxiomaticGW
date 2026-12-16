/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFlatSewing
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticUnitIntegral
public import AxiomaticGW.GKM.SurfaceFlatUnitTop

/-! # The quadratic flat unit on the twice-marked elliptic curve

The diagonal symplectic cancellation supplies the top integral. The lower
orders follow from the flat-unit realization of the divisor action. The
only detection assumption is injectivity of integration on degree two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients EquivariantCalibrationReplay GiventalDivisorUnit
open BlowupQuantumIdempotents (Index)
open GiventalEllipticTwoFrame (stable)

namespace SurfaceQuadratic

variable (X : SurfaceTarget) {E : ℕ}
    {m v u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {τ : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E m P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 m v R τ)
    (hunit : u = fun i ↦ NovikovSeries.C X.effective
      ((Pi.single (request X).unitIndex 1 : Index X → Coefficient) i))
    {C : StableCurveCohomology Coefficient}
    {S : Type} [Fintype S] {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {V : StrataRealization C 0 (Fin 4)}

include hunit in
/-- Inserting the accepted flat unit in the two-point tensor gives the entire
pullback of the elliptic one-point tensor, for every retained curve. -/
theorem elliptic_unit (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (G : GiventalEllipticTwoGeometricSewing.Geometry (Z 1 (Fin 2)) V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)
    (geom : FirstOrderUnitRealization G.forget G.sep G.irr G.psi Z 1)
    (s : StableArity 1 S) (e : Fin 2 ≃ Option S) (he : e 0 = none)
    (hZ : (Z 1 (Fin 2)).RelabelCompatible (Z 1 (Option S)) stable s.option e)
    (detect : ∀ x ∈ (C.H 1 (Option S)).degree 2,
      G.integration.integrate 1 _ s.option x = 0 → x = 0)
    (a : S → Index X → Coefficient) :
    f.flatTensor jet β hb 1 (Z 1 (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget 1 S s (f.flatTensor jet β hb 1 (Z 1 S) a) := by
  have hd : StableArity.dimension 1 (Option S) ≤ 2 := by
    rw [← StableArity.dimension_equiv e]
    decide
  refine f.flatTensor_unit_of_top_integral jet (by decide) _
    hunit β hb geom s hd detect stable e hZ ?_ a
  intro b hu
  rw [← he, Equiv.symm_apply_apply] at hu
  have pair : b = ![1, b 1] := by
    funext i
    fin_cases i
    · exact hu
    · rfl
  rw [pair]
  exact elliptic_unit_integral X jet G L ops β hb _

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {S : Type} [Fintype S] {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {V : StrataRealization C 0 (Fin 4)}

/-- Inserting the accepted flat unit in the two-point tensor gives the entire
pullback of the elliptic one-point tensor, for every retained curve. -/
theorem quadraticTensor_elliptic_unit (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X))
    (G : GiventalEllipticTwoGeometricSewing.Geometry (Z 1 (Fin 2)) V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (R : EllipticPairTopVolumes.Operations G)
    (geom : FirstOrderUnitRealization G.forget G.sep G.irr G.psi Z 1)
    (s : StableArity 1 S) (e : Fin 2 ≃ Option S) (he : e 0 = none)
    (hZ : (Z 1 (Fin 2)).RelabelCompatible (Z 1 (Option S)) stable s.option e)
    (detect : ∀ x ∈ (C.H 1 (Option S)).degree 2,
      G.integration.integrate 1 _ s.option x = 0 → x = 0)
    (a : S → Index X → Coefficient) :
    quadraticTensor X β hb 1 (Z 1 (Option S))
        (fun | none => Pi.single (request X).unitIndex 1 | some i => a i) =
      C.forget 1 S s (quadraticTensor X β hb 1 (Z 1 S) a) :=
  SurfaceQuadratic.elliptic_unit X (frame X) (certified_two X) (surfaceUnit_flat X) β hb
    G L R geom s e he hZ detect a

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
