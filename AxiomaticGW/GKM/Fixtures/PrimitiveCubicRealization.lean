/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSingleSource
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicProjector
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticSources

/-! # From geometric inputs to the primitive genus-two descendant

Use the same degree-zero theory and proper pushforwards for the localization
class and the loop action. The only positive-curve identification needed for
the descendant concerns the virtual pushforward and the fixed loci.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicRealization

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (stable MarkedBaseChange)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCubicAction (action)
open PrimitiveCubicClassComparison (stabilized)
open SmallQuantumGeneratorComparison (generator)
open GenusTwoCubicMoment (evaluate)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)

/-- Constant-map identifications and the stable-curve geometry used at both ends. -/
structure Geometry where
  /-- One-point genus-two constant maps and the rational tautological inputs. -/
  single : PrimitiveCubicSingleSource.Geometry X F P I
  /-- Extend the same rational classes on the two-point space. -/
  base : MarkedBaseChange single.psi single.integration P I 2
  /-- Constant maps evaluate both markings at the same fixed point. -/
  pair : ∀ a : Fin 2 → Index X → Coefficient, F.omega 2 (Fin 2) (stable 2) 0 a =
    GenusTwoClassicalPairGeometry.fixedPointClass X base single.hodge
      ((request X).restrictions *ᵥ a 0) ((request X).restrictions *ᵥ a 1)
  /-- The submitted unit is flat. -/
  unit_eq : F.unit = Pi.single (request X).unitIndex 1
  /-- The elliptic constant-map classes and proper pushforwards. -/
  elliptic : PrimitiveCubicEllipticSources.Geometry X F P I
  /-- The dilaton factor on the one-marked genus-two space. -/
  dilaton : P.kappa elliptic.forget 2 (Fin 1) (stable 1) 0 = 3

namespace Geometry

variable {X F P I} (G : Geometry X F P I)

/-- Restriction of the same geometry to the translation vertex. -/
def projector : PrimitiveCubicProjector.Geometry X F P I where
  curves := G.single.curves
  psi := G.single.psi
  integration := G.single.integration
  hodge := G.single.hodge
  rational := G.single.rational
  base := G.base
  realization := G.pair
  unit_eq := G.unit_eq

include G in
/-- Evaluate all four source families using only curve-zero data. -/
theorem moments : PrimitiveCubicAction.Moments X F P I :=
  ⟨G.single.single, G.projector.extra, G.elliptic.left, G.elliptic.right⟩

variable (d : Direction X) (a : Index X → Coefficient)

/-- Stabilized fixed loci for a flat state in the submitted surface basis. -/
def localized : C.H 2 (Fin 1) :=
  stabilized X d F P I G.elliptic.forget G.elliptic.sep ((request X).restrictions *ᵥ a)

/-- The comparison holds before testing by a cotangent class. -/
theorem comparison :
    G.localized d a - action X d F P I G.elliptic.forget G.elliptic.sep
      G.single.Z G.single.L (PrimitiveCubicLoop.cubic X) ((request X).restrictions *ᵥ a) ∈
      (C.H 2 (Fin 1)).degree 4 :=
  PrimitiveCubicClassComparison.through_three X d F P I G.elliptic.forget G.elliptic.sep
    _ G.projector.pullback G.dilaton G.single.Z G.single.L

/-- Pair the fixed loci with the retained cotangent line. -/
theorem pairing :
    I.integrate 2 _ (stable 1) (G.localized d a * P.psi 2 _ (stable 1) 0) =
      PrimitiveCubicMoment.predicted X d (evaluate G.single.psi G.single.integration G.single.Z)
        (PrimitiveCubicLoop.cubic X) ((request X).restrictions *ᵥ a) := by
  rw [localized, PrimitiveCubicClassComparison.test X d F P I G.elliptic.forget G.elliptic.sep
    _ G.projector.pullback G.dilaton G.single.Z G.single.L (by decide : 0 < 1) _
    (P.psi_degree 2 _ (stable 1) 0), mul_comm]
  exact PrimitiveCubicAction.integrate_action X d F P I G.elliptic.forget G.elliptic.sep
    G.single.Z G.single.L G.moments G.elliptic.irr G.elliptic.curves.K G.elliptic.curves.hK _ _

/-- Virtual localization through codimension three suffices for this descendant.
The untested top class is allowed to differ. -/
theorem specializes (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hlocal : F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) -
      G.localized d a ∈ (C.H 2 (Fin 1)).degree 4) :
    Specializes (PrimitiveCubicGeometry.descendant X d F P I cal a) 0 := by
  apply PrimitiveCubicAction.specializes X d F P I G.elliptic.forget G.elliptic.sep G.single.Z
    G.single.L G.moments G.elliptic.irr G.elliptic.curves.K G.elliptic.curves.hK cal a
    G.single.hZ (G.single.degreeZero _)
  simpa only [sub_add_sub_cancel] using
    (C.H 2 (Fin 1)).degree 4 |>.add_mem hlocal (G.comparison d a)

end Geometry

end AxiomaticGW.GKM.PrimitiveCubicRealization
