/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicImported
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPowers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicZero

/-! # One submitted cubic packet for primitive genus-two descendants

The positive ancestor and the curve-zero ancestors of its two-point
columns all use the same jet in the original flat basis. The raised
columns come from the primitive calibration. The comparison uses the
complete curve-zero identity even for the final tail, where no exterior
cotangent power remains.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicSubmitted

open EquivariantCoefficients PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (cubicLoop cubicTranslation)
open GenusTwoLocalizationClass (stable)
open PrimitivePacketTails (calibration)
open SmallQuantumGeneratorComparison (state)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)

local notation "Series" => NovikovSeries X.effective Coefficient
local notation "β" => curve X d
local notation "v" => Pi.single j (1 : Coefficient)

variable {g h u : Index X → NovikovSeries X.effective Coefficient}
    {M Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (frame : GiventalNovikovFrame.Certified X.effective (bound X) g M Q η u)
    (jet : GiventalNovikovJet.Certified X.effective (bound X) 3 g h R T)
    {C : StableCurveCohomology Coefficient}

/-- The submitted tensor at the primitive degree and at zero, tested
against all surviving powers of the marking. -/
def value (P : PsiClasses C) (I : StableCurveIntegration C)
    (Z : StrataRealization C 2 (Fin 1)) (r : ℕ) : Coefficient :=
  let trace := I.integrate 2 (Fin 1) (stable 1)
  let test := P.monomial 2 (Fin 1) (stable 1)
  trace (frame.flatTensor jet β (curve_mem X d) 2 Z (fun _ ↦ v) * test (fun _ ↦ r)) +
    ∑ k ∈ Finset.Ico (r - 5) r,
      trace (frame.flatTensor jet 0 (GeneratorProjection.zero_mem_window X) 2 Z
        (fun _ ↦ calibration X (k+1) β v) * test (fun _ ↦ r-1-k))

variable (hg : ∀ i b, b ∈ X.effective.bounded (bound X) → g i b = seriesNorm X i b)
    (hh : ∀ i b, b ∈ X.effective.bounded (bound X) → h i b = seriesInverseNorm X i b)
    (hr : ∀ n ≤ 3, ∀ i j b, b ∈ X.effective.bounded (bound X) → R n i j b =
      cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X) n i j b)
    (ht : ∀ n ≤ 4, ∀ i b, b ∈ X.effective.bounded (bound X) → T n i b =
      cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X) n i b)
    (hp : ∀ i j b, b ∈ X.effective.bounded (bound X) → M i j b = forwardSeries X i j b)
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)

include hg hh hr ht hp

/-- Replace the rational constant-map graphs by the submitted tensor.
This step needs no positive-degree localization or ordinary base change. -/
theorem value_eq_submitted
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1))) (r : ℕ) :
    PrimitiveCubicPowers.value X d j F P I G r
        (frame.surfaceClass jet β (curve_mem X d) 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1)) =
      value X d j frame jet P I (A 2 (Fin 1)) r := by
  have single : (fun (_ : Fin 1) i ↦ NovikovSeries.C X.effective ((v : Index X → Coefficient) i)) =
      (fun _ ↦ Pi.single j (1 : Series)) := by
    funext _ i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  have zero (a : Index X → Coefficient) :
      frame.flatTensor jet 0 (GeneratorProjection.zero_mem_window X) 2 (A 2 (Fin 1)) (fun _ ↦ a) =
        (PrimitiveNovikovWindow.frame X).flatTensor (certified_three X) 0
          (GeneratorProjection.zero_mem_window X) 2 (A 2 (Fin 1)) (fun _ ↦ a) := by
    rw [frame.flatTensor_apply, GiventalNovikovFrame.Certified.flatTensor_apply]
    exact GiventalNovikovRestriction.surfaceClass_at_order (le_refl (bound X))
      frame (PrimitiveNovikovWindow.frame X) jet 0 (GeneratorProjection.zero_mem_window X)
      (certified_three X) hg hh hr ht hp _ _ (fun _ _ _ _ ↦ rfl) _
  unfold PrimitiveCubicPowers.value value
  dsimp only
  rw [frame.flatTensor_apply, single]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [PrimitiveCubicZero.zero_eq X P I F G A L hA, zero]

variable {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups)
      X.Curve X.effective G.single.curves}
    {D : StableMapDescendants Ω} {U : UnstableDescendantConventions D G.single.integration}
    {W : StableMapIntersection U} {St : StableMapStabilization W}

/-- Specialize the submitted tensor expression under the geometric
localization, base-change and rational-tail hypotheses. The ordinary
calibration equality follows from genus-zero reconstruction. -/
theorem invariant
    (K : RationalTailIntersection W St G.single.psi)
    (B : PrimitiveCubicDescendant.BaseChange X d j F P I G Ω)
    (hcal : ∀ power beta row col,
      SurfaceDescendant.reconstructedCalibrationMatrix X power beta row col =
        row.coordinate (U.calibrationCoefficient power beta col.value))
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) - G.localized (direction X d) v ∈
      (C.H 2 (Fin 1)).degree 4) (r : ℕ) (hpos : 0 < r) :
    Specializes (value X d j frame jet P I (A 2 (Fin 1)) r)
      (D.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ r)
        (fun _ ↦ SurfaceBasisLabel.value (state X j))) := by
  rw [← value_eq_submitted X d j frame jet hg hh hr ht hp F P I G A L hA,
    PrimitiveCubicImported.graph X frame jet hg hh hr ht hp d j]
  exact PrimitiveCubicPowers.invariant X d j F P I G K B hcal A L detect hA hlocal r hpos

end AxiomaticGW.GKM.PrimitiveCubicSubmitted
