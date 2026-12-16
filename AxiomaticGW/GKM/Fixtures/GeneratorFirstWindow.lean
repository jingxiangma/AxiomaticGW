/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticClassComparison

/-! # Compatibility with the first positive energy window

The original quadratic action and any certified extension matching the
projected data have the same coefficient at each original generator.
In particular, the elliptic primary comparison for the exceptional curve
does not have to be repeated when the ruling and the double are added.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index Direction)
open EllipticPairStabilization (stable)
open EllipticPairHodge (classValue)
open GiventalNovikovJet (quadraticLoop)

variable (X : SurfaceTarget) (d : Fin (count X))

private theorem extract_representative
    (a : FirstOrderFixedPoints.Scalars Coefficient (Direction X)) :
    extract X Coefficient (direction X d) (representative X Coefficient a) =
      TrivSqZeroExt.map (LinearMap.proj (direction X d) :
        (Direction X → Coefficient) →ₗ[Coefficient] Coefficient) a := by
  apply TrivSqZeroExt.ext
  · rw [fst_extract, representative_zero, TrivSqZeroExt.fst_map]
  · rw [snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply]
    exact PrimitiveBlowupPacket.representative_curve X a d

/-- The existing first-window jet realizes the selected native component. -/
theorem firstWindow :
    Native X (direction X d) (seriesNorm X) (seriesInverseNorm X) (forwardSeries X)
      (quadraticLoop X.effective (seriesLoop X) (quadraticSeries X)) where
  metric i := extract_representative X d _
  reciprocal i := extract_representative X d _
  basis := by funext i j; exact extract_representative X d _
  linear := by funext i j; exact extract_representative X d _
  second := by funext i j; exact extract_representative X d _

variable {E : ℕ} (hb : curve X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X (direction X d) g h P R)
    {C : StableCurveCohomology Coefficient}

include native

/-- Surface inputs can themselves carry Novikov corrections. -/
theorem surfaceClass_first {S : Type} [Fintype S] {genus : ℕ}
    (st : StableArity genus S) (hd : StableArity.dimension genus S ≤ 2)
    (Z : StrataRealization C genus S) (a : S → Index X → NovikovSeries X.effective Coefficient) :
    f.surfaceClass jet (curve X d) hb genus Z a =
      (frame X).surfaceClass (certified_two X) (curve X d) (curve_mem X d) genus Z a :=
  surfaceClass_agree X (direction X d) hb (curve_mem X d) f jet native
    (frame X) (certified_two X) (firstWindow X d) st hd Z a

/-- The first-window primary fan comparison holds in the extended packet at
the same full curve. No assumptions are made on its other positive rows
beyond certification. -/
theorem packet_fan_first
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (j l : Index X) :
    EllipticPairHodge.packetClass X f jet Z (curve X d) hb ![Pi.single j 1, Pi.single l 1] =
      classValue X G.forget G.sep G.psi H (direction X d) j l 0 0 := by
  refine Eq.trans ?_ (packet_fan_class X G L H hL ops detect d j l)
  exact surfaceClass_first X d hb f jet native stable (by decide) Z _

end AxiomaticGW.GKM.GeneratorProjection
