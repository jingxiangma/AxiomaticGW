/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassClosure
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassSpecialization
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails
public import AxiomaticGW.GW.Descendants.PrimitiveOneMarking

/-! # Stable-map comparison for the one-marked cubic window

The equivariant theory has no virtual dimension grading over the character
field. Only the ordinary surface theory carries that grading. Specialize
the complete virtual classes at zero and at the requested generator. The
first descendant has one possible tail, whose attached primary vanishes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicDescendant

open EquivariantCoefficients
open PrimitiveNovikovWindow
open PrimitiveCubicAction (vertex)
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassSpecialization (Regular)
open SmallQuantumGeneratorComparison (state)
open GiventalKappaRealization (Laws)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)

local notation "α" => direction X d
local notation "v" => Pi.single j (1 : Coefficient)
local notation "w" => SurfaceBasisLabel.value (state X j)
local notation "β" => curve X d
local notation "trace" => I.integrate 2 (Fin 1) (stable 1)
local notation "ψ" => P.psi 2 (Fin 1) (stable 1) 0

variable {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups)
      X.Curve X.effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {T : StableMapStabilization W}
    (K : RationalTailIntersection W T G.single.psi)

/-- Base change of the two virtual pushforwards, before applying any
cotangent tests. The toric fixed loci and graph packet do not enter. -/
structure BaseChange (Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups)
    X.Curve X.effective G.single.curves) : Prop where
  /-- Ordinary states are lifted in the flat surface basis at curve zero. -/
  zero : ∀ a : SurfaceCohomology X.blowups, Regular G.single.L
    (F.omega 2 (Fin 1) (stable 1) 0
      (fun _ i ↦ (PrimitivePacketTails.coordinates X a i : Coefficient)))
    (Ω.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a))
  /-- Only the requested ordinary basis state is needed at positive degree. -/
  positive : Regular G.single.L (F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v))
    (Ω.omega 2 (Fin 1) (stable 1) β (fun _ ↦ w))

variable (B : BaseChange X d j F P I G Ω)

include B in
/-- The primary of the actual ordinary attaching state vanishes. -/
theorem primary_zero (a : SurfaceCohomology X.blowups) :
    Ω.ancestorInvariant G.single.psi G.single.integration 2 (Fin 1) (stable 1)
      0 (fun _ ↦ 0) (fun _ ↦ a) = 0 := by
  have h := (B.zero a).primary
  rw [G.single.degreeZero, GenusTwoPrimitiveFirst.primary_zero X P I G.single.Z G.single.hZ
    G.single.L] at h
  rw [GromovWittenTheory.ancestorInvariant_apply, PsiClasses.monomial_zero, mul_one]
  exact h.unique (by simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl)

include K B in
/-- Specialize the virtual ancestor and use the ordinary rational-tail law. -/
theorem first :
    Specializes (trace (F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) * ψ))
      (M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ 1) (fun _ ↦ w)) := by
  have ht : X.effective.positiveTailSplittings β = {(0, β)} := PrimitiveElliptic.tail_splittings α
  rw [K.descendant_primitive_one_marking ht (stable 1) 1 w, Finset.sum_range_one,
    primary_zero X d j F P I G B, add_zero, GromovWittenTheory.ancestorInvariant_apply,
    PsiClasses.monomial, Fin.prod_univ_one, pow_one]
  exact B.positive.first

include K B in
/-- Compare the submitted-window pairing with the stable-map descendant.
The only positive localization input concerns the virtual pushforward
and the independent sum of stabilized fixed loci. -/
theorem invariant_of_top
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (htop : ∀ i : Index X, vertex X F i (stable 1) -
      PrimitiveCubicMarkedPrecision.full X i (A 2 (Fin 1)) ∈ (C.H 2 (Fin 1)).degree 4)
    (hlocal : F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) - G.localized α v ∈
      (C.H 2 (Fin 1)).degree 4) :
    Specializes (trace ((frame X).surfaceClass (certified_three X) β (curve_mem X d) 2
      (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1) * ψ))
      (M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ 1) (fun _ ↦ w)) ∧
    M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ 1) (fun _ ↦ w) = 0 := by
  have hs := first X d j F P I G K B
  have hr := GenusTwoPrimitiveFirst.descendant_eq_integral X α F P I
    (PrimitivePacketTails.calibration X) v G.single.Z G.single.hZ G.single.L (G.single.degreeZero _)
  rw [curve, ← hr] at hs
  rw [← PrimitiveCubicClassClosure.reduction X d j F P I G A L detect htop hlocal
    (PrimitivePacketTails.calibration X)]
  exact ⟨hs, hs.unique (G.specializes α v (PrimitivePacketTails.calibration X) hlocal)⟩

include K B in
/-- The same result from a full degree-zero projector identification. -/
theorem invariant
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hv : ∀ i : Index X, vertex X F i (stable 1) =
      PrimitiveCubicMarkedPrecision.full X i (A 2 (Fin 1)))
    (hlocal : F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ v) - G.localized α v ∈
      (C.H 2 (Fin 1)).degree 4) :
    Specializes (trace ((frame X).surfaceClass (certified_three X) β (curve_mem X d) 2
      (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1) * ψ))
      (M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ 1) (fun _ ↦ w)) ∧
    M.invariant G.single.integration 2 (Fin 1) (stable 1) β (fun _ ↦ 1) (fun _ ↦ w) = 0 :=
  invariant_of_top X d j F P I G K B A L detect
    (fun i ↦ by rw [hv i, sub_self]; exact Submodule.zero_mem _) hlocal

end AxiomaticGW.GKM.PrimitiveCubicDescendant
