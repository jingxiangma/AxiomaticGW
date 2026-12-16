/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails

/-! # Ordinary descendants from a calibrated surface packet

For each stable marking set, a packet with sufficient loop precision supplies
its proper ancestor tensors. In the first positive energy window the native
wall coefficients attach every first cotangent tail. The ordinary surface
reconstruction identifies the resulting descendant on arbitrary regular states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitivePacketOrdinary
open EquivariantCoefficients PrimitivePacketTails
open PrimitiveNovikovWindow (bound)
open BlowupQuantumIdempotents (Index)
open SmallQuantumGeneratorComparison (state)
open PacketDescendant (StateSpecializes)

variable (X : SurfaceTarget) {S : Type} [Fintype S] [DecidableEq S] {g N : ℕ}
    {norm invNorm flatUnit : Index X → NovikovSeries X.effective Coefficient}
    {forward inverse eta : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {translation : ℕ → Index X → NovikovSeries X.effective Coefficient}

section

variable {energy : ℕ}
    (fr : GiventalNovikovFrame.Certified X.effective energy norm forward inverse eta flatUnit)
    (jet : GiventalNovikovJet.Certified X.effective energy N norm invNorm R translation)
    {CE : StableCurveCohomology Coefficient} (hs : StableArity g S)
    (hN : StableArity.dimension g S ≤ N) (Z : StrataRealization CE g S)
    (psi : PsiClasses CE) (IE : StableCurveIntegration CE)

/-- At any energy bound, if each complete positive tail column specializes
to the ordinary reconstruction through the requested powers, a finite
comparison of ancestor classes on basis tuples gives the stable descendant. -/
theorem ordinary_of_calibration
    (tail : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient)) (m : ℕ)
    (columns : ∀ k, 0 < k → k ≤ m → ∀ b ∈ X.effective.bounded energy, b ≠ 0 →
      ∀ i j : Index X, Specializes (tail k b (Pi.single j 1) i)
        (SurfaceDescendant.reconstructedCalibrationMatrix X k b (state X i) (state X j)))
    {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N₀ : NonseparatingPushforward C I)
    (H : GluingForgetfulCompatibility F N₀) (hsource : ∀ i, (WDVV.expression i).Compatible A F N₀)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (P : PsiClasses C) (T : SurfaceTheoryIdentification X Ω) (U : UnstableDescendantConventions M I)
    (laws : DescendantStringDilatonLaws M I) {Fdiv : ForgetfulPushforward C I}
    {Adiv : GWDivisorAxiom Ω Fdiv} {L : DescendantDivisorLaw M I Adiv}
    (Hdiv : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible Adiv)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible A F N₀)
    {G : StableMapIntersection U} {St : StableMapStabilization G}
    (K : RationalTailIntersection G St P)
    (regular : ∀ b (hb : b ∈ X.effective.bounded energy) (e : S → ℕ),
      ∑ s, e s ≤ StableArity.dimension g S → ∀ j : S → Index X,
        Specializes (PacketDescendant.ancestor fr jet hs Z psi IE b hb e
          (fun s ↦ Pi.single (j s) 1))
          (Ω.ancestorInvariant P I g S hs b e (fun s ↦ (state X (j s)).value)))
    (β : X.Curve) (hb : β ∈ X.effective.bounded energy) (d : S → ℕ)
    (a : S → Index X → Coefficient) (v : S → SurfaceCohomology X.blowups)
    (ha : ∀ s, StateSpecializes (a s) (coordinates X (v s))) (hd : ∀ s, d s ≤ m) :
    Specializes (PacketDescendant.descendant fr jet hs Z psi IE tail hN β hb d a)
      (M.invariant I g S hs β d v) := by
  apply PacketDescendant.ordinary_descendant fr jet hs hN Z psi IE tail K
    (fun x y ↦ StateSpecializes x (coordinates X y)) m _ _ β hb d a v ha hd
  · intro b hb e a v hav
    by_cases he : ∑ s, e s ≤ StableArity.dimension g S
    · let Q := (Ω.ancestorInvariant P I g S hs b e).compLinearMap
        (fun _ ↦ (coordinates X).symm.toLinearMap)
      let E := PacketDescendant.ancestorTensor (P := forward) jet hs Z psi IE b hb e
      have basis (j : S → Index X) :
          Specializes (E (fun s ↦ Pi.single (j s) 1)) (Q (fun s ↦ Pi.single (j s) 1)) := by
        simpa only [E, Q, PacketDescendant.ancestorTensor_apply fr,
          MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, coordinates_symm_single] using
          regular b hb e he j
      have h := PacketDescendant.tensor_specializes E Q basis a (fun s ↦ coordinates X (v s)) hav
      simpa only [E, Q, PacketDescendant.ancestorTensor_apply fr,
        MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        PacketDescendant.ancestor] using h
    · rw [GromovWittenTheory.ancestorInvariant_apply,
        CE.eq_zero_of_dimension_lt _ _ hs _ _ (psi.monomial_degree _ _ hs e) (lt_of_not_ge he),
        C.eq_zero_of_dimension_lt _ _ hs _ _ (P.monomial_degree _ _ hs e) (lt_of_not_ge he)]
      simpa only [mul_zero, map_zero] using specializes_of_eq_polynomial 0 rfl
  · intro k hk hkm b hb hn a v ha
    let Q := (coordinates X).conj (U.calibrationCoefficient k b)
    have basis (j : Index X) : StateSpecializes
        (tail k b (Pi.single j 1)) (Q (Pi.single j 1)) := by
      intro i
      dsimp only [Q, LinearEquiv.conj_apply_apply]
      rw [coordinates_symm_single, coordinates_apply,
        ← SurfaceDescendant.reconstructedCalibrationMatrix_eq U T laws Hdiv hpair A F N₀ H
          hsource hboundary p hp P hline hE houtput K]
      exact columns k hk hkm b hb hn i j
    have result := PacketDescendant.operator_specializes _ Q basis a (coordinates X v) ha
    simpa only [Q, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] using result

end

variable
    (fr : GiventalNovikovFrame.Certified X.effective (bound X) norm forward inverse eta flatUnit)
    (jet : GiventalNovikovJet.Certified X.effective (bound X) N norm invNorm R translation)
    {CE : StableCurveCohomology Coefficient} (hs : StableArity g S)
    (hN : StableArity.dimension g S ≤ N) (Z : StrataRealization CE g S)
    (psi : PsiClasses CE) (IE : StableCurveIntegration CE)

/-- A finite comparison of proper ancestor tensors suffices for powers zero and one
at each marking. The positive two-point operators are the canonical primitive wall
operators, compared with ordinary GW theory by WDVV and the line and exceptional seeds. -/
theorem ordinary_descendant {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N₀ : NonseparatingPushforward C I)
    (H : GluingForgetfulCompatibility F N₀) (hsource : ∀ i, (WDVV.expression i).Compatible A F N₀)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (P : PsiClasses C) (T : SurfaceTheoryIdentification X Ω) (U : UnstableDescendantConventions M I)
    (laws : DescendantStringDilatonLaws M I) {Fdiv : ForgetfulPushforward C I}
    {Adiv : GWDivisorAxiom Ω Fdiv} {L : DescendantDivisorLaw M I Adiv}
    (Hdiv : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible Adiv)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible A F N₀)
    {G : StableMapIntersection U} {St : StableMapStabilization G}
    (K : RationalTailIntersection G St P)
    (regular : ∀ b (hb : b ∈ X.effective.bounded (bound X)) (e : S → ℕ),
      ∑ s, e s ≤ StableArity.dimension g S → ∀ j : S → Index X,
        Specializes (PacketDescendant.ancestor fr jet hs Z psi IE b hb e
          (fun s ↦ Pi.single (j s) 1))
          (Ω.ancestorInvariant P I g S hs b e (fun s ↦ (state X (j s)).value)))
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X)) (d : S → ℕ)
    (a : S → Index X → Coefficient) (v : S → SurfaceCohomology X.blowups)
    (ha : ∀ s, StateSpecializes (a s) (coordinates X (v s))) (hd : ∀ s, d s ≤ 1) :
    Specializes (PacketDescendant.descendant fr jet hs Z psi IE (calibration X) hN β hb d a)
      (M.invariant I g S hs β d v) := by
  refine ordinary_of_calibration X fr jet hs hN Z psi IE (calibration X) 1 ?_
    A F N₀ H hsource hboundary p hp P T U laws Hdiv hpair hline hE houtput K regular
    β hb d a v ha hd
  intro k hk hk1 b hmem hn i j
  have he : k = 1 := by omega
  subst k
  exact first_specializes X b hmem hn i j

end AxiomaticGW.GKM.PrimitivePacketOrdinary
