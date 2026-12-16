/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoComparison
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubic
public import AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroRegularity
public import AxiomaticGW.GKM.PacketDescendant

/-! # Specialization of the complete unmarked tangent integral

The first two Chern factors at each fixed point have poles. Their mixed
degree-three sum cancels over the complete fixed-point set. In the absence
of markings the labelled reduction does not call any tail operators.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open EquivariantCoefficients CurveClassCohFT
open BlowupQuantumIdempotents (Index)
open GenusTwoClassicalCubic (coefficients_cubic cubic_character)
open HodgeDegreeZeroRegularity
open UnmarkedGenusTwoHodge (hirr hsep)
open PacketDescendant (descendant)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V}
    {G : GiventalSmallSplits.Geometry Z} (B : Geometry G)

/-- Cancellation of the mixed Hodge coefficients after summing all fixed points. -/
theorem hodge_integral_zero (a : Fin 0 → Index X → Coefficient) :
    G.elliptic.integration.integrate 2 _ s
      ((SurfaceHodgeCohFT.theory X B.geometry.chern).omega 2 _ s a) = 0 := by
  rw [UnmarkedGenusTwoHodge.integral X B.geometry B.unit (hirr G B.nonseparating)
    (hsep B.geometry B.separating) a, ← Finset.sum_div]
  simp only [cubic_character, ← coefficients_cubic]
  suffices h : ∑ i, (GenusTwoClassicalDivisor.coefficients X i 1 2 +
      GenusTwoClassicalDivisor.coefficients X i 2 1) = 0 by rw [h, zero_div]
  cases X
  · exact Plane.sum_mixed
  · exact OneBlowup.sum_mixed
  · exact TwoBlowups.sum_mixed

section Packet

variable {E N : ℕ} {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (F : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (c : GiventalNovikovJet.Certified X.effective E N g h R T)
    (cal : ℕ → X.Curve → (Index X → Coefficient) →ₗ[Coefficient] (Index X → Coefficient))
    (hd : StableArity.dimension 2 (Fin 0) ≤ N) (hb : 0 ∈ X.effective.bounded E)
    (e : Fin 0 → ℕ) (a : Fin 0 → Index X → Coefficient)

/-- No rational tail can be attached to a marked point in the empty label set. -/
theorem unmarked (Y : StrataRealization C 2 (Fin 0)) (ψ : PsiClasses C)
    (I : StableCurveIntegration C) (β : X.Curve) (hβ : β ∈ X.effective.bounded E) :
    descendant F c s Y ψ I cal hd β hβ e a =
      I.integrate 2 _ s (F.flatTensor c β hβ 2 Y a) := by
  rw [descendant, show (Finset.univ : Finset (Fin 0)).toList = [] by
    rw [Finset.univ_eq_empty, Finset.toList_empty], reduceWith, dif_pos hβ,
    PacketDescendant.ancestor, Pi.zero_def, ψ.monomial_zero, mul_one, F.flatTensor_apply]

/-- The zero-curve descendant specializes to zero using the packet class comparison.
No pointwise specialization of any single fixed-locus fraction is required. -/
theorem specializes
    (hc : F.flatTensor c 0 hb 2 (Z 2 (Fin 0)) a =
      (SurfaceHodgeCohFT.theory X B.geometry.chern).omega 2 _ s a) :
    Specializes (descendant F c s (Z 2 (Fin 0)) G.elliptic.psi G.elliptic.integration
      cal hd 0 hb e a) 0 := by
  rw [unmarked X, hc, hodge_integral_zero X B a]
  exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div],
    by rw [map_zero, zero_div]⟩

end Packet

end AxiomaticGW.GKM.UnmarkedGenusTwo
