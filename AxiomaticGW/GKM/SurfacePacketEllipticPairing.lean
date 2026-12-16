/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorIndex
public import AxiomaticGW.GKM.GiventalEllipticDivisorPairing
public import AxiomaticGW.GKM.GiventalEllipticMovingWeights

/-! # Numerical divisor pairing for the genus-one handle

A complementary cotangent test on the ordered rational normalization reduces
the whole surface packet to its curve weights and rational factorials. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalEllipticDivisorShapes GiventalDivisorStrata
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P₀ Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P₀ Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : B) (hb : β ∈ D.bounded E) (order : 1 ≤ n)
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) {S : Type} [Fintype S] [DecidableEq S]
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N P Z s)

include geom order in
/-- The only surface-dependent factors in the tested integral are the moving
packet's weights at the indicated full curve coefficient. -/
theorem surface_elliptic_handle_factorials (volume : I.integrate 0 (Option Bool)
      PsiBoundaryExpansion.tailStable 1 = 1)
    (a : S → ι → NovikovSeries D K) (k : Option (Option S) → ℕ)
    (hd : (∑ j, k j) + 1 = StableArity.dimension 0 (Option (Option S))) :
    let r := StableArity.double_option_iff.mpr s
    I.integrate 0 _ r (C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) *
        P.monomial 0 _ r k) =
      ∑ i : EllipticDivisorIndex S, i.presentation.movingWeight m v P₀ (R 1) (T 2) β a *
        algebraMap ℚ K (i.presentation.psiPairing k) := by
  dsimp only
  rw [frame.surface_elliptic_handle_pair c β hb order U F N P Z s geom a k hd,
    sum_divisors_eq_index s]
  apply Finset.sum_congr rfl
  intro i _
  let d := i.presentation
  have e := d.pullback_source U F N P Z s geom
  have v := pullback_divisor U F N P Z s geom (d.source s) (d.source_codimension s)
  rw [v] at e
  change frame.surfaceTermWeight c β hb (d.source s) a *
    I.integrate _ _ _ (cutDivisor U F P s (d.source s) * P.monomial 0 _ _ k) = _
  rw [e, d.surfaceTermWeight frame c β hb order s a,
    d.integrate_onHandle_monomial_of_geometry U F N P geom.forgetPsi geom.square geom.tailPsi
      geom.tailForget volume s k]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
