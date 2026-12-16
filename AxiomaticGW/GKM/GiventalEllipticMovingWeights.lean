/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorShapes
public import AxiomaticGW.GKM.GiventalNovikovDivisorWeights

/-! # Moving coefficients of the labelled elliptic divisors

The formulas for a genus-one divisor use only the forward frame, the two
metric series, the linear loop coefficient and the quadratic translation.
The sums and products are taken in the Novikov ring before extracting a curve. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticDivisorShapes
open Matrix GiventalNodeFactorization

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B}
    (m v : ι → NovikovSeries D K) (P R₁ : Matrix ι ι (NovikovSeries D K))
    (T₂ : ι → NovikovSeries D K) {S : Type} [Fintype S] [DecidableEq S]

/-- The raw elliptic graph coefficient in the original moving frame. Each
rational tail is oriented by its genera, so its symmetry divisor is one. -/
def EllipticDivisor.movingWeight (β : B) (a : S → ι → NovikovSeries D K) :
    EllipticDivisor S → K
  | .kappa => (∑ i, m i * v i * T₂ i * ∏ j, (P *ᵥ a j) i) β
  | .psi s => (∑ i, (m i * v i * ∏ j ∈ Finset.univ.erase s, (P *ᵥ a j) i) *
      -(∑ j, R₁ i j * (P *ᵥ a s) j)) β
  | .loop => (∑ i, v i * R₁ i i * (m i * ∏ j, (P *ᵥ a j) i)) β *
      algebraMap ℚ K (2 : ℚ)⁻¹
  | @EllipticDivisor.tail _ M V _ _ _ _ e =>
    (∑ i, ∑ j, v i * R₁ j i * (m i * v i * ∏ t : M, (P *ᵥ a (e (.inl t))) i) *
      (m j * ∏ t : V, (P *ᵥ a (e (.inr t))) j)) β

variable {m v P} {E n : ℕ} {Q η : Matrix ι ι (NovikovSeries D K)} {u : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

/-- The explicit formula is the coefficient in the certified graph enumerator
for every labelled presentation and every retained effective curve. -/
theorem EllipticDivisor.surfaceTermWeight (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : B) (hb : β ∈ D.bounded E) (hn : 1 ≤ n) (s : StableArity 1 S)
    (a : S → ι → NovikovSeries D K) (d : EllipticDivisor S) :
    frame.surfaceTermWeight c β hb (d.source s) a = d.movingWeight m v P (R 1) (T 2) β a := by
  cases d with
  | kappa =>
    simpa only [movingWeight, source, pow_one] using
      frame.surface_kappa_divisor_weight c β hb hn 1 s a
  | psi i =>
    have he : (EllipticDivisor.psi i).source s =
        TautologicalStratum.oneVertex 1 S s 0 (fun t ↦ if t = i then 1 else 0) := by
      apply congrArg (TautologicalStratum.oneVertex 1 S s 0)
      funext t
      by_cases h : t = i <;> simp only [h, if_true, if_false]
    rw [he]
    simpa only [movingWeight, pow_one] using frame.surface_psi_divisor_weight c β hb hn 1 s i a
  | loop =>
    simpa only [movingWeight, source, pow_zero, mul_one] using
      frame.surface_loop_divisor_weight c β hb hn 0 (StableArity.double_option_iff.mpr s) a
  | tail h k e =>
    simpa only [movingWeight, source, pow_one, pow_zero, mul_one, Nat.one_ne_zero, false_and,
      if_false, Nat.cast_one, inv_one, map_one] using
      frame.surface_separating_divisor_weight c β hb hn 1 0 e h k a

end AxiomaticGW.GKM.GiventalEllipticDivisorShapes
