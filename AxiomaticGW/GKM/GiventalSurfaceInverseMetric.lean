/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # The inverse surface metric in a finite Novikov window

The inverse basis matrix has surface rows and idempotent columns. Applying it
to both legs of the diagonal inverse metric gives the inverse to the submitted
surface pairing, including the positive curve degrees of the moving frame.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovEdge

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q eta : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

/-- The inverse metric tensor in the submitted surface basis. -/
def surfaceInverseMetric (_f : Certified D E g P Q eta u)
    (_c : GiventalNovikovJet.Certified D E N g h R T) : Matrix ι ι (Coefficients D K E) :=
  Q.map (project D E) * diagonal (fun i ↦ project D E (h i)) * (Q.map (project D E)).transpose

/-- Contracting the first index with the submitted surface metric gives the identity. -/
theorem mul_surfaceInverseMetric (f : Certified D E g P Q eta u)
    (c : GiventalNovikovJet.Certified D E N g h R T) :
    eta.map (project D E) * f.surfaceInverseMetric c = 1 := by
  let p := P.map (project D E)
  let q := Q.map (project D E)
  let d := diagonal (fun i ↦ project D E (g i))
  let r := diagonal (fun i ↦ project D E (h i))
  have hdiag : d * r = 1 := by
    have hpair (i : ι) : project D E (g i) * project D E (h i) = 1 :=
      (c.inverseMetricUnit D i).inv_val
    simp only [d, r, diagonal_mul_diagonal, hpair, diagonal_one]
  rw [← f.metric_eq]
  calc
    (p.transpose * d * p) * (q * r * q.transpose) =
        p.transpose * (d * (p * q) * r) * q.transpose := by simp only [Matrix.mul_assoc]
    _ = p.transpose * q.transpose := by
      rw [show p * q = 1 from inverse_of_coeffs f.forwardInverse, Matrix.mul_one, hdiag,
        Matrix.mul_one]
    _ = 1 := by
      rw [← Matrix.transpose_mul, show q * p = 1 from inverse_of_coeffs f.inverseForward,
        Matrix.transpose_one]

/-- Contracting the second index with the submitted surface metric gives the identity. -/
theorem surfaceInverseMetric_mul (f : Certified D E g P Q eta u)
    (c : GiventalNovikovJet.Certified D E N g h R T) :
    f.surfaceInverseMetric c * eta.map (project D E) = 1 :=
  mul_eq_one_comm.mp (f.mul_surfaceInverseMetric c)

/-- Each inverse entry is the projection of the full Novikov contraction. -/
theorem surfaceInverseMetric_apply (f : Certified D E g P Q eta u)
    (c : GiventalNovikovJet.Certified D E N g h R T) (a b : ι) :
    f.surfaceInverseMetric c a b = project D E (∑ i, Q a i * h i * Q b i) := by
  rw [surfaceInverseMetric, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul]

/-- At each retained curve class the inverse metric uses the convolution on all three factors. -/
theorem surfaceInverseMetric_coeffAt (f : Certified D E g P Q eta u)
    (c : GiventalNovikovJet.Certified D E N g h R T) (β : {b // b ∈ D.bounded E}) (a b : ι) :
    GiventalNovikovGraphAction.coeffAt β (f.surfaceInverseMetric c a b) =
      ∑ i, (Q a i * h i * Q b i) β.val := by
  rw [f.surfaceInverseMetric_apply c, GiventalNovikovGraphAction.coeffAt_project]
  exact map_sum (NovikovSeries.coeff D β.val) _ _

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
