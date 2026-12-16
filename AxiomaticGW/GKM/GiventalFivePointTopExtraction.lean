/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopMass

/-! # Extracting the weighted five-point sum

The raw volumes are integers. Any additive output, in particular the
coefficient of one retained curve class, therefore commutes with this sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopIntegral

variable {A K : Type*} [CommRing A] [CommRing K]

private theorem scale (out : A →+ K) (x : A) (n : ℕ) :
    out (x * n) = out x * n := by
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]

/-- Apply an additive map after collecting the weighted graph coefficients. -/
theorem map_weight (out : A →+ K) (f : TautologicalStratum 0 (Fin 5) → A) :
    out (weight f) = weight (fun x ↦ out (f x)) := by
  have m₂ (x : A) : out (x * 2) = out x * 2 := by simpa only [Nat.cast_ofNat] using scale out x 2
  have m₃ (x : A) : out (x * 3) = out x * 3 := by simpa only [Nat.cast_ofNat] using scale out x 3
  have m₅ (x : A) : out (x * 5) = out x * 5 := by simpa only [Nat.cast_ofNat] using scale out x 5
  simp only [weight, map_add, map_sum, m₂, m₃, m₅]

end AxiomaticGW.GKM.GiventalFivePointTopIntegral
