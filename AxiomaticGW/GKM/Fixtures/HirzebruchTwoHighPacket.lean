/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllPrimitive
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighFan

/-! # The exceptional double beyond the measured tail orders

At original power n + 4 the packet uses the two adjacent positive tail
orders n + 3 and n + 4. The degree-zero main component contributes both
the trace and the Hodge correction, while the exceptional main component
extracts the exceptional coordinate of the attached state.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GenusOnePsi (stableArity)
open SmallQuantumGeneratorComparison (generator)
open EllipticCoverStabilization (normal normal_add)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

/-- The trace over both fixed endpoints plus the contribution of (E,E). -/
private def rayTrace (a b : Coefficient) (k : ℕ) : Coefficient :=
  tailRestriction k (x-y) y a b + tailRestriction k (y-x) x b a +
    ((x-y)^k*y*b + (y-x)^k*x*a)/(x-y)^2

/-- Hodge contribution of the two endpoints at the double tail. -/
private def rayHodge (a b : Coefficient) (k : ℕ) : Coefficient :=
  -(tailRestriction k (x-y) y a b * (x / ((x-y)*y)) +
    tailRestriction k (y-x) x b a * (y / (x*(y-x))))

private theorem ray_trace (a b : Coefficient) (n : ℕ) :
    rayTrace a b (n+3) =
      highFundamental (x-y) y a b n + highFundamental (y-x) x b a n := by
  simp only [rayTrace, tailRestriction, highFundamental, pow_add, neg_sub]
  field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero]
  ring

private theorem ray_cotangent (a b : Coefficient) (n : ℕ) :
    rayTrace a b (n+2) + rayHodge a b (n+3) =
      highCotangent (x-y) y a b n + highCotangent (y-x) x b a n := by
  simp only [rayTrace, rayHodge, tailRestriction, highCotangent, pow_add, neg_sub]
  field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]
  ring

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)

/-- Stable-curve class for original power `n+4`. The tail operators see
both positive effective splittings even outside the measured table. -/
def highPacket (a : Fin 4 → Coefficient) (n : ℕ) : C.H 1 (Fin 1) :=
  transferWith f jet Z allCalibration a (n+2) * ψ.psi 1 (Fin 1) stableArity 0 +
    transferWith f jet Z allCalibration a (n+3)

theorem integrate_high (I : StableCurveIntegration C) (a : Fin 4 → Coefficient) (n : ℕ) :
    I.integrate 1 (Fin 1) stableArity (highPacket f jet Z ψ a n) =
      PacketDescendant.descendant f jet stableArity Z ψ I allCalibration (by decide)
        β double_mem (fun _ ↦ n + 4) (fun _ ↦ a) :=
  integrate_transfer f jet Z ψ I allCalibration a (n+2)

include native J

private theorem transfer_ray (a : Fin 4 → Coefficient) (n : ℕ) :
    transferWith f jet Z allCalibration a (n+2) =
      normal ψ (rayTrace (a 0+y*a 2) (a 0+x*a 2) (n+2))
        (rayHodge (a 0+y*a 2) (a 0+x*a 2) (n+2)) := by
  have he : generator X 0 = ε := by decide +kernel
  have hb : generator X 0 ∈ (D₁).bounded 2 := he.symm ▸ exceptional_mem
  have tail := primitive_coordinate (n+2) (by omega) a
  rw [← he] at tail
  rw [transferWith, exceptional_primary f jet native Z ψ U N J, ← he,
    allCalibration_generator, tail, f.flatTensor_apply,
    GeneratorProjection.elliptic_zero X 0 hb f jet native Z ψ U N J,
    EllipticClassicalDiagonal.classValue_diagonal X U N ψ _ _ J.divisors.1 J.divisors.2,
    all_restriction, sub_eq_add_neg, ← neg_smul, add_right_comm, ← add_smul, ← normal,
    Fin.sum_univ_four, Fin.sum_univ_four]
  let l := tailRestriction (n+2) (x-y) y (a 0+y*a 2) (a 0+x*a 2)
  let r := tailRestriction (n+2) (y-x) x (a 0+x*a 2) (a 0+y*a 2)
  change normal ψ ((0 + l + 0 + r) + _) (-(0 * _ + l * (x / ((x-y)*y)) +
    0 * _ + r * (y / (x*(y-x))))) = _
  rw [zero_add, add_zero, zero_mul, zero_add, zero_mul, add_zero]
  rfl

variable (L : EllipticCoverStabilization.Laws U ψ)
    (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

include L hm hi

/-- The complete stabilization agrees with the two adjacent tail orders.
The cotangent on the ancestor has square zero. -/
theorem high_comparison (a : Fin 4 → Coefficient) (n : ℕ) :
    highPacket f jet Z ψ a n = higherFromRows U ψ lead ins a (n+2) := by
  rw [highPacket, transfer_ray f jet native Z ψ U N J a n,
    transfer_ray f jet native Z ψ U N J a (n+1), normal_mul_psi, normal_add, zero_add,
    highFromRows_eq U ψ L lead ins hm hi]
  exact congrArg₂ (normal ψ) (ray_trace _ _ n) (ray_cotangent _ _ n)

/-- Integrate after the orientation sum, preserving the complete rational function. -/
theorem high_descendant (a : Fin 4 → Coefficient) (n : ℕ) :
    PacketDescendant.descendant f jet stableArity Z ψ I allCalibration (by decide)
      β double_mem (fun _ ↦ n + 4) (fun _ ↦ a) = highValue a n := by
  rw [← integrate_high f jet Z ψ I a n, high_comparison f jet native Z ψ U N J L lead ins hm hi,
    highFromRows_integral U ψ L lead ins hm hi J.integrate_psi]

end AxiomaticGW.GKM.HirzebruchTwoWindow
