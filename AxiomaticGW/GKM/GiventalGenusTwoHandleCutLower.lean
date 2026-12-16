/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutCoefficients
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutTop
import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Fundamental and divisor contributions in the elliptic contraction

Each cotangent subtracts the diagonal entry once. The raw loop gives
twelve copies of the same entry after division by the branch symmetry.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticTwoFrame TautologicalStratum
open GiventalGenusTwoHandle (flagsStable)
open GiventalGenusTwoHandleMoments (line flag_psi flag_kappa)
open StrataModule (basis)

local notation "S" => Option (Option (Fin 0))
local notation "t" => flagsStable (Fin 0)
local notation "δ" => GiventalGenusTwoHandleMoments.tail

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra
local notation "π" => project D E
local notation "e" i:arg => (fun _ : Fin 2 ↦ Pi.single i (1 : NovikovSeries D K))

variable (β : B) (hb : β ∈ D.bounded E) {C : StableCurveCohomology K}
local notation "ρ" => C.rename 1 _ _ stable t labels
local notation "out" => coeffAtLinear (D := D) (K := K) (Subtype.mk β hb)
variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : GiventalGenusTwoHandleMoments.Geometry G.forget G.sep G.irr G.psi)

omit [DecidableEq B] in
private theorem scale (x y : Coefficients D K E) (q : ℚ) :
    out (x * (algebraMap ℚ (Coefficients D K E) q * y)) =
      out (x * y) * algebraMap ℚ K q := by
  rw [mul_comm (algebraMap ℚ _ _), ← mul_assoc]
  exact GiventalRefinementPacket.coeffAt_rational_mul _ _ _

include L hn

/-- The six lower terms of the diagonal color i before summing colors. -/
theorem lower (i : ι) :
    (∑ x ∈ boundedStrata (Fin 2) 1 1,
      out (π (h i) * (factors c).stratumCoefficient x (e i)) • ρ (Z.map (basis x))) =
    out (π (h i)) • (1 : C.H 1 S) +
      out (π (h i) * (2 * (∑ j, π (R 1 i j)) + 10 * π (R 1 i i))) • line G.irr +
      out (π (h i) * ((∑ j, π (R 1 i j)) - 2 * π (R 1 i i) +
        (∑ j, π (R 1 j i)))) • δ G.sep := by
  have h₁ : 1 ≤ n := by omega
  rw [sum_frame, unit_coeff, mul_one, G.elliptic_one, map_one, kappa_coeff c h₁,
    image_kappa G L, psi_coeff c h₁, psi_coeff c h₁, image_psi G L, image_psi G L,
    irr_coeff c h₁, image_irr G, tail_coeff c h₁, image_tail G]
  have dbl (x : Coefficients D K E) :
      out (π (h i) * (2 * x)) = out (π (h i) * x) * 2 := by
    simpa only [map_ofNat] using scale β hb (π (h i)) x 2
  have ten (x : Coefficients D K E) :
      out (π (h i) * (10 * x)) = out (π (h i) * x) * 10 := by
    simpa only [map_ofNat] using scale β hb (π (h i)) x 10
  have half : algebraMap ℚ K (2 : ℚ)⁻¹ * 24 = 12 := by
    rw [← map_ofNat (algebraMap ℚ K) 24, ← map_mul, show (2 : ℚ)⁻¹ * 24 = 12 by norm_num,
      map_ofNat]
  rw [scale β hb, smul_smul, mul_assoc, half]
  have neg (x y : Coefficients D K E) : out (x * -y) = -out (x * y) := by
    rw [show x * -y = -(x * y) by ring, map_neg]
  rw [neg]
  simp only [mul_add, mul_sub, map_add, map_sub, map_neg, dbl, ten, Algebra.smul_def,
    map_ofNat, map_mul]
  ring

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
