/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoImport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedExpansion
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetCubic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedQuadratic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailUniqueness
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction

/-! # Descendant comparison at twice the exceptional class

The three primary comparisons and the two positive tail tables below
exclude the ruling even though its energy equals that of the query.
-/

@[expose] public noncomputable section
namespace AxiomaticGWTest.GKM.HirzebruchTwoWindow

open AxiomaticGW AxiomaticGW.GKM
open EquivariantCoefficients EquivariantCalibrationReplay
open AxiomaticGW.GKM.HirzebruchTwoWindow (double_mem doublePaired calibration
  allCalibration TailEquations rayValue highValue highValue_zero highValue_specializes)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)}
    {R : ℕ → Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)}
    {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    {C : StableCurveCohomology Coefficient}

/-- At powers three and one, lowering the first three Taylor coefficients
on both positive summands suffices for the two-marked elliptic comparison. -/
theorem reduce_double (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (F : FixedPointClassInput (accepted X) D₁ C)
    (s : StableArity 1 (Fin 2)) (Z : StrataRealization C 1 (Fin 2))
    (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (primary : ∀ b, b = 0 ∨ b = ![1, 0] ∨ b = ![2, 0] → ∀ hb : b ∈ (D₁).bounded 2,
      ∀ i : Fin 2 → Fin 4, F.family.omega 1 _ s b (fun j ↦ (request X).restrictions.col (i j)) =
        f.flatTensor jet b hb 1 Z (fun j ↦ Pi.single (i j) 1))
    (exceptional : ∀ k : Fin 3, ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) ![1, 0] (Pi.single j 1)) =
        paired X k 0 i j)
    (twice : ∀ k : Fin 3, ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) ![2, 0] (Pi.single j 1)) =
        doublePaired k i j)
    (a : Fin 2 → Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D₁ F.inBasis cal ψ I 1 s Finset.univ.toList ![2, 0] ![3, 1] 0 a =
      PacketDescendant.descendant f jet s Z ψ I calibration (by decide)
        ![2, 0] double_mem ![3, 1] a :=
  AxiomaticGW.GKM.HirzebruchTwoWindow.reduce_double f jet F s Z ψ I (by decide)
    cal primary 3 le_rfl (fun k _ ↦ exceptional k) (fun k _ ↦ twice k) _ a (by decide)

/-- The generator-only convention would drop this nonzero entry. -/
theorem exceptional_column :
    calibration 2 ![2, 0] (Pi.single 2 1) 2 = 1/2 ∧
      GeneratorProjection.calibration X 2 ![2, 0] (Pi.single 2 1) 2 = 0 := by
  constructor
  · exact AxiomaticGW.GKM.HirzebruchTwoWindow.calibration_double 1 2 2
  · have h : ∀ d : Fin 2, SmallQuantumGeneratorComparison.generator X d ≠ ![2, 0] := by
      decide +kernel
    simp only [GeneratorProjection.calibration, if_neg (h _), Finset.sum_const_zero,
      LinearMap.zero_apply, Pi.zero_apply]

/-- The character term in the third operator disappears in the ordinary table. -/
theorem character_limit :
    calibration 3 ![2, 0] (Pi.single 2 1) 0 = 1/4 * x * y ∧
    Specializes (calibration 3 ![2, 0] (Pi.single 2 1) 0) 0 := by
  refine ⟨AxiomaticGW.GKM.HirzebruchTwoWindow.calibration_double 2 0 2, ?_⟩
  have h := AxiomaticGW.GKM.HirzebruchTwoWindow.double_specializes 2 0 2
  rw [← AxiomaticGW.GKM.HirzebruchTwoWindow.double_ordinary] at h
  change Specializes (calibration 3 ![2, 0] (Pi.single 2 1) 0) (1/4 * 0 * 0) at h
  simpa only [mul_zero] using h

/-- An imported family with the anticanonical equations works at both
markings without imposing a bound on either cotangent power. -/
theorem reduction_from_primaries (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (F : FixedPointClassInput (accepted X) D₁ C)
    (s : StableArity 1 (Fin 2)) (Z : StrataRealization C 1 (Fin 2))
    (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (primary : ∀ b, b = 0 ∨ b = ![1, 0] ∨ b = ![2, 0] → ∀ hb : b ∈ (D₁).bounded 2,
      ∀ i : Fin 2 → Fin 4, F.family.omega 1 _ s b (fun j ↦ (request X).restrictions.col (i j)) =
        f.flatTensor jet b hb 1 Z (fun j ↦ Pi.single (i j) 1))
    (law : TailEquations cal) (e : cal 1 ![1, 0] = calibration 1 ![1, 0])
    (ee : cal 1 ![2, 0] = calibration 1 ![2, 0])
    (powers : Fin 2 → ℕ) (a : Fin 2 → Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D₁ F.inBasis cal ψ I 1 s Finset.univ.toList ![2, 0] powers 0 a =
      PacketDescendant.descendant f jet s Z ψ I allCalibration (by decide)
        ![2, 0] double_mem powers a :=
  TailEquations.reduce cal law e ee f jet F s Z ψ I (by decide) primary powers a

/-- At the first order beyond the measured table the unit integral
retains a character term, even though its ordinary limit vanishes. -/
theorem fourth_unit :
    rayValue 4 0 = 17*(x+y)/192 ∧ Specializes (rayValue 4 0) 0 := by
  change highValue (Pi.single 0 1) 0 = _ ∧ _
  refine ⟨?_, highValue_specializes 0 0⟩
  rw [highValue_zero, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    mul_one, mul_zero, add_zero]

section GenusTwo

local notation "st" => GenusTwoLocalizationClass.stable 1
open HirzebruchTwoMarkedFanLinear (oriented sum_eq)
open HirzebruchTwoMarkedWeights (weights loopWeight)
open HirzebruchTwoMarkedTails (assembled combine transfer)

/-- Unit insertion, in the order ψ, κ, ordered loop, separating. -/
theorem unit_divisors (d : Fin 4) :
    (∑ r : Bool, oriented r (Pi.single 0 1) d) =
      let b := x * y * (x + y) / (3 * (x - y) ^ 4)
      ![10 * b, -(10 * b), b, 14 * b] d := by
  have hb : loopWeight (Pi.single 0 1) = x * y * (x + y) / (3 * (x - y) ^ 4) := by
    rw [loopWeight, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)]
    field_simp [x_sub_y_ne_zero]
    ring
  rw [sum_eq, weights, hb, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0), zero_sub]

/-- The exceptional insertion adds one to κ beyond the opposite ψ term. -/
theorem exceptional_divisors :
    (∑ r : Bool, oriented r (Pi.single 2 1) 0) +
      (∑ r : Bool, oriented r (Pi.single 2 1) 1) = 1 := by
  rw [sum_eq, sum_eq, weights, Pi.single_eq_same]
  exact add_sub_cancel _ _

/-- The point insertion has no support at either endpoint of the wall. -/
theorem point_divisors (d : Fin 4) :
    (∑ r : Bool, oriented r (Pi.single 3 1) d) = 0 := by
  rw [sum_eq]
  fin_cases d <;> simp +decide [weights, loopWeight]

-- The κ₂ and ψ² columns of the unit fan have opposite signs.
example :
    let w := HirzebruchTwoMarkedFanQuadratic.weights (Pi.single 0 1)
    let s := x^2 + y^2
    w 0 = (7*s + 22*x*y) / (2*(x-y)^4) ∧
    w 3 = -(1155*s + 3230*x*y) / (288*(x-y)^4) := by
  simp only [HirzebruchTwoMarkedFanQuadratic.weights_eq,
    HirzebruchTwoMarkedQuadraticWeights.weights,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0), Matrix.cons_val]
  constructor <;> field_simp [x_sub_y_ne_zero] <;> ring

-- Isolate the E + E terms of the coefficient polynomial. Squaring the
-- translation carries a factorial, while squaring the linear loop does not.
example :
    let z := NovikovSeries.monomial D₁ ![1, 0] (1 : Coefficient)
    let w := HirzebruchTwoMarkedJetQuadratic.entry 1 1
      (fun n ↦ if n = 1 then Matrix.diagonal (fun _ ↦ z) else 0)
      (fun n _ ↦ if n = 2 then z else 0) 0
    w 0 = 1/2 ∧ w 3 = 1 := by
  have zero : (0 : NovikovSeries D₁ Coefficient) ![2, 0] = 0 := rfl
  simp +decide only [HirzebruchTwoMarkedJetQuadratic.entry,
    HirzebruchTwoMarkedContraction.colorSum, HirzebruchTwoMarkedJetQuadratic.twice,
    GenusTwoClassicalQuadratic.profiles, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_four, pow_two, zero,
    Matrix.cons_val, Fin.isValue, ↓reduceIte, Pi.one_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.zero_apply, mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero,
    zero_sub, neg_mul, mul_neg, neg_zero, neg_neg, true_and,
    NovikovSeries.monomial_mul_monomial,
    show (![1, 0] : (X).Curve) + ![1, 0] = ![2, 0] by decide,
    NovikovSeries.coeff_monomial_same, Nat.cast_one]
  rw [AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked.mul_two, NovikovSeries.coeff_monomial_same]
  norm_num

-- With only primitive T₂ and T₃, the mixed pair contributes once to
-- κ₃ and once to κ₁κ₂. Three primitive markings exceed the 2E window.
example :
    let z := NovikovSeries.monomial D₁ ![1, 0] (1 : Coefficient)
    let t := fun n (_ : Fin 4) ↦ if n = 2 ∨ n = 3 then z else 0
    let b := HirzebruchTwoMarkedJetCubic.shift t 0
    b 0 0 1 ![2, 0] = 1 ∧ b 1 1 0 ![2, 0] = 1 ∧ b 3 0 0 ![2, 0] = 0 := by
  have c : HirzebruchTwoMarkedJetCubic.reciprocal 6 =
      NovikovSeries.monomial D₁ 0 (algebraMap ℚ Coefficient (6 : ℚ)⁻¹) := by
    unfold HirzebruchTwoMarkedJetCubic.reciprocal
    rw [Nat.cast_ofNat]
    rfl
  have e : (![1, 0] : (X).Curve) + ![1, 0] = ![2, 0] := by decide
  have f : (![2, 0] : (X).Curve) + ![1, 0] = ![3, 0] := by decide
  have off (v : Coefficient) :
      (NovikovSeries.monomial D₁ ![3, 0] v) ![2, 0] = 0 :=
    NovikovSeries.coeff_monomial_ne D₁ (by decide) _
  simp +decide only [HirzebruchTwoMarkedJetCubic.shift, ↓reduceIte, zero_add,
    show (3 : NovikovSeries D₁ Coefficient) = 2 + 1 by norm_num,
    show (2 : NovikovSeries D₁ Coefficient) = 1 + 1 by norm_num,
    pow_succ, pow_zero, one_mul, add_mul, c, NovikovSeries.monomial_mul_monomial,
    e, f, add_zero, AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked.add_coeff,
    NovikovSeries.coeff_monomial_same, off, and_self]

variable (ψ : PsiClasses C)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve D₁ C)

/-- The primary correction has coefficient minus one on the exceptional
state. It is absent from the reduced integral, but present before testing. -/
theorem first_exceptional_correction (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F ψ I)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S) (z : C.H 2 (Fin 1)) :
    assembled ψ F 1 (Pi.single 2 1) z =
      HirzebruchTwoMarkedReduction.reduced ψ I F G A 1 (Pi.single 2 1) z -
        F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single 2 1) := by
  rw [HirzebruchTwoMarkedTails.first_exceptional, HirzebruchTwoMarkedReduction.reduced,
    show Finset.Ico (1-5) (1-1) = (∅ : Finset ℕ) by decide, Finset.sum_empty, add_zero,
    PsiClasses.monomial, Fin.prod_univ_one, pow_one]

/-- At power six the order-one column has dropped out. The order-six
column has no remaining cotangent factor and must appear exactly once. -/
theorem sixth_power (a : Fin 4 → Coefficient) (z : C.H 2 (Fin 1)) :
    assembled ψ F 6 a z =
      (∑ k ∈ Finset.Ico 1 5, transfer F k a * ψ.monomial 2 _ st (fun _ ↦ 5-k)) +
        transfer F 5 a := by
  have hz := C.eq_zero_of_dimension_lt 2 (Fin 1) st 6 (ψ.monomial 2 _ st (fun _ ↦ 6))
    (by simpa only [Fin.sum_univ_one] using ψ.monomial_degree 2 (Fin 1) st (fun _ ↦ 6))
    (by decide)
  rw [assembled, combine, hz, mul_zero, zero_add]
  change (∑ k ∈ Finset.Ico 1 (5+1), transfer F k a * ψ.monomial 2 _ st (fun _ ↦ 5-k)) = _
  rw [Finset.sum_Ico_succ_top (by decide), Nat.sub_self, PsiClasses.monomial_zero, mul_one]

/-- In the first positive degree the two sections raise the κ coefficient
of the center from eight to ten. The leaf has a surviving ψ term instead. -/
theorem linear_flags {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (hk : ψ.kappa U 2 _ st 0 = 3) :
    HirzebruchTwoMarkedKappa.centerLayer U ψ 1 = 10 * ψ.kappa U 2 _ st 1 ∧
    HirzebruchTwoMarkedKappa.leafLayer U ψ 1 = ψ.kappa U 2 _ st 1 + 4 * ψ.psi 2 _ st 0 := by
  simp only [HirzebruchTwoMarkedKappa.centerLayer, HirzebruchTwoMarkedKappa.leafLayer,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hk, pow_zero, pow_one, one_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  constructor <;> ring

/-- This column depends on the full marked sum. Its zero primary
integral cannot determine the signed fundamental component. -/
theorem exceptional_scalar (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F ψ I) (D : ConnectedDegreeZero C) :
    D.scalar 2 _ st (HirzebruchTwoMarkedComparison.fan G (Pi.single 2 1)) =
      -3 * (x + y) := by
  rw [HirzebruchTwoMarkedComparison.scalar_fan G D,
    Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2), Pi.single_eq_same, neg_zero,
    zero_sub, mul_one, neg_mul]

end GenusTwo

end AxiomaticGWTest.GKM.HirzebruchTwoWindow
