/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst

/-! # Second and third elliptic descendants at twice the exceptional curve on F₁

On the one-marked elliptic space, the two surviving ancestor powers are
one and zero. Each multiplies a tail sum over both positive placements
of the degree. The main components have degree zero and E respectively,
so only the generator projection of the packet enters the answer.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusOnePsi (stableArity)
open SmallQuantumGeneratorComparison (generator)
open EllipticCoverStabilization (normal normal_add)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

private theorem gen : generator X 0 = ε := by decide +kernel

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M}
    {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)

/-- Sum the two possible positive tail placements with a specified operator.
The coefficient indexed by `k` consumes `k+1` powers at the original marking. -/
def transferWith (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))
    (a : Fin 4 → Coefficient) (k : ℕ) : C.H 1 (Fin 1) :=
  f.flatTensor jet 0 zero_mem 1 Z (fun _ ↦ cal (k+1) β a) +
    f.flatTensor jet ε exceptional_mem 1 Z (fun _ ↦ cal (k+1) ε a)

/-- The native table through order three supplies both placements. -/
def transfer (a : Fin 4 → Coefficient) (k : ℕ) : C.H 1 (Fin 1) :=
  transferWith f jet Z calibration a k

/-- The lower Taylor order carries the ancestor cotangent. The index ranges
over precisely the extra powers supported by the three archived tail orders. -/
def higherClass (a : Fin 4 → Coefficient) (m : Fin 2) : C.H 1 (Fin 1) :=
  transfer f jet Z a m.val * ψ.psi 1 (Fin 1) stableArity 0 +
    transfer f jet Z a (m.val + 1)

/-- At power `m+2` only ancestor degrees one and zero survive. This
reduction works for any two-point operator on the full exceptional ray. -/
theorem integrate_transfer (I : StableCurveIntegration C)
    (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))
    (a : Fin 4 → Coefficient) (m : ℕ) :
    I.integrate 1 (Fin 1) stableArity
      (transferWith f jet Z cal a m * ψ.psi 1 (Fin 1) stableArity 0 +
        transferWith f jet Z cal a (m+1)) =
      PacketDescendant.descendant f jet stableArity Z ψ I cal (by decide)
        β double_mem (fun _ ↦ m + 2) (fun _ ↦ a) := by
  let A (b : SurfaceTarget.Curve X) (d : Fin 1 → ℕ) (v : Fin 1 → Fin 4 → Coefficient) :=
    if hb : b ∈ (D₁).bounded 2 then
      PacketDescendant.ancestor f jet stableArity Z ψ I b hb d v else 0
  let run (k n : ℕ) := CurveClassCohFT.transferPower D₁ cal 0 A k β
    (fun _ ↦ n) (fun _ ↦ a)
  have step (k n : ℕ) : run (k+1) n = run k (n+1) +
      I.integrate 1 (Fin 1) stableArity
        (transferWith f jet Z cal a k * ψ.psi 1 (Fin 1) stableArity 0 ^ n) := by
    have upd {W : Type} (x y : W) : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
    let tail (p : SurfaceTarget.Curve X × SurfaceTarget.Curve X) :=
      A p.1 (fun _ ↦ n) (fun _ ↦ cal (k+1) p.2 a)
    have ht : (∑ p : ↥((D₁).positiveTailSplittings β), tail p.val) =
        tail (0, β) + tail (ε, ε) := by
      rw [Finset.sum_coe_sort, double_positive, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [run, CurveClassCohFT.transferPower, upd]
    change _ + ∑ p : ↥((D₁).positiveTailSplittings β), tail p.val = _
    rw [ht]
    simp only [tail, A, dif_pos zero_mem, dif_pos exceptional_mem, transferWith, add_mul, map_add,
      GiventalNovikovFrame.Certified.flatTensor_apply, PacketDescendant.ancestor,
      PsiClasses.monomial, Fin.prod_univ_one]
  have high (n : ℕ) (hn : 1 < n) : ψ.psi 1 (Fin 1) stableArity 0 ^ n = 0 :=
    StableBridgeLocalization.psi_pow_zero ψ stableArity 0 n hn
  have vanish (k n : ℕ) (hn : 1 < n) : run k n = 0 := by
    induction k generalizing n with
    | zero =>
      simp only [run, CurveClassCohFT.transferPower, A, dif_pos double_mem,
        PacketDescendant.ancestor, PsiClasses.monomial, Fin.prod_univ_one, high n hn,
        mul_zero, map_zero]
    | succ k ih =>
      rw [step, ih _ (Nat.lt_succ_of_lt hn), high n hn, mul_zero, map_zero, add_zero]
  simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
    Finset.toList_singleton, CurveClassCohFT.reduceWith]
  change _ = run (m + 2) 0
  rw [step, step, vanish m 2 (by decide), zero_add, pow_one, pow_zero, mul_one,
    map_add]

/-- Evaluation of the packet recursion at power two or three. The primary
coefficient at 2E is killed by dimension before any use of a trace formula. -/
theorem integrate_higher (I : StableCurveIntegration C) (a : Fin 4 → Coefficient) (m : Fin 2) :
    I.integrate 1 (Fin 1) stableArity (higherClass f jet Z ψ a m) =
      PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
        β double_mem (fun _ ↦ m.val + 2) (fun _ ↦ a) :=
  integrate_transfer f jet Z ψ I calibration a m.val

private theorem exceptional_column (j : Fin 4) :
    (∑ i, PrimitiveElliptic.moving X 0 ((request X).restrictions.col j) i) =
      (Pi.single j 1 : Fin 4 → Coefficient) 2 := by
  have h := PrimitiveElliptic.moving_sum X 0 ((request X).restrictions.col j) 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h, Fin.sum_univ_three]
  let b := (request X).restrictions.col j
  change -1 / (x-y)^3 * (b 3 - b 1) * ((x-y)*y + x*(y-x)) + 0 * _ * _ + 0 * _ * _ = _
  rw [zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  have hd : b 3 - b 1 = (Pi.single j 1 : Fin 4 → Coefficient) 2 * (x-y) := by
    fin_cases j
    · change (1 : Coefficient) - 1 = 0 * (x-y)
      rw [sub_self, zero_mul]
    · change (0 : Coefficient) - 0 = 0 * (x-y)
      rw [sub_self, zero_mul]
    · change x-y = 1 * (x-y)
      rw [one_mul]
    · change (0 : Coefficient) - 0 = 0 * (x-y)
      rw [sub_self, zero_mul]
  rw [hd]
  field_simp [x_sub_y_ne_zero]
  ring

variable {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (N : NonseparatingPushforward C I) (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)

include native J in
/-- The elliptic primary coefficient at E extracts precisely the exceptional
coordinate of the flat state. -/
theorem exceptional_primary (a : Fin 4 → Coefficient) :
    f.flatTensor jet ε exceptional_mem 1 Z (fun _ ↦ a) = a 2 • (1 : C.H 1 (Fin 1)) := by
  let L := (f.flatTensor jet ε exceptional_mem 1 Z).toLinearMap 0 0
  have eval (v : Fin 4 → Coefficient) :
      L v = f.flatTensor jet ε exceptional_mem 1 Z (fun _ ↦ v) := by
    unfold L
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  have hl : L = (LinearMap.proj 2).smulRight (1 : C.H 1 (Fin 1)) := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro j
    have hb : generator X 0 ∈ (D₁).bounded 2 := gen.symm ▸ exceptional_mem
    have hv := GeneratorProjection.elliptic_primary_flat X 0 hb f jet native Z ψ U N J j
    rw [PrimitiveElliptic.calibrated_class 0 U N ψ _ J.divisors.1 J.divisors.2,
      exceptional_column] at hv
    rw [Pi.basisFun_apply, eval, f.flatTensor_apply]
    simpa only [gen, LinearMap.smulRight_apply, LinearMap.proj_apply] using hv
  rw [← eval, hl, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem exceptional_tail (a : Fin 4 → Coefficient) (k : Fin 3) :
    calibration (k.val + 1) ε a 2 =
      ![-a 2, -a 0, (x+y)*a 0 + 2*x*y*a 2] k := by
  have hm : calibration (k.val + 1) ε = (SemisimpleCalibration.raised X k 0).mulVecLin := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply, ← gen, calibration_generator,
      GeneratorProjection.calibration_column, mulVecLin_apply, mulVec_single_one]
    exact PrimitiveEllipticAllPowers.column_native X 0 k j
  have hη : (tables X).inverseMetric 2 = Pi.single 2 (-1) := by
    rw [CalibrationSewing.metric_eq]
    funext i
    fin_cases i <;> rfl
  rw [hm, mulVecLin_apply, SemisimpleCalibration.raised, ← mulVec_mulVec,
    Matrix.mulVec, hη, single_dotProduct, neg_one_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]
  fin_cases k <;>
    simp +decide [paired, EquivariantCalibrationData.OneBlowup.paired,
      EquivariantCalibrationData.OneBlowup.poly, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- Restriction of the transferred input at the endpoint with transverse
weight t. The first operator vanishes and the other two use the original
exceptional and unit coordinates. -/
private def endpoint (a : Fin 4 → Coefficient) (w t : Coefficient) : Fin 3 → Coefficient :=
  ![0, t*a 2/2, t*(3*a 0 + w*a 2)/4]

private theorem double_restriction (a : Fin 4 → Coefficient) (k : Fin 3) :
    (request X).restrictions *ᵥ calibration (k.val+1) β a =
      ![0, endpoint a x y k, 0, endpoint a y x k] := by
  rw [calibration, if_pos rfl, dif_pos k.isLt, mulVecLin_apply]
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases k <;> fin_cases i <;>
    simp +decide [endpoint, request, SurfaceFrames.OneBlowup.request,
      CalibrationSewingData.OneBlowup.doubleRaised, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

include native J

/-- Each tail order has a degree-zero graph with its Hodge correction and
a fundamental trace on the exceptional main component. -/
private theorem transfer_eq (a : Fin 4 → Coefficient) (k : Fin 3) :
    transfer f jet Z a k.val = normal ψ
      (![ -a 2, -a 0 + (x+y)*a 2/2, 7*(x+y)*a 0/4 + 5*x*y*a 2/2] k)
      (![0, -a 2/2, -3*a 0/4 - (x+y)*a 2/4] k) := by
  have hb : generator X 0 ∈ (D₁).bounded 2 := gen.symm ▸ exceptional_mem
  rw [transfer, transferWith, exceptional_primary f jet native Z ψ U N J, exceptional_tail,
    f.flatTensor_apply, GeneratorProjection.elliptic_zero X 0 hb f jet native Z ψ U N J,
    EllipticClassicalDiagonal.classValue_diagonal X U N ψ _ _ J.divisors.1 J.divisors.2,
    double_restriction, sub_eq_add_neg, ← neg_smul, add_right_comm, ← add_smul,
    ← normal, Fin.sum_univ_four, Fin.sum_univ_four]
  let l := endpoint a x y k
  let r := endpoint a y x k
  change normal ψ ((0 + l + 0 + r) + _) (-(0 * _ + l * (x / ((x-y)*y)) +
    0 * _ + r * (y / (x*(y-x))))) = _
  rw [zero_add, add_zero, zero_mul, zero_add, zero_mul, add_zero]
  apply congrArg₂ (normal ψ) <;> fin_cases k <;>
    simp +decide [l, r, endpoint, Matrix.cons_val_two] <;>
    field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring

omit native J in
/-- A single ancestor cotangent kills the cotangent part of a normal class. -/
theorem normal_mul_psi (c d : Coefficient) :
    normal ψ c d * ψ.psi 1 (Fin 1) stableArity 0 = normal ψ 0 c := by
  have hz := StableBridgeLocalization.psi_pow_zero ψ stableArity 0 2 (by decide)
  rw [pow_two] at hz
  rw [normal, normal, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hz,
    smul_zero, zero_smul, zero_add, add_zero]

/-- The second descendant has a nonzero cotangent coefficient on the
exceptional state even though its first descendant integrates to zero. -/
theorem second_class (a : Fin 4 → Coefficient) :
    higherClass f jet Z ψ a 0 =
      normal ψ (-a 0 + (x+y)*a 2/2) (-3*a 2/2) := by
  change transfer f jet Z a (0 : Fin 3).val * ψ.psi 1 (Fin 1) stableArity 0 +
    transfer f jet Z a (1 : Fin 3).val = _
  rw [transfer_eq f jet native Z ψ U N J, transfer_eq f jet native Z ψ U N J,
    normal_mul_psi, normal_add, zero_add]
  apply congrArg (normal ψ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The third descendant uses the raised third-order operator at 2E,
including both character-dependent entries. -/
theorem third_class (a : Fin 4 → Coefficient) :
    higherClass f jet Z ψ a 1 =
      normal ψ (7*(x+y)*a 0/4 + 5*x*y*a 2/2) (-7*a 0/4 + (x+y)*a 2/4) := by
  change transfer f jet Z a (1 : Fin 3).val * ψ.psi 1 (Fin 1) stableArity 0 +
    transfer f jet Z a (2 : Fin 3).val = _
  rw [transfer_eq f jet native Z ψ U N J, transfer_eq f jet native Z ψ U N J,
    normal_mul_psi, normal_add, zero_add]
  apply congrArg (normal ψ _)
  change (-a 0 + (x+y)*a 2/2) + (-3*a 0/4 - (x+y)*a 2/4) = _
  ring

/-- The coefficient of the exceptional state in the integrated power-two packet. -/
theorem second_descendant (a : Fin 4 → Coefficient) :
    PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
      β double_mem (fun _ ↦ 2) (fun _ ↦ a) = -a 2/16 := by
  refine (integrate_higher f jet Z ψ I a 0).symm.trans ?_
  rw [second_class f jet native Z ψ U N J,
    EllipticCoverStabilization.integrate_normal ψ J.integrate_psi]
  ring

/-- The unit and exceptional coordinates both enter the third packet descendant. -/
theorem third_descendant (a : Fin 4 → Coefficient) :
    PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
      β double_mem (fun _ ↦ 3) (fun _ ↦ a) = (-7*a 0 + (x+y)*a 2)/96 := by
  refine (integrate_higher f jet Z ψ I a 1).symm.trans ?_
  rw [third_class f jet native Z ψ U N J,
    EllipticCoverStabilization.integrate_normal ψ J.integrate_psi]
  ring

end AxiomaticGW.GKM.HirzebruchTwoWindow
