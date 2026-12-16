/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorEllipticComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoElliptic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTails

/-! # First elliptic descendant at twice the exceptional curve on F₁

The ancestor times the cotangent vanishes by the trace identity. Of the two
positive tail placements, only the split with an exceptional component on
each side survives. Its class has degree zero and can be detected before
integration even though the integrated descendant vanishes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusOnePsi (stableArity)
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

private theorem gen : generator X 0 = ε := by decide +kernel

/-- With the tail on the second factor, both positive summands remain. -/
theorem double_positive :
    (D₁).positiveTailSplittings β = {(0, β), (ε, ε)} := by
  classical
  simp only [EffectiveCurveMonoid.positiveTailSplittings, double_splittings,
    Finset.filter_insert, Finset.filter_singleton, show β ≠ 0 by decide,
    show ε ≠ 0 by decide, ne_eq, not_true_eq_false, not_false_eq_true,
    if_false, if_true, Finset.insert_empty]

/-- The order-one operator in class 2E is zero after raising the attaching index. -/
theorem first_double_tail : calibration 1 β = 0 := by
  apply (Pi.basisFun Coefficient (Fin 4)).ext
  intro j
  funext i
  rw [Pi.basisFun_apply, show 1 = (0 : Fin 3).val + 1 from rfl,
    calibration_double, ← double_raise, double_entries.1, Matrix.mul_zero]
  rfl

/-- The paired exceptional primary has one nonzero entry. Raising its node
introduces the self-intersection sign of the exceptional basis vector. -/
theorem first_exceptional_tail (a : Fin 4 → Coefficient) :
    calibration 1 ε a = (-a 2) • Pi.single 2 1 := by
  have hm : calibration 1 ε = (SemisimpleCalibration.raised X 0 0).mulVecLin := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply, ← gen, calibration_generator,
      GeneratorProjection.calibration_column X 0, mulVecLin_apply, mulVec_single_one]
    exact PrimitiveEllipticAllPowers.column_native X 0 0 j
  have hr : paired X 0 0 = Matrix.single 2 2 1 := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hη : (tables X).inverseMetric.col 2 = Pi.single 2 (-1) := by
    rw [CalibrationSewing.metric_eq]
    funext i
    fin_cases i <;> rfl
  rw [hm, mulVecLin_apply, SemisimpleCalibration.raised, hr, ← mulVec_mulVec,
    single_mulVec, one_mul]
  change (tables X).inverseMetric *ᵥ Pi.single 2 (a 2) = _
  rw [mulVec_single, hη]
  funext i
  simp only [Pi.smul_apply, Pi.single_apply, op_smul_eq_mul, smul_eq_mul,
    ite_mul, mul_ite, neg_one_mul, zero_mul, mul_zero, mul_one]

private theorem exceptional_trace :
    (∑ i, PrimitiveElliptic.moving X 0 ((request X).restrictions.col 2) i) = 1 := by
  have h := PrimitiveElliptic.moving_sum X 0 ((request X).restrictions.col 2) 1
  simp only [Pi.one_apply, mul_one] at h
  rw [h, Fin.sum_univ_three]
  change -1 / (x-y)^3 * (x-y) * ((x-y)*y + x*(y-x)) + 0 * _ * _ + 0 * _ * _ = _
  rw [zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  field_simp [x_sub_y_ne_zero]
  ring

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M}
    {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)

/-- Transfer of one power on the single marking. The class includes the
two positive splittings prior to any cancellation of their coefficients. -/
def firstClass (a : Fin 4 → Coefficient) : C.H 1 (Fin 1) :=
  f.flatTensor jet β double_mem 1 Z (fun _ ↦ a) * ψ.psi 1 (Fin 1) stableArity 0 +
    (f.flatTensor jet 0 zero_mem 1 Z (fun _ ↦ calibration 1 β a) +
      f.flatTensor jet ε exceptional_mem 1 Z (fun _ ↦ calibration 1 ε a))

/-- The class integrates to the one-marked packet recursion with its actual
energy-two calibration and both positive tail placements. -/
theorem integrate_first (I : StableCurveIntegration C) (a : Fin 4 → Coefficient) :
    I.integrate 1 (Fin 1) stableArity (firstClass f jet Z ψ a) =
      PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
        β double_mem 1 (fun _ ↦ a) := by
  have upd {W : Type} (x y : W) : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  let tail (p : SurfaceTarget.Curve X × SurfaceTarget.Curve X) :=
    if h : p.1 ∈ (D₁).bounded 2 then
      PacketDescendant.ancestor f jet stableArity Z ψ I p.1 h 0
        (fun _ ↦ calibration 1 p.2 a) else 0
  have ht : (∑ p : ↥((D₁).positiveTailSplittings β), tail p.val) =
      tail (0, β) + tail (ε, ε) := by
    rw [Finset.sum_coe_sort, double_positive, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
    Finset.toList_singleton, CurveClassCohFT.reduceWith, CurveClassCohFT.transferPower,
    Pi.zero_def, upd, dif_pos double_mem]
  change _ = _ + ∑ p : ↥((D₁).positiveTailSplittings β), tail p.val
  rw [ht]
  simp only [tail, dif_pos zero_mem, dif_pos exceptional_mem, firstClass, map_add,
    GiventalNovikovFrame.Certified.flatTensor_apply, PacketDescendant.ancestor,
    PsiClasses.monomial, Fin.prod_univ_one, Pi.zero_apply, pow_zero, zero_add, pow_one, mul_one]

variable {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (N : NonseparatingPushforward C I) (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)
    (trace : ∀ j, doubleTrace P j = 0)

include native J in
private theorem exceptional_unit :
    f.flatTensor jet ε exceptional_mem 1 Z (fun _ ↦ Pi.single 2 1) = 1 := by
  have hb : generator X 0 ∈ (D₁).bounded 2 := gen.symm ▸ exceptional_mem
  have hv := GeneratorProjection.elliptic_primary_flat X 0 hb f jet native Z ψ U N J 2
  rw [PrimitiveElliptic.calibrated_class 0 U N ψ _ J.divisors.1 J.divisors.2,
    exceptional_trace, one_smul] at hv
  rw [f.flatTensor_apply]
  simpa only [gen] using hv

include native J trace

/-- The exceptional-exceptional splitting yields the negative exceptional
coordinate times the fundamental class. Only the trace at 2E is needed. -/
theorem first_class (a : Fin 4 → Coefficient) :
    firstClass f jet Z ψ a = (-a 2) • (1 : C.H 1 (Fin 1)) := by
  have hz := StableBridgeLocalization.psi_pow_zero ψ stableArity 0 2 (by decide)
  rw [pow_two] at hz
  rw [firstClass, double_primary f jet Z ψ U N J, first_double_tail, first_exceptional_tail]
  simp only [trace, mul_zero, Finset.sum_const_zero, EllipticCoverStabilization.normal,
    zero_smul, zero_add, smul_mul_assoc, hz, smul_zero, LinearMap.zero_apply, ← Pi.zero_def,
    MultilinearMap.map_zero]
  rw [MultilinearMap.map_smul_univ _ (fun _ ↦ -a 2) (fun _ ↦ Pi.single 2 1),
    Fin.prod_univ_one, exceptional_unit f jet native Z ψ U N J]

/-- Unlike the class itself, the corresponding scalar vanishes on every
flat state by the dimension of the one-marked elliptic space. -/
theorem first_descendant (a : Fin 4 → Coefficient) :
    PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
      β double_mem 1 (fun _ ↦ a) = 0 := by
  rw [← integrate_first, first_class f jet native Z ψ U N J trace, map_smul,
    I.integrate_of_degree_ne 1 _ stableArity 0 1 SetLike.GradedOne.one_mem (by decide), smul_zero]

end AxiomaticGW.GKM.HirzebruchTwoWindow
