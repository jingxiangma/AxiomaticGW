/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceWeights
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassDetection

/-! # Two-point divisor tests at the double exceptional curve

For a single cotangent, either marking gives the same matrix expression.
In the residual projection only the exceptional wall contributes. Its
second-order linear loop cancels the product of the first-order linear
loop with either first-order marking. This proves vanishing independently
of the diagonal of the second-order loop.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalNovikovGraphAction GiventalNovikovEdge
open GiventalEllipticTwoFrame TautologicalStratum
open EllipticPairClassDetection GeneratorProjection

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "V" => NovikovSeries D₁ Coefficient
local notation "M" => Matrix (Fin 4) (Fin 4) V
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

variable {g h u : Fin 4 → V} {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → V}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : Native X 0 g h P R) (hOff : DoubleOffDiagonal R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    (L : EllipticPairVolumes.Geometry U F N ψ) (Z : StrataRealization C 1 (Fin 2))
    (D : EllipticPairClassicalComparison.Realization U F N ψ Z) (j l : Fin 4)

private theorem map_packet {Y : Type*} [AddCommMonoid Y] [Module Coefficient Y]
    (test : C.H 1 (Fin 2) →ₗ[Coefficient] Y)
    (cut : ∀ n > 1, ∀ z ∈ (C.H 1 (Fin 2)).degree n, test z = 0) :
    test (f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1]) =
    ∑ v ∈ boundedStrata (Fin 2) 1 1,
      PairWeights.weight jet j l P v • test (Z.map (StrataModule.basis v)) := by
  letI : Algebra ℚ (Coefficients D₁ Coefficient 2) := rationalAlgebra D₁ Coefficient 2
  have hs : (fun s ↦ P *ᵥ (fun i ↦ NovikovSeries.C D₁
      ((![Pi.single j 1, Pi.single l 1] : Fin 2 → Fin 4 → Coefficient) s i))) =
      ![P.col j, P.col l] := by
    have he (b : Fin 4) :
        (fun i ↦ NovikovSeries.C D₁ ((Pi.single b 1 : Fin 4 → Coefficient) i)) =
          Pi.single b (1 : V) := by
      funext i
      simp only [Pi.single_apply, apply_ite (NovikovSeries.C D₁), map_one, map_zero]
    funext s
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) s with rfl | rfl <;>
      simp only [cons_val_zero, cons_val_one, he, mulVec_single_one]
  rw [f.flatTensor_apply, GiventalNovikovFrame.Certified.surfaceClass, hs,
    GiventalNovikovGraphAction.graphClass,
    GiventalBoundaryPrecision.map_sum_at _ (by decide : 1 ≤ 2) _ Z _ test cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2))
      from Subsingleton.elim _ _]
  rfl

include L D in
/-- A single cotangent leaves exactly the four divisor and loop weights. -/
theorem pair_divisor (s : Fin 2) :
    I.integrate 1 _ stable (f.flatTensor jet β double_mem 1 Z
      ![Pi.single j 1, Pi.single l 1] * ψ.psi 1 _ stable s) = pairDivisor P R j l := by
  let test := (I.integrate 1 _ stable).comp (LinearMap.mulRight Coefficient (ψ.psi 1 _ stable s))
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      test z = 0 := by
    exact I.integrate_of_degree_ne 1 _ stable (n + 1) _
      (SetLike.mul_mem_graded hz (ψ.psi_degree 1 _ stable s))
      (by rw [show StableArity.dimension 1 (Fin 2) = 2 by decide]; omega)
  have hz : test (Z.map (StrataModule.basis (fundamental 1 _ stable))) = 0 := by
    apply I.integrate_of_degree_ne 1 _ stable _ _
      (SetLike.mul_mem_graded (Z.map_basis_degree _) (ψ.psi_degree 1 _ stable s))
    rw [fundamental_codimension]
    decide
  change test (f.flatTensor jet β double_mem 1 Z _) = _
  rw [map_packet f jet Z j l test cut, sum_frame, hz, smul_zero, zero_add]
  simp only [test, LinearMap.comp_apply, LinearMap.mulRight_apply, D.kappa, D.cotangent,
    D.loop, D.separating, EllipticPairDivisorGeometry.kappa_mul_psi U F N ψ L,
    EllipticPairClassicalComparison.pair L, EllipticPairClassicalComparison.ordered_loop L,
    EllipticPairDivisorGeometry.tail_mul_psi F ψ, smul_eq_mul, mul_zero, add_zero, mul_one]
  exact PairWeights.divisor_sum jet j l

include native

private theorem linear_zero (i k : Fin 4) (hik : i ≠ k) : R 1 i k 0 = 0 := by
  have hr := congrFun (congrFun native.linear i) k
  simp only [Matrix.map_apply] at hr
  rw [← fst_extract X Coefficient 0 (R 1 i k), hr, TrivSqZeroExt.fst_map,
    PrimitiveElliptic.linear_constant, diagonal_apply_ne _ hik]

private theorem linear_exceptional (i k : Fin 4) (hik : i ≠ k) :
    R 1 i k ε =
      if i = 1 ∧ k = 3 then y/(x-y)^3 else if i = 3 ∧ k = 1 then -x/(x-y)^3 else 0 := by
  have hr := congrFun (congrFun native.linear i) k
  simp only [Matrix.map_apply] at hr
  rw [← show SmallQuantumGeneratorComparison.generator X 0 = ε by decide +kernel,
    ← snd_extract X Coefficient 0 (R 1 i k), hr, TrivSqZeroExt.snd_map, LinearMap.proj_apply,
    PrimitiveBlowupPacket.loop_snd, if_neg hik, exceptional_moving]
  by_cases h₁ : i = 1 ∧ k = 3
  · rw [if_pos h₁]
    obtain ⟨rfl, rfl⟩ := h₁
    change -(-y/(x-y)^2 * (1 - 0)) / ((x - y) / ((1 : ℕ) : Coefficient)) = _
    rw [Nat.cast_one, div_one, sub_zero, mul_one]
    field_simp [x_sub_y_ne_zero]
  rw [if_neg h₁]
  by_cases h₃ : i = 3 ∧ k = 1
  · rw [if_pos h₃]
    obtain ⟨rfl, rfl⟩ := h₃
    change -(x/(x-y)^2 * (0 - 1)) / ((y - x) / ((1 : ℕ) : Coefficient)) = _
    rw [Nat.cast_one, div_one, ← neg_sub x y, zero_sub, mul_neg_one, neg_neg]
    field_simp [x_sub_y_ne_zero]
  rw [if_neg h₃]
  fin_cases i <;> fin_cases k <;>
    simp +decide [cons_val_two, cons_val_three] at hik h₁ h₃ ⊢

private theorem difference_zero (b : Fin 4) :
    (P 1 b - P 3 b) 0 = if b = 2 then y-x else 0 := by
  change P 1 b 0 - P 3 b 0 = _
  rw [column_zero native, column_zero native]
  fin_cases b <;> simp +decide [SurfaceFrames.OneBlowup.request, cons_val_two, cons_val_three]

private theorem difference_exceptional (b : Fin 4) :
    (P 1 b - P 3 b) ε = if b = 2 then -y/(x-y)-x/(x-y) else 0 := by
  change P 1 b ε - P 3 b ε = _
  rw [column_exceptional native, column_exceptional native]
  split
  · rfl
  · rw [sub_zero]

include hOff

private theorem off_wall (i k : Fin 4) (h₁ : (i, k) ≠ (1, 3)) (h₃ : (i, k) ≠ (3, 1)) :
    triple (R 1 i k) (P i j - P k j) (P i l - P k l) = 0 := by
  by_cases hik : i = k
  · subst k
    simp only [triple, sub_self, show ∀ b, (0 : V) b = 0 from fun _ ↦ rfl,
      mul_zero, zero_add]
  · simp only [ne_eq, Prod.mk.injEq] at h₁ h₃
    simp only [triple, linear_zero native i k hik, linear_exceptional native i k hik,
      hOff i k hik, if_neg h₁, if_neg h₃, zero_mul, zero_add]

/-- The nonzero off-diagonal terms occur on one wall. Their total at 2E
includes two products with a moving column and has no residual divisor. -/
theorem pair_tail_zero :
    (∑ i, ∑ k, triple (R 1 i k) (P i j - P k j) (P i l - P k l)) = 0 := by
  simp (disch := decide) only [Fin.sum_univ_four, off_wall native hOff, zero_add, add_zero]
  have rev (b : Fin 4) (v : (X).Curve) : (P 3 b - P 1 b) v = -(P 1 b - P 3 b) v := by
    rw [← neg_sub]
    rfl
  simp +decide only [triple, linear_zero native 1 3 (by decide),
    linear_zero native 3 1 (by decide), linear_exceptional native 1 3 (by decide),
    linear_exceptional native 3 1 (by decide), hOff 1 3 (by decide), hOff 3 1 (by decide),
    zero_mul, zero_add, ↓reduceIte, rev, difference_zero native, difference_exceptional native]
  by_cases hj : j = 2 <;> by_cases hl : l = 2 <;>
    simp only [hj, hl, ↓reduceIte, neg_zero, zero_mul, mul_zero, add_zero]
  field_simp [x_sub_y_ne_zero]
  ring

include L D in
/-- The actual residual projection of the two-marked class vanishes.
The test discards the unit, the Hodge line and all top classes. -/
theorem pair_residual :
    residual N (f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1]) = 0 := by
  have cut (n : ℕ) (hn : 1 < n) (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree n) :
      residual N z = 0 := by
    rcases eq_or_lt_of_le (show 2 ≤ n from hn) with rfl | he
    · exact residual_top N z hz
    · rw [C.eq_zero_of_dimension_lt 1 _ stable n z hz he, map_zero]
  have loop : residual N (N.push 0 _ stable 1) = 0 := by
    have hL := residual_hodge N
    rw [EllipticPairVolumes.ellipticBoundary, map_smul] at hL
    exact (smul_eq_zero.mp hL).resolve_left (by norm_num)
  have ht : residual N (Z.map (StrataModule.basis tail)) =
      residual N (EllipticPairHodge.attach F ψ 0 0 1) := by
    rw [D.separating]
    simp only [EllipticPairHodge.attach, EllipticPairStabilization.rationalTail_eq,
      and_self, if_true]
    rfl
  rw [map_packet f jet Z j l (residual N) cut, sum_frame]
  simp only [D.fundamental, D.kappa, D.cotangent, D.loop, residual_one, residual_kappa L,
    residual_psi L, loop, ht, smul_zero, zero_add, add_zero, ← add_smul, ← add_assoc]
  rw [PairWeights.tail_sum, pair_tail_zero native hOff, zero_smul]

end AxiomaticGW.GKM.HirzebruchTwoWindow
