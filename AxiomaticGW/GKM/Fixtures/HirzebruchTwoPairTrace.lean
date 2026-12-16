/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoElliptic
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibration
public import AxiomaticGW.GKM.GiventalTopSewing
public import AxiomaticGW.GKM.EllipticPairStabilization

/-! # Two-marked elliptic trace at twice the exceptional curve

The three ordered splittings of the moving columns all matter in the
fundamental coefficient. The two exterior terms combine with the middle
exceptional-exceptional term to leave the product of the exceptional
coordinates. The same trace is obtained by sewing an ordered handle.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveBlowupPacket GeneratorProjection
open GiventalNovikovGraphAction GiventalNovikovEdge
open EllipticPairStabilization (stable)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)

/-- Entries in the submitted change of frame at the double exceptional curve. -/
def DoubleColumns (P : M) : Prop :=
  ∀ i j, P i j β = if j = 2 then ![0, x*y/(x-y)^3, 0, -(x*y/(x-y)^3)] i else 0

/-- The full three-term coefficient of the two marked columns. -/
def pairTrace (P : M) (j l : Fin 4) : Coefficient :=
  ∑ i, (P i j 0 * P i l β + P i j ε * P i l ε + P i j β * P i l 0)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : Native X 0 g h P R) (hdouble : DoubleColumns P)

/-- Only the two fixed points on the exceptional curve move at first order. -/
theorem exceptional_moving (a : Fin 4 → Coefficient) (i : Fin 4) :
    PrimitiveElliptic.moving X 0 a i =
      ![0, -y/(x-y)^2, 0, x/(x-y)^2] i * (a 3 - a 1) := by
  rw [PrimitiveElliptic.moving, FirstOrderFixedPoints.changeOfBasis, Fin.sum_univ_three]
  change -1 / (x-y)^3 * (a 3 - a 1) *
    ((if i = 1 then (request X).euler i else 0) + (if i = 3 then (request X).euler i else 0)) +
      0 * _ * _ + 0 * _ * _ = _
  rw [zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  fin_cases i <;> simp +decide [request, SurfaceFrames.OneBlowup.request,
    cons_val_two, cons_val_three] <;> field_simp [x_sub_y_ne_zero]
  ring

include native in
/-- Classical restriction in the submitted frame. -/
theorem column_zero (i j : Fin 4) :
    P i j 0 = SurfaceFrames.OneBlowup.request.restrictions i j := by
  have hp := congrFun (congrFun native.basis i) j
  rw [← fst_extract X Coefficient 0 (P i j)]
  simp only [Matrix.map_apply] at hp
  rw [hp, TrivSqZeroExt.fst_map, forward_fst]
  rfl

include native in
/-- In the flat basis only the exceptional state moves at the first power. -/
theorem column_exceptional (i j : Fin 4) :
    P i j ε = if j = 2 then ![0, -y/(x-y), 0, x/(x-y)] i else 0 := by
  have hp := congrFun (congrFun native.basis i) j
  simp only [Matrix.map_apply] at hp
  rw [← show SmallQuantumGeneratorComparison.generator X 0 = ε by decide +kernel,
    ← snd_extract X Coefficient 0 (P i j), hp, TrivSqZeroExt.snd_map, LinearMap.proj_apply,
    forward_snd, exceptional_moving]
  have ha : (request X).restrictions 3 j - (request X).restrictions 1 j =
      if j = 2 then x-y else 0 := by
    fin_cases j <;> simp +decide [request, SurfaceFrames.OneBlowup.request,
      cons_val_two, cons_val_three]
  rw [col_apply, col_apply, ha]
  split
  · fin_cases i <;> simp +decide [cons_val_two, cons_val_three] <;> field_simp [x_sub_y_ne_zero]
  · rw [mul_zero]

include native hdouble in
/-- The mixed product of the two exceptional terms cancels the pole from
the two exterior terms, giving one at the exceptional pair and zero elsewhere. -/
theorem pairTrace_eq (j l : Fin 4) :
    pairTrace P j l = if j = 2 ∧ l = 2 then 1 else 0 := by
  unfold DoubleColumns at hdouble
  simp only [pairTrace, Fin.sum_univ_four, hdouble, column_exceptional native, column_zero native]
  by_cases both : j = 2 ∧ l = 2
  · obtain ⟨rfl, rfl⟩ := both
    let t := x*y/(x-y)^3
    change 0*0 + 0*0 + 0*0 + (y*t + (-y/(x-y))*(-y/(x-y)) + t*y) +
      (0*0 + 0*0 + 0*0) + (x*(-t) + (x/(x-y))*(x/(x-y)) + -t*x) = 1
    unfold t
    field_simp [x_sub_y_ne_zero]
    ring
  · fin_cases j <;> fin_cases l <;>
      simp +decide [SurfaceFrames.OneBlowup.request, cons_val_two, cons_val_three] at both ⊢

/-- Rational scalars in the energy-two quotient for
the fundamental coefficient of the ordered pair. -/
local instance : Algebra ℚ (Coefficients D₁ Coefficient 2) := rationalAlgebra D₁ Coefficient 2

/-- The topological tensor in the quotient gives the three ordered products
when the coefficient is taken after multiplying the two moving inputs. -/
theorem pair_fundamental (j l : Fin 4) :
    coeffAt ⟨β, double_mem⟩ ((topological jet).omega 1 (Fin 2) stable
      (fun s ↦ f.basisEquiv (fun i ↦ project D₁ 2 (NovikovSeries.C D₁
        ((![Pi.single j 1, Pi.single l 1] : Fin 2 → Fin 4 → Coefficient) s i))))) =
      pairTrace P j l := by
  have hs (k : Fin 4) :
      (fun i ↦ NovikovSeries.C D₁ ((Pi.single k 1 : Fin 4 → Coefficient) i)) =
        Pi.single k (1 : NovikovSeries D₁ Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C D₁), map_one, map_zero]
  simp_rw [← f.restrict_project]
  change coeffAt ⟨β, double_mem⟩
    ((FixedPointAlgebra.algebra jet.inverseMetricUnit).correlator 1 (Fin 2) _) = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_one, Units.inv_mul, one_mul, Fin.prod_univ_two, cons_val_zero, cons_val_one,
    hs, mulVec_single_one, col_apply, ← map_mul, ← map_sum, coeffAt_project]
  change NovikovSeries.coeff D₁ β (∑ i, P i j * P i l) = _
  rw [map_sum, pairTrace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rfl

variable {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 1 (Fin 2))
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stable)) = 1)
    (j l : Fin 4)

include hf

/-- Multiplication by a top class retains only the trace of the two columns. -/
theorem pair_mul_top (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree 2) :
    f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1] * z =
      pairTrace P j l • z := by
  rw [f.flatTensor_apply, GiventalNovikovFrame.Certified.surfaceClass,
    graphClass_mul_top _ _ _ stable Z hf _ _ hz, ← pair_fundamental f jet]
  simp_rw [← f.restrict_project]

/-- The ordered self-contraction of the four-point rational normalization
has the same trace against every top class on the normalization. -/
theorem pair_handle_mul_top (z : C.H 0 (Option (Option (Fin 2))))
    (hz : z ∈ (C.H 0 (Option (Option (Fin 2)))).degree 1) :
    C.nonseparating 0 _ stable
      (f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1]) * z =
      pairTrace P j l • z := by
  rw [f.flatTensor_apply, f.handle_mul_top jet β double_mem (g := 0) stable Z hf _ z hz,
    (topological jet).nonseparating 0 _ stable, pair_fundamental f jet]

include native hdouble in
/-- On the square of the first cotangent the exceptional pair survives with
coefficient one. All other basis pairs vanish. -/
theorem pair_mul_psi_sq (ψ : PsiClasses C) :
    f.flatTensor jet β double_mem 1 Z ![Pi.single j 1, Pi.single l 1] *
      ψ.psi 1 _ stable 0 ^ 2 =
        (if j = 2 ∧ l = 2 then (1 : Coefficient) else 0) • ψ.psi 1 _ stable 0 ^ 2 := by
  have hz := SetLike.mul_mem_graded (ψ.psi_degree 1 _ stable 0) (ψ.psi_degree 1 _ stable 0)
  rw [sq, pair_mul_top f jet Z hf j l _ hz, pairTrace_eq native hdouble]


include native hdouble in
/-- The fundamental term on arbitrary flat inputs, before integration. -/
theorem pair_flat_mul_top (a b : Fin 4 → Coefficient)
    (z : C.H 1 (Fin 2)) (hz : z ∈ (C.H 1 (Fin 2)).degree 2) :
    f.flatTensor jet β double_mem 1 Z ![a, b] * z = (a 2 * b 2) • z := by
  have e : (LinearMap.mulRight Coefficient z).compMultilinearMap
      (f.flatTensor jet β double_mem 1 Z) =
      (MultilinearMap.mkPiRing Coefficient (Fin 2) z).compLinearMap
        (fun _ ↦ LinearMap.proj 2) := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin 4))
    intro i
    have e : (fun s ↦ Pi.single (i s) (1 : Coefficient)) =
        ![Pi.single (i 0) 1, Pi.single (i 1) 1] := by
      funext s
      fin_cases s <;> rfl
    simp only [Pi.basisFun_apply, LinearMap.compMultilinearMap_apply, LinearMap.mulRight_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, LinearMap.proj_apply,
      Fin.prod_univ_two, e, pair_mul_top f jet Z hf _ _ _ hz, pairTrace_eq native hdouble]
    by_cases h₀ : i 0 = 2 <;> by_cases h₁ : i 1 = 2 <;>
      simp only [cons_val_zero, cons_val_one, Pi.single_apply, h₀, h₁,
        eq_comm (a := (2 : Fin 4)), and_self, if_true, if_false, false_and, and_false,
        zero_mul, mul_zero, one_mul]
  simpa only [LinearMap.compMultilinearMap_apply, LinearMap.mulRight_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
    LinearMap.proj_apply, Fin.prod_univ_two, cons_val_zero, cons_val_one] using
      congrArg (fun W ↦ W ![a,b]) e

end AxiomaticGW.GKM.HirzebruchTwoWindow
