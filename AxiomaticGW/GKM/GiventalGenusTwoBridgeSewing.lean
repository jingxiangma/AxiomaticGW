/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoBoundary
public import AxiomaticGW.GKM.GiventalGenusTwoBridgeTrace
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingPullback
public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingCut

/-! # Separating sewing of the unmarked genus-two action

Compare the actual ambient graph class on the two elliptic components
with the product of the two lower graph classes. The curve coefficient
is extracted after contraction with the moving inverse metric.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization
open TautologicalStratum
open StrataModule (basis)
open GiventalEllipticTwoFrame (handleStable)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    {C : StableCurveCohomology K}

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "π" => project D E
local notation "coeff" => coeffAt (D := D) (E := E) (K := K) (Subtype.mk β hb)
local notation "L" => Matrix.map (R 1) (project D E)

open scoped TensorProduct
open GiventalGenusTwoSeparating (Geometry pull elliptic)

private theorem above (d : ℕ) (hd : 2 < d) (x : C.H 2 (Fin 0))
    (hx : x ∈ (C.H 2 (Fin 0)).degree d) : pull C x = 0 := by
  apply GiventalDimensionOneSewing.tensor_zero_above_dimensions handleStable handleStable
    (d := d) (by simpa only [StableArity.dimension, Fintype.card_option, Fintype.card_fin,
      Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using hd)
  exact C.separating_degree 1 1 _ _ handleStable handleStable _ _ (C.rename_degree 2 _ _
    (GiventalGenusTwoHandle.stable _) (handleStable.separating handleStable)
    finSumFinEquiv.symm _ x hx)

omit [DecidableEq B] [DecidableEq ι] in
private theorem linear {V : Type*} [AddCommGroup V] [Module K V] (z : V) :
    coeff (∑ i, π (h i) * ∑ j, π (R 1 i j)) • z +
      coeff (∑ i, π (h i) * π (R 1 i i)) •
        (algebraMap ℚ K (2 : ℚ)⁻¹ • ((24 : ℕ) • z)) +
      coeff (∑ i, π (h i) * ∑ j, π (R 1 j i)) •
        (algebraMap ℚ K (2 : ℚ)⁻¹ • (-((2 : ℕ) • z))) =
      coeff (∑ i, π (h i) * elliptic L i) • z := by
  have half (m : ℕ) (k : ℚ) (e : (2 : ℚ)⁻¹ * m = k) :
      algebraMap ℚ K (2 : ℚ)⁻¹ • (m • z) = algebraMap ℚ K k • z := by
    rw [← Nat.cast_smul_eq_nsmul K, ← mul_smul, ← map_natCast (algebraMap ℚ K), ← map_mul, e]
  rw [half 24 12 (by norm_num), smul_neg, half 2 1 (by norm_num), map_one, one_smul,
    map_ofNat, smul_neg, ← mul_smul, ← add_smul, ← sub_eq_add_neg, ← sub_smul]
  let p := coeffAtLinear (D := D) (E := E) (K := K) ⟨β, hb⟩
  have e (x : Coefficients D K E) : coeff x = p x := rfl
  have m (x : Coefficients D K E) : p (12 * x) = 12 * p x := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul p 12 x
  simp only [e, elliptic, Matrix.map_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_left_comm _ (12 : Coefficients D K E), ← Finset.mul_sum,
    map_add, map_sub, m]
  congr 1
  ring

variable {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} {Z : StrataRealization C 2 (Fin 0)}
    (G : Geometry U F N P Z) (hz : Relations Z) (hfund : Z.map (basis unit) = 1)

local notation "ξ" => P.psi 1 (Option (Fin 0)) handleStable none

include G hz in
/-- The quadratic part of the ambient action on the ordered product. -/
theorem separating_quadratic (a : Fin 0 → ι → NovikovSeries D K) :
    pull C (quadratic c hn β hb Z a) =
      coeff (∑ i, π (h i) * elliptic L i ^ 2) • (ξ ⊗ₜ[K] ξ) := by
  simp only [quadratic, map_sum, map_smul, GiventalGenusTwoSeparating.column_eq G hz,
    ← mul_smul, ← Finset.sum_smul]
  rw [mass_sum, separating_trace]

include hn G hz hfund in
/-- The gluing formula on the two ordered elliptic components, with all
effective splittings in the finite-energy product. -/
theorem separating_sewing (V : StrataRealization C 1 (Option (Fin 0)))
    (hV : V.map (basis (fundamental 1 _ handleStable)) = 1)
    (hκ : V.map (basis (kappaGenerator 1 _ handleStable 1)) = ξ)
    (hψ : V.map (basis (oneVertex 1 _ handleStable 0 (Pi.single none 1))) = ξ)
    (hloop : V.map (basis (loop (StableArity.double_option_iff.mpr handleStable)).stratum) =
      (24 : ℕ) • ξ)
    (a b : Fin 0 → ι → NovikovSeries D K) :
    pull C (graphClass c β hb 2 Z a) = separatingCut c β hb V V a b := by
  rw [genusTwo_cut c (by omega) β hb V ξ hV hκ hψ hloop]
  have hr := restrict_graph c hn β hb Z a (pull C).toLinearMap above
  simp only [AlgHom.toLinearMap_apply, hfund, map_one,
    GiventalGenusTwoSeparating.kappa_eq G, GiventalGenusTwoSeparating.irr_eq G,
    GiventalGenusTwoSeparating.sep_eq G, separating_quadratic c hn β hb G hz] at hr
  rw [hr, linear]
  rfl

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
