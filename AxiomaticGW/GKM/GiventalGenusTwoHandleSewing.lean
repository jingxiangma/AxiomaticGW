/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleTop
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCut

/-! # Nonseparating sewing of the unmarked genus-two action

After cutting the loop, the ordered flags carry the same idempotent.
Compare each homogeneous degree before integration of the whole class.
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

open GiventalGenusTwoHandleMoments
open GiventalGenusTwoHandleCut (Volumes labels cut)

omit [DecidableEq B] [DecidableEq ι] in
private theorem handle_linear {V : Type*} [AddCommGroup V] [Module K V] (x y : V) :
    coeff (∑ i, π (h i) * ∑ j, π (R 1 i j)) • (algebraMap ℚ K 2 • x + y) +
      coeff (∑ i, π (h i) * π (R 1 i i)) •
        (algebraMap ℚ K (2 : ℚ)⁻¹ •
          (algebraMap ℚ K 20 • x - algebraMap ℚ K 4 • y)) +
      coeff (∑ i, π (h i) * ∑ j, π (R 1 j i)) •
        (algebraMap ℚ K (2 : ℚ)⁻¹ • (algebraMap ℚ K 2 • y)) =
    coeff (∑ i, π (h i) * (2 * (∑ j, π (R 1 i j)) + 10 * π (R 1 i i))) • x +
      coeff (∑ i, π (h i) * ((∑ j, π (R 1 i j)) - 2 * π (R 1 i i) +
        (∑ j, π (R 1 j i)))) • y := by
  let p := coeffAtLinear (D := D) (E := E) (K := K) ⟨β, hb⟩
  have e (z : Coefficients D K E) : coeff z = p z := rfl
  have m₂ (z : Coefficients D K E) : p (2 * z) = 2 * p z := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul p 2 z
  have m₁₀ (z : Coefficients D K E) : p (10 * z) = 10 * p z := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using map_nsmul p 10 z
  rw [smul_sub, ← mul_smul (algebraMap ℚ K (2 : ℚ)⁻¹),
    ← mul_smul (algebraMap ℚ K (2 : ℚ)⁻¹), ← mul_smul (algebraMap ℚ K (2 : ℚ)⁻¹),
    ← map_mul, ← map_mul,
    ← map_mul, show (2 : ℚ)⁻¹ * 20 = 10 by norm_num, show (2 : ℚ)⁻¹ * 4 = 2 by norm_num,
    show (2 : ℚ)⁻¹ * 2 = 1 by norm_num, map_one, one_smul]
  simp only [e, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm _ (2 : Coefficients D K E), mul_left_comm _ (10 : Coefficients D K E),
    ← Finset.mul_sum, map_add, map_sub, m₂, m₁₀, map_ofNat]
  module

local notation "S" => Option (Option (Fin 0))
local notation "t" => GiventalGenusTwoHandle.flagsStable (Fin 0)
local notation "glue" => C.nonseparating 1 (Fin 0) (GiventalGenusTwoHandle.stable (Fin 0))

variable {W : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry W V)
    (A : Geometry G.forget G.sep G.irr G.psi)
    {Z : StrataRealization C 2 (Fin 0)} (O : Operations G.forget G.psi Z)
    (hz : Relations Z) (hfund : Z.map (basis unit) = 1)
    (dual : Function.Injective (fun y : C.H 1 S ↦ fun z ↦ G.integration.integrate 1 _ t (y * z)))
    (pic : Picard Z)
    (hL : C.nonseparating 1 _ (GiventalGenusTwoHandle.stable (Fin 0)) pic.hodge = line G.irr)
    (Y : StrataRealization C 1 S)
    (hr : W.RelabelCompatible Y GiventalEllipticTwoFrame.stable t labels)
    (vol : Volumes W G.integration)
    (detect : ∀ z ∈ (C.H 1 S).degree 2, G.integration.integrate 1 S t z = 0 → z = 0)

include hn A O hz hfund dual pic hL hr vol detect in
/-- The full unmarked packet restricts to the moving diagonal contraction on
the ordered normalization. Higher ambient degrees vanish after pullback. -/
theorem handle_sewing (a : Fin 0 → ι → NovikovSeries D K) :
    glue (graphClass c β hb 2 Z a) = cut c β hb Y a := by
  have hrst := restrict_graph c hn β hb Z a (glue).toLinearMap (by
    intro d hd x hx
    exact C.eq_zero_of_dimension_lt 1 _ t d _ (C.nonseparating_degree 1 _ _ d x hx)
      (by simpa only [StableArity.dimension, Fintype.card_option, Fintype.card_fin,
        Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] using hd))
  simp only [AlgHom.toLinearMap_apply, hfund, map_one, handle_kappa A O dual,
    handle_irr A O dual pic hL, handle_sep A O dual pic hL,
    handle_quadratic c hn β hb A O hz a W vol detect] at hrst
  rw [hrst, handle_linear, GiventalGenusTwoHandleCut.expansion c hn β hb G A Y hr, ← add_assoc]

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
