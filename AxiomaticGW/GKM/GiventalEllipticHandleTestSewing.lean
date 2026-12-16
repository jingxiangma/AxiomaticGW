/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleSewing
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalNovikovRestriction

/-! # Elliptic handle sewing against homogeneous classes

At every positive jet order, a test leaving at most one codimension on the
rational normalization sees precisely the first-order sewing formula. Both
sides retain the original certified jet and the moving inverse metric.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleSewing
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticSelfPullback GiventalEllipticDivisorShapes GiventalEllipticHandleContraction
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E M : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {S : Type} [Fintype S] [DecidableEq S]
    {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
    {I : StableCurveIntegration C}
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- For any homogeneous normalization test of degree at least dimension minus one,
sewing holds as a cup-product equality at the original jet order. The inverse metric
multiplies inside the additive extraction for each idempotent. -/
theorem sewing_test (c : Certified D E M g h R T) (hn : 1 ≤ M) (out : Coefficients D K E →+ L)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N P Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N P Z s n e)
    (a : S → ι → NovikovSeries D K) (q : ℕ) (z : C.H 0 (Option (Option S)))
    (hz : z ∈ (C.H 0 (Option (Option S))).degree q)
    (hd : StableArity.dimension 0 (Option (Option S)) ≤ q + 1) :
    C.nonseparating 0 S s ((factors c).graphClass out 1 (Z 1 S) a) * z =
      ∑ i, (factors c).graphClass (fun y ↦ out (project D E (h i) * y)) 0
        (Z 0 (Option (Option S))) (inputs i a) * z := by
  let c₁ := c.restrictEnergy (le_refl E) hn
  let sn := StableArity.double_option_iff.mpr s
  let test := LinearMap.mulRight L z
  have van (d : ℕ) (large : 1 < d) (x : C.H 0 (Option (Option S)))
      (hx : x ∈ (C.H 0 (Option (Option S))).degree d) : test x = 0 :=
    C.eq_zero_of_dimension_lt 0 _ sn (d + q) _ (SetLike.mul_mem_graded hx hz) (by omega)
  have upper := GiventalBoundaryPrecision.map_truncate (factors c) hn out (Z 1 S) a
    (test.comp (C.nonseparating 0 S s).toLinearMap) (fun d large x hx ↦
      van d large _ (C.nonseparating_degree 0 S s d x hx))
  change C.nonseparating 0 S s ((factors c).graphClass out 1 (Z 1 S) a) * z =
    C.nonseparating 0 S s ((factors c₁).graphClass out 1 (Z 1 S) a) * z at upper
  rw [upper, sewing_map c₁ out U F N P Z s geom n e cutGeom a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact (GiventalBoundaryPrecision.map_truncate (factors c) hn
    (fun y ↦ out (project D E (h i) * y)) (Z 0 _) (inputs i a) test van).symm

end AxiomaticGW.GKM.GiventalEllipticHandleSewing
