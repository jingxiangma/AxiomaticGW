/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodalHandlePullback
public import AxiomaticGW.GKM.GiventalEllipticHandleEvaluation
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Cotangents at an internal branch of an elliptic handle

The first positive power at a specified branch is a sum over stable splits
separating it from both the other branch and a fixed old marking. After proper
pushforward these are two-edge parallel graphs. The same decomposition on a
normalization test retains information lost by tests pulled back from ambient
moduli. All graph pushforwards use the ordered raw convention.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticNodeCotangent

open GiventalEllipticSelfPullback GiventalNodalHandlePullback PsiBoundaryExpansion
open TautologicalStratum

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {S : Type} [Fintype S]
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (s : StableArity 1 S) (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S)

/-- Integrate the restriction of a normalization test on the two rational components
of a transverse cut. Each factor carries the original labels on its side and one
new marked branch. -/
def componentIntegral (I : StableCurveIntegration C) {V : Type} [Fintype V] (q : Split V)
    (x : C.H 0 V) : R :=
  let hs := q.hl.separating q.hr
  let f := C.rename 0 _ V hs ((StableArity.equiv q.labels).mp hs) q.labels
  I.tensorIntegral 0 0 _ _ q.hl q.hr (C.separating 0 0 q.left q.right q.hl q.hr (f.symm x))

/-- Pairing with a single raw separating divisor uses its two component integrals. -/
theorem integrate_divisor {V : Type} [Fintype V] (q : Split V) (x : C.H 0 V) :
    I.integrate 0 V ((StableArity.equiv q.labels).mp (q.hl.separating q.hr)) (q.value F * x) =
      componentIntegral I q x := by
  let f := C.rename 0 _ _ (q.hl.separating q.hr)
    ((StableArity.equiv q.labels).mp (q.hl.separating q.hr)) q.labels
  have eq : q.value F * x = f (f.symm x * F.push 0 0 _ _ q.hl q.hr 1) := by
    rw [map_mul, AlgEquiv.apply_symm_apply, mul_comm]
    rfl
  rw [eq, I.integrate_rename]
  simpa only [componentIntegral, f, mul_one] using
    F.integrate_mul_push 0 0 q.left q.right q.hl q.hr (f.symm x) 1

include B hK

/-- Testing a normalization class at just one ordered flag uses exactly the component
integrals in the anchored branch sector. There is no restriction on the remaining test. -/
theorem branch_test (b : Bool) (x : C.H 0 (Option (Option S))) :
    let sn := StableArity.double_option_iff.mpr s
    I.integrate 0 _ sn (P.psi 0 _ sn (if b then none else some none) * x) =
      ∑ i ∈ branchDivisors n b, componentIntegral I (labelled n e i) x := by
  dsimp only
  rw [labelled_psi_single F s B P K hK n e b, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ integrate_divisor _ _


/-- The factor at one distinguished branch can be moved to proper pushforwards
from the selected transverse splits. Additional insertions may involve either branch. -/
theorem push_branch (b : Bool) (x : C.H 0 (Option (Option S))) :
    N.push 0 S s (P.psi 0 _ (StableArity.double_option_iff.mpr s)
      (if b then none else some none) * x) =
      ∑ i ∈ branchDivisors n b, N.push 0 S s (transverse F (labelled n e i) x) := by
  rw [labelled_psi_single F s B P K hK n e b, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (N.push 0 S s)
    ((mul_comm ..).trans (transverse_eq_mul ..).symm)

/-- A loop carrying a single cotangent at a gluing flag equals a sum of raw
undecorated two-edge strata of codimension two, after realization. The same
normalization pullback can therefore be applied to either side. -/
theorem loop_stratum [DecidableEq S] (b : Bool)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (A : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (leg : (Z 0 (Option (Option S))).LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (one : (Z 0 _).map (StrataModule.basis (fundamental 0
      (Option (Option S)) (StableArity.double_option_iff.mpr s))) = 1)
    (glue : ∀ i ∈ branchDivisors n b, (labelled n e i).expression.Compatible Z F N) :
    let v := StableArity.double_option_iff.mpr s
    let j : Option (Option S) := if b then none else some none
    (Z 1 S).map (StrataModule.basis ((oneVertex 0 _ v 0 (Pi.single j 1)).nonseparating)) =
      ∑ i ∈ branchDivisors n b, (Z 1 S).map
        (StrataModule.basis (labelled n e i).expression.stratum.nonseparating) := by
  dsimp only
  rw [A, GiventalEllipticHandleEvaluation.rational_psi P _ _ _ leg one,
    labelled_psi_single F s B P K hK n e b, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [A, (labelled n e i).expression.map_stratum_eq_classValue Z F N (glue i hi)]
  rfl

/-- With a cotangent on each side of the self-intersection pairing, its value is
the intersection matrix of the selected parallel-graph pushes on the elliptic
space. Each normalization insertion can include further node or old-mark powers. -/
theorem pair_branches (b c : Bool) (x y : C.H 0 (Option (Option S))) :
    let sn := StableArity.double_option_iff.mpr s
    let ψ (k : Bool) := P.psi 0 _ sn (if k then none else some none)
    I.integrate 0 _ sn (C.nonseparating 0 S s (N.push 0 S s (ψ b * x)) * (ψ c * y)) =
      ∑ i ∈ branchDivisors n b, ∑ j ∈ branchDivisors n c, I.integrate 1 S s
        (N.push 0 S s (transverse F (labelled n e i) x) *
         N.push 0 S s (transverse F (labelled n e j) y)) := by
  dsimp only
  rw [← N.integrate_mul_push, push_branch s B P K hK n e b x, push_branch s B P K hK n e c y,
    Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, map_sum]

/-- The induced cohomology class restricts to the sum of the actual labelled
two-edge restrictions for arbitrary markings and any remaining insertion. -/
theorem self_branch (b : Bool) (x : C.H 0 (Option (Option S))) :
    C.nonseparating 0 S s (N.push 0 S s (P.psi 0 _ (StableArity.double_option_iff.mpr s)
      (if b then none else some none) * x)) =
      ∑ i ∈ branchDivisors n b,
        C.nonseparating 0 S s (N.push 0 S s (transverse F (labelled n e i) x)) := by
  rw [push_branch s B P K hK n e, map_sum]

end AxiomaticGW.GKM.GiventalEllipticNodeCotangent

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalEllipticSelfPullback GiventalEllipticNodeCotangent PsiBoundaryExpansion

variable {Dg L ι : Type*} [AddCancelCommMonoid Dg] [DecidableEq Dg] [CommRing L] [Algebra ℚ L]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Dg} {E J : ℕ}
    {g h u : ι → NovikovSeries D L} {P Q η : Matrix ι ι (NovikovSeries D L)}
    {R : ℕ → Matrix ι ι (NovikovSeries D L)} {T : ℕ → ι → NovikovSeries D L}
    {S : Type} [Fintype S] {C : StableCurveCohomology L} {I : StableCurveIntegration C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}

/-- A full retained surface packet tested by a branch cotangent, at any loop order.
The test pairs on each product of rational components with the actual surface class
at the prescribed curve and the submitted old state vectors. -/
theorem surface_elliptic_handle_branch_test (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E J g h R T) (β : Dg) (hb : β ∈ D.bounded E)
    (s : StableArity 1 S) (B : GluingForgetfulCompatibility F N) (ψ : PsiClasses C)
    (K : PsiForgetFormula ψ) (hK : TailCompatible K F N) (n : ℕ) (e : Old n ≃ S)
    (b : Bool) (Z : StrataRealization C 1 S) (a : S → ι → NovikovSeries D L)
    (y : C.H 0 (Option (Option S))) :
    let sn := StableArity.double_option_iff.mpr s
    let v := C.nonseparating 0 S s (frame.surfaceClass c β hb 1 Z a)
    I.integrate 0 _ sn (v * (ψ.psi 0 _ sn (if b then none else some none) * y)) =
      ∑ i ∈ branchDivisors n b, componentIntegral I (labelled n e i) (v * y) := by
  dsimp only
  rw [mul_left_comm]
  exact branch_test s B ψ K hK n e b _

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
