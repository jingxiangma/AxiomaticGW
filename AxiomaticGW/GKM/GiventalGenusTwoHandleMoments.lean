/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandle
public import AxiomaticGW.Tautological.Fixtures.AdmcyclesGenusTwo
public import AxiomaticGW.Tautological.CorollaForgetfulRealization
public import AxiomaticGW.CohFT.ForgetfulNonseparatingKappa
public import AxiomaticGW.Tautological.GenusOnePsi
public import AxiomaticGW.Tautological.ForgetfulIntegrals

/-! # The two smooth genus-two columns on the ordered handle

Pulling κ along the unmarked handle is tested by projection and compatibility
of gluing with forgetting. Two applications handle the square, without
requiring injectivity of the elliptic pairing or any nodal self-Gysin rule.
The string and dilaton calculations take place on the elliptic normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleMoments

open AdmcyclesGenusTwo (columns graph0 graph1)
open GiventalGenusTwoHandle (stable flagsStable)
open GenusOnePsi (stableArity)
open PsiBoundaryExpansion TautologicalStratum

local notation "s" => stable (Fin 0)
local notation "t" => flagsStable (Fin 0)
local notation "o" => stableArity
local notation "b" => stableArity.option

private theorem power (j : ℕ+) (m : ℕ) : Finsupp.single j m =
    DecoratedStableGraph.kappaVector j.val (fun i ↦
      if j = DecoratedStableGraph.kappaIndex j.val i then m else 0) := by
  have h (k : ℕ+) (hk : j.val < k.val) : (Finsupp.single j m : ℕ+ →₀ ℕ) k = 0 := by
    apply Finsupp.single_eq_of_ne
    intro e
    subst k
    exact Nat.lt_irrefl _ hk
  simpa only [Finsupp.single_apply] using
    (DecoratedStableGraph.kappaVector_truncate _ _ h).symm

/-- The initial frame entry is the logarithmic κ₂ generator. -/
theorem column_two : columns 0 = kappaGenerator 2 _ s 2 := by
  rw [kappaGenerator, power]
  simp only [columns, graph0, oneVertex, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

/-- The second entry is a monomial κ₁², with no added κ₂ collision term. -/
theorem column_square : columns 1 = oneVertex 2 _ s (Finsupp.single 1 2) 0 := by
  rw [power]
  simp only [columns, graph1, oneVertex, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Universal-curve and ordered gluing laws, with the elliptic cotangent
identified by the raw loop and the standard one-marked dilaton and point normalizations. -/
structure Geometry where
  /-- Cotangent line pullback along forgetting. -/
  psiForget : PsiForgetFormula P
  /-- The correction divisor agrees with the labeled rational section. -/
  tail : TailCompatible psiForget F N
  /-- Forgetting after the rational section recovers the base. -/
  sectionLaw : TailForgetCompatible C
  /-- Resolved square of two forgetful maps. -/
  square : ForgetfulSquareCompatibility U F
  /-- Base change for gluing and forgetting. -/
  baseChange : GluingForgetfulCompatibility F N
  /-- Compatibility of the two pushforwards at a nonseparating node. -/
  composition : ForgetfulNonseparatingComposition U N
  /-- One-point elliptic cotangent, using the two ordered branches. -/
  psi : P.psi 1 _ o 0 = algebraMap ℚ K (1 / 24) • N.push 0 _ o 1
  /-- The degree of the logarithmic dualizing line is one on a pointed elliptic curve. -/
  dilaton : P.kappa U 1 _ o 0 = 1
  /-- The labeled three-point rational curve has volume one. -/
  vol : I.integrate 0 (Option Bool) tailStable 1 = 1

/-- Realizations at the two auxiliary marking levels suffice for the two smooth columns. -/
structure Operations (Z : StrataRealization C 2 (Fin 0)) where
  /-- One auxiliary marking. -/
  first : StrataRealization C 2 (Option (Fin 0))
  /-- Two auxiliary markings. -/
  second : StrataRealization C 2 (Option (Option (Fin 0)))
  corolla : Z.CorollaForgetfulCompatible first U s
  second_kappa : first.KappaForgetfulCompatible second U (s).option 1
  first_psi : first.LegPsiCompatible P (s).option
  second_psi : second.LegPsiCompatible P (s).option.option
  first_one : first.map (StrataModule.basis (fundamental 2 _ (s).option)) = 1
  second_one : second.map (StrataModule.basis (fundamental 2 _ (s).option.option)) = 1

variable {U F N P} {Z : StrataRealization C 2 (Fin 0)}
    (L : Geometry U F N P) (R : Operations U P Z)

include L

private theorem one_point :
    I.integrate 1 _ o (P.psi 1 _ o 0) = algebraMap ℚ K (1 / 24) := by
  let e : Option (Option (Fin 1)) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
  rw [L.psi, map_smul, N.integrate_push, ← I.integrate_rename 0 _ _
    (StableArity.double_option_iff.mpr o) tailStable e, map_one, L.vol, smul_eq_mul, mul_one]

private theorem lower {S : Type} [Fintype S] (v : StableArity 1 S)
    (i : S) (n : ℕ) :
    I.integrate 1 _ v.option (P.psi 1 _ v.option none ^ (n + 1)) =
      I.integrate 1 _ v (P.psi 1 _ v i ^ n) := by
  classical
  let e := Equiv.swap none (some i)
  have he : e none = some i := Equiv.swap_apply_left _ _
  have hc := forget_psi_pow_succ F N P L.psiForget L.tail L.sectionLaw v i n
  have hz : U.push 1 _ v 1 = 0 := U.push_eq_zero_of_degree_zero 1 _ v _
    SetLike.GradedOne.one_mem
  rw [← I.integrate_rename 1 _ _ v.option v.option e, map_pow, P.rename_psi, he,
    sub_eq_iff_eq_add.mp hc.symm, map_add, integrate_tailPush, L.vol, mul_one,
    ← U.integrate_push 1 _ v, ← mul_one (C.forget 1 _ v _), U.projection_formula, hz,
    mul_zero, map_zero, zero_add]

private theorem cotangent_square :
    I.integrate 1 _ b (P.psi 1 _ b none ^ 2) = algebraMap ℚ K (1 / 24) := by
  rw [lower L o 0 1, pow_one, one_point L]

private theorem elliptic_square :
    I.integrate 1 _ b (P.kappa U 1 _ b 1 ^ 2) = algebraMap ℚ K (3 / 24) := by
  let y := P.kappa U 1 _ o 1
  have hy : y ^ 2 = 0 := by
    rw [pow_two]
    exact C.eq_zero_of_dimension_lt 1 _ o 2 _
      (SetLike.mul_mem_graded (P.kappa_degree U 1 _ o 1) (P.kappa_degree U 1 _ o 1))
      (by decide)
  have hs : U.push 1 _ o (P.psi 1 _ b none) = 1 := by
    simpa only [PsiClasses.kappa, Nat.zero_add, pow_one] using L.dilaton
  have ht : I.integrate 1 _ b (C.forget 1 _ o y * P.psi 1 _ b none) =
      algebraMap ℚ K (1 / 24) := by
    rw [← U.integrate_push 1 _ o, U.projection_formula, hs, mul_one]
    exact (U.integrate_push 1 _ o _).trans (cotangent_square L)
  have hk := L.square.forget_kappa N P L.psiForget L.tail L.sectionLaw 1 _ o 1
  rw [pow_one] at hk
  rw [sub_eq_iff_eq_add.mp hk.symm, add_sq, ← map_pow, hy, map_zero, zero_add,
    mul_assoc, two_mul, map_add, map_add, ht, cotangent_square L, ← map_add, ← map_add]
  norm_num

/-- Handle pullback of a kappa factor tested against any source class.
This is the projection formula over the full coefficient ring. -/
theorem kappa_pair (m : ℕ) (x : C.H 1 (Option (Option (Fin 0)))) :
    I.integrate 1 _ t (C.nonseparating 1 _ s (P.kappa U 2 _ s m) * x) =
      I.integrate 1 _ t (P.kappa U 1 _ t m * x) := by
  rw [← N.integrate_mul_push, L.composition.kappa_mul_push P F L.baseChange, N.integrate_push]

include R

/-- The ordered pullback of the first smooth column has mass 1/24.
Its forgotten marking carries the third power of the cotangent. -/
theorem kappa_two :
    I.integrate 1 _ t (C.nonseparating 1 _ s (Z.map (StrataModule.basis (columns 0)))) =
      algebraMap ℚ K (1 / 24) := by
  let e := (finSuccEquiv 0).symm.optionCongr
  rw [column_two, Z.map_kappaGenerator R.first U P s 2 (R.corolla.kappaGenerator 2)
    R.first_psi R.first_one, ← mul_one (C.nonseparating _ _ _ _), kappa_pair L, mul_one,
    ← I.integrate_rename 1 _ _ t b e, P.kappa_rename, PsiClasses.kappa, U.integrate_push]
  exact (lower L b none 2).trans (cotangent_square L)

/-- The second column has mass 3/24. Realizing the corolla by two forgetful
operations accounts for the collision of the two auxiliary markings. -/
theorem kappa_square :
    I.integrate 1 _ t (C.nonseparating 1 _ s (Z.map (StrataModule.basis (columns 1)))) =
      algebraMap ℚ K (3 / 24) := by
  have hc := Z.map_two_kappa_corolla R.first R.second U F N P L.psiForget L.square
    L.tail L.sectionLaw s 1 1 R.corolla R.second_kappa R.first_psi R.second_psi
    R.first_one R.second_one
  rw [← Finsupp.single_add] at hc
  change Z.map (StrataModule.basis (oneVertex 2 _ s (Finsupp.single 1 2) 0)) =
    P.kappa U 2 _ s 1 * P.kappa U 2 _ s 1 at hc
  let e := (finSuccEquiv 0).symm.optionCongr
  rw [column_square, hc, map_mul, kappa_pair L, mul_comm, kappa_pair L,
    ← pow_two, ← I.integrate_rename 1 _ _ t b e, map_pow, P.kappa_rename, elliptic_square L]

end AxiomaticGW.GKM.GiventalGenusTwoHandleMoments
