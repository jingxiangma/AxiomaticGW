/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorPairing
public import AxiomaticGW.Tautological.CorollaForgetfulRealization

/-! # Smooth top intersections on the five-pointed rational curve

The string equation reduces the cotangent profiles on five, six and seven
markings to the trivalent volume. Two auxiliary markings of power two
produce both κ₁² and the collision κ₂ under forgetting.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointVolumes

open TautologicalStratum ForgottenCotangentProducts
open PsiBoundaryExpansion (TailCompatible TailForgetCompatible tailStable)
open GiventalEllipticDivisorShapes (labelledPsiValue integrate_labelledPsi)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Universal-curve laws and the sole numerical normalization. -/
structure Geometry where
  /-- Cotangent pullback across forgetting. -/
  K : PsiForgetFormula P
  /-- The section correction is the labelled rational tail. -/
  hK : TailCompatible K F N
  /-- Forgetting contracts the section. -/
  T : TailForgetCompatible C
  /-- The resolved square for two successive forgetful maps. -/
  Q : ForgetfulSquareCompatibility U F
  /-- The three-pointed rational curve has volume one. -/
  vol : I.integrate 0 (Option Bool) tailStable 1 = 1

variable (L : Geometry U F N P) {S : Type} [Fintype S]

include L in
/-- Labelled genus-zero cotangent volumes derived from the string equation. -/
theorem monomial (s : StableArity 0 S) (d : S → ℕ) :
    I.integrate 0 S s (P.monomial 0 S s d) = algebraMap ℚ R (labelledPsiValue d) :=
  integrate_labelledPsi P
    (PointTarget.genusZeroPsiFormula_of_geometry_over U F N P L.K L.hK L.T L.vol) s d

variable (s : StableArity 0 S) (hs : Fintype.card S = 5)

include L hs in
/-- The auxiliary marking carries the full cotangent degree three. -/
theorem kappa_two : I.integrate 0 _ s (P.kappa U 0 _ s 2) = 1 := by
  classical
  rw [PsiClasses.kappa, U.integrate_push, ← P.monomial_single, monomial U F N P L]
  norm_num [labelledPsiValue, Fintype.card_option, hs, Fintype.sum_option, Fintype.prod_option,
    Pi.single_eq_of_ne (Option.some_ne_none _), Nat.factorial]

include L hs in
/-- Two forgotten squares have volume six. Subtract the collision contribution
κ₂ to recover the square on the five-pointed curve. -/
theorem kappa_square : I.integrate 0 _ s (P.kappa U 0 _ s 1 ^ 2) = 5 := by
  have h := push_eq U F N P L.K L.Q L.hK L.T 0 _ s (fun _ ↦ 0) [1, 1]
  simp only [push, P.monomial_zero, polynomial, value, show terms [1, 1] = [[1, 1], [2]] by
    decide, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, one_mul, mul_one, add_zero, ← pow_two] at h
  have hi := congrArg (I.integrate 0 _ s) h
  rw [map_add, kappa_two U F N P L s hs, U.integrate_push, U.integrate_push,
    monomial U F N P L] at hi
  rw [eq_sub_iff_add_eq.mpr hi.symm]
  norm_num [labelledPsiValue, Fintype.card_option, hs, Fintype.sum_option, Fintype.prod_option,
    Nat.factorial, map_ofNat]

private theorem single_factorial [DecidableEq S] (i : S) (n : ℕ) :
    (∏ k, (((Pi.single i n : S → ℕ) k).factorial : ℚ)) = n.factorial := by
  rw [Finset.prod_eq_single i, Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, Nat.factorial_zero, Nat.cast_one]
  · intro h
    exact (h (Finset.mem_univ _)).elim

include L hs in
/-- A retained cotangent and a forgotten square give the profile (1,2). -/
theorem kappa_mul_psi (i : S) :
    I.integrate 0 _ s (P.kappa U 0 _ s 1 * P.psi 0 _ s i) = 3 := by
  classical
  have h := push_eq U F N P L.K L.Q L.hK L.T 0 _ s (Pi.single i 1) [1]
  simp only [push, P.monomial_single, pow_one, polynomial, value, show terms [1] = [[1]] by
    decide, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons,
    List.prod_nil, mul_one, add_zero] at h
  rw [mul_comm, ← h, U.integrate_push, monomial U F N P L]
  norm_num [labelledPsiValue, Fintype.card_option, hs, Fintype.sum_option, Fintype.prod_option,
    Finset.sum_pi_single', single_factorial, Nat.factorial, map_ofNat]

include L hs in
/-- A square on a single labelled leg. -/
theorem psi_square (i : S) : I.integrate 0 _ s (P.psi 0 _ s i ^ 2) = 1 := by
  classical
  rw [← P.monomial_single, monomial U F N P L]
  norm_num [labelledPsiValue, hs, Finset.sum_pi_single', single_factorial, Nat.factorial, map_ofNat]

include L hs in
/-- A pair of distinct labelled legs, each of power one. -/
theorem psi_pair (i j : S) (hij : i ≠ j) :
    I.integrate 0 _ s (P.psi 0 _ s i * P.psi 0 _ s j) = 2 := by
  classical
  have hp : (∏ k, (((Pi.single i 1 + Pi.single j 1 : S → ℕ) k).factorial : ℚ)) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    by_cases hi : k = i
    · subst k
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
        Nat.factorial_one, Nat.cast_one]
    by_cases hj : k = j
    · subst k
      rw [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_same, zero_add,
        Nat.factorial_one, Nat.cast_one]
    rw [Pi.add_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, zero_add,
      Nat.factorial_zero, Nat.cast_one]
  rw [← pow_one (P.psi 0 _ s i), ← pow_one (P.psi 0 _ s j), ← P.monomial_single,
    ← P.monomial_single, ← P.monomial_add, monomial U F N P L, labelledPsiValue, hp]
  norm_num [hs, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Nat.factorial,
    map_ofNat]

/-- Realization of the corolla and its two successive universal curves.
Only compatibility with leg decoration and elementary forgetting is used. -/
structure Operations (Z : StrataRealization C 0 S) where
  /-- Realization with one auxiliary marking. -/
  first : StrataRealization C 0 (Option S)
  /-- Realization with two auxiliary markings. -/
  second : StrataRealization C 0 (Option (Option S))
  /-- The fundamental class on the base curve. -/
  one : Z.map (StrataModule.basis (fundamental 0 _ s)) = 1
  /-- The fundamental class after adding one marking. -/
  first_one : first.map (StrataModule.basis (fundamental 0 _ s.option)) = 1
  /-- The fundamental class after adding two markings. -/
  second_one : second.map (StrataModule.basis (fundamental 0 _ s.option.option)) = 1
  /-- Leg decoration on the base curve. -/
  leg : Z.LegPsiCompatible P s
  /-- Leg decoration after adding one marking. -/
  first_leg : first.LegPsiCompatible P s.option
  /-- Leg decoration after adding two markings. -/
  second_leg : second.LegPsiCompatible P s.option.option
  /-- Forget the first auxiliary marking on a decorated corolla. -/
  corolla : Z.CorollaForgetfulCompatible first U s
  /-- Forget the second auxiliary marking to obtain κ₁. -/
  second_kappa : first.KappaForgetfulCompatible second U s.option 1

variable {Z : StrataRealization C 0 S} (A : Operations U P s Z)

include L hs A in
/-- Volume of the κ₂ corolla. -/
theorem smooth_kappa_two :
    I.integrate 0 _ s (Z.map (StrataModule.basis (kappaGenerator 0 _ s 2))) = 1 := by
  rw [Z.map_kappaGenerator A.first U P s 2 (A.corolla.kappaGenerator 2) A.first_leg A.first_one]
  exact kappa_two U F N P L s hs

include L hs A in
/-- The two-factor corolla realizes the square, with the collision removed. -/
theorem smooth_kappa_square :
    I.integrate 0 _ s (Z.map (StrataModule.basis
      (oneVertex 0 _ s (Finsupp.single 1 2) 0))) = 5 := by
  have h := Z.map_two_kappa_corolla A.first A.second U F N P L.K L.Q L.hK L.T s 1 1
    A.corolla A.second_kappa A.first_leg A.second_leg A.first_one A.second_one
  rw [← Finsupp.single_add, ← pow_two] at h
  exact (congrArg (I.integrate 0 _ s) h).trans (kappa_square U F N P L s hs)

include A in
private theorem leg_monomial (d : S → ℕ) :
    Z.map (StrataModule.basis (oneVertex 0 _ s 0 d)) = P.monomial 0 _ s d := by
  have h := Z.map_addLegPsi P s A.leg (fundamental 0 _ s) d
  rw [A.one, one_mul] at h
  simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using h

variable [DecidableEq S]

include L hs A in
/-- Volume of the corolla decorated by κ₁ and a marked cotangent. -/
theorem smooth_mixed (i : S) :
    I.integrate 0 _ s (Z.map (StrataModule.basis
      (oneVertex 0 _ s (Finsupp.single 1 1) (Pi.single i 1)))) = 3 := by
  have h := Z.map_addLegPsi_single P s A.leg (kappaGenerator 0 _ s 1) i 1
  rw [Z.map_kappaGenerator A.first U P s 1 (A.corolla.kappaGenerator 1)
    A.first_leg A.first_one, pow_one] at h
  simp only [kappaGenerator, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at h
  rw [h]
  exact kappa_mul_psi U F N P L s hs i

include L hs A in
/-- Volume of the corolla with a single leg of power two. -/
theorem smooth_psi_square (i : S) :
    I.integrate 0 _ s (Z.map (StrataModule.basis
      (oneVertex 0 _ s 0 (Pi.single i 2)))) = 1 := by
  rw [leg_monomial U P s A, P.monomial_single, psi_square U F N P L s hs]

include L hs A in
/-- Volume of the corolla with two distinct legs of power one. -/
theorem smooth_psi_pair (i j : S) (hij : i ≠ j) :
    I.integrate 0 _ s (Z.map (StrataModule.basis
      (oneVertex 0 _ s 0 (Pi.single i 1 + Pi.single j 1)))) = 2 := by
  rw [leg_monomial U P s A, P.monomial_add, P.monomial_single, P.monomial_single,
    pow_one, pow_one, psi_pair U F N P L s hs i j hij]

end AxiomaticGW.GKM.GiventalFivePointVolumes
