/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointLabels
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.GiventalUnitBoundary
public import AxiomaticGW.Tautological.KappaRealization

/-! # Sewing weights on the five-point rational boundary

The four-point component carries three old marks and the node. The
three-point component contributes its fundamental coefficient. Raising
its node index cancels the metric, so the four-point weights reproduce
the ambient corollas, the negative self-intersection and the three
nested boundary weights, with the original labels in place.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointCoefficients
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalUnitBoundary GiventalNodeFactorization GiventalFivePointLabels
open GiventalGraphAction (Factors kappaDegree)
open StableArity (zero_option_fin_two)

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}

/-- Rational graph symmetry factors act in the finite coefficient ring. -/
local instance fivePointAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Contract the node flags against the moving inverse metric before extracting a curve. -/
def contracted (c : Certified D E N g h R T) (a : Marks → I → NovikovSeries D K)
    (x : TautologicalStratum 0 (Option (Fin 3))) : Coefficients D K E :=
  ∑ i, project D E (h i) *
    ((factors c).stratumCoefficient x (insertFlag i (a ∘ Sum.inl)) *
     (factors c).stratumCoefficient (fundamental 0 _ zero_option_fin_two)
      (insertFlag i (a ∘ Sum.inr)))

private theorem flag_zero (c : Certified D E N g h R T) (i j : I) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem contracted_eq (c : Certified D E N g h R T) (a : Marks → I → NovikovSeries D K)
    (x : TautologicalStratum 0 (Option (Fin 3))) :
    contracted c a x = ∑ i, (factors c).stratumCoefficient x (insertFlag i (a ∘ Sum.inl)) *
      ∏ t : Fin 2, (factors c).leg 0 i (a (.inr t)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]
  apply congrArg (_ * ·)
  have hv : project D E (h i) * (factors c).vertex i 0 0 = 1 := by
    simp only [factors, GiventalGraphAction.translation_zero, pow_zero, mul_one,
      (laws c).reciprocal i]
  simp only [Factors.fundamental_coefficient, Fintype.prod_option, insertFlag,
    Option.elim'_none, Option.elim'_some, Function.comp_apply, flag_zero, ite_mul, mul_ite,
    one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, hv]

private theorem smooth (c : Certified D E N g h R T) (a : Marks → I → NovikovSeries D K)
    (κ : ℕ+ →₀ ℕ) (d : Fin 3 → ℕ) (hd : kappaDegree κ + ∑ t, d t ≤ N) :
    contracted c a (oneVertex 0 _ main κ (Option.elim' 0 d)) =
      (factors c).stratumCoefficient (oneVertex 0 _ total κ (Sum.elim d (fun _ ↦ 0))) a := by
  have hm : kappaDegree κ + ∑ t : Option (Fin 3), Option.elim' 0 d t ≤ N := by
    simpa only [Fintype.sum_option, Option.elim'_none, Option.elim'_some, zero_add] using hd
  have ht : kappaDegree κ + ∑ t : Marks, Sum.elim d (fun _ ↦ 0) t ≤ N := by
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
      add_zero] using hd
  simp only [contracted_eq, corolla_coefficient _ _ _ _ _ hm, corolla_coefficient _ _ _ _ _ ht,
    Fintype.prod_option, Fintype.prod_sum_type, Option.elim'_none, Option.elim'_some,
    Sum.elim_inl, Sum.elim_inr, insertFlag, Function.comp_apply, flag_zero, ite_mul, mul_ite,
    one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc]

private theorem smooth_zero (c : Certified D E N g h R T) (a : Marks → I → NovikovSeries D K)
    (κ : ℕ+ →₀ ℕ) (hd : kappaDegree κ ≤ N) :
    contracted c a (oneVertex 0 _ main κ (fun _ ↦ 0)) =
      (factors c).stratumCoefficient (oneVertex 0 _ total κ (fun _ ↦ 0)) a := by
  have hm : (Option.elim' 0 (fun _ : Fin 3 ↦ (0 : ℕ))) = (fun _ ↦ 0) := by
    funext i
    cases i <;> rfl
  have ht : (Sum.elim (fun _ : Fin 3 ↦ (0 : ℕ)) (fun _ : Fin 2 ↦ 0)) = (fun _ ↦ 0) := by
    funext i
    cases i <;> rfl
  simpa only [hm, ht] using smooth c a κ (fun _ ↦ 0) (by
    simpa only [Finset.sum_const_zero, add_zero] using hd)

/-- The two undecorated vertices reproduce the five-point fundamental weight. -/
theorem fundamental_sewing (c : Certified D E N g h R T) (a : Marks → I → NovikovSeries D K) :
    contracted c a (fundamental 0 _ main) =
      (factors c).stratumCoefficient (fundamental 0 _ total) a :=
  smooth_zero c a 0 (by simp only [kappaDegree, Finsupp.sum_zero_index, Nat.zero_le])

/-- The kappa insertion occurs on the four-point vertex. -/
theorem kappa_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Marks → I → NovikovSeries D K) :
    contracted c a (kappaGenerator 0 _ main 1) =
      (factors c).stratumCoefficient (kappaGenerator 0 _ total 1) a :=
  smooth_zero c a (Finsupp.single 1 1) (by
    simpa only [kappaDegree, Finsupp.sum_single_index, mul_zero, PNat.one_coe, mul_one] using hn)

/-- Each of the three retained cotangent legs carries its original label. -/
theorem old_psi_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Marks → I → NovikovSeries D K) (i : Fin 3) :
    contracted c a (mainPsi (some i)) = (factors c).stratumCoefficient (psi (.inl i)) a := by
  have hm : Option.elim' 0 (Pi.single i (1 : ℕ)) = Pi.single (some i) 1 := by
    funext j
    cases j <;> simp only [Option.elim'_none, Option.elim'_some, Pi.single_apply, reduceCtorEq,
      Option.some.injEq, if_false]
  have ht : Sum.elim (Pi.single i (1 : ℕ)) (fun _ : Fin 2 ↦ 0) = Pi.single (.inl i) 1 := by
    funext j
    cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.single_apply, reduceCtorEq,
      Sum.inl.injEq, if_false]
  simpa only [hm, ht] using smooth c a 0 (Pi.single i 1) (by
    simpa only [kappaDegree, Finsupp.sum_zero_index, Finset.sum_pi_single', Finset.mem_univ,
      if_true, zero_add] using hn)

/-- The cotangent at the new flag has the opposite weight to the ambient edge. -/
theorem psi_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Marks → I → NovikovSeries D K) :
    contracted c a (mainPsi none) = -((factors c).stratumCoefficient tail a) := by
  have inverse (j i : I) : (factors c).leg 1 j (Pi.single i 1) =
      -((factors c).edge 0 0 j i * (factors c).vertex i 0 0) := by
    have cancel := rational_tail_cancellation c j (Pi.single i 1)
    simp only [flag_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at cancel
    exact eq_neg_of_add_eq_zero_left cancel
  have hd : kappaDegree 0 + ∑ s : Option (Fin 3), (Pi.single none 1 : _ → ℕ) s ≤ N := by
    simpa only [kappaDegree, Finsupp.sum_zero_index, Finset.sum_pi_single', Finset.mem_univ,
      if_true, zero_add] using hn
  rw [mainPsi, contracted_eq, tail, bridge_coefficient _ hn, bridge_automorphisms]
  simp only [corolla_coefficient _ _ _ _ _ hd, Fintype.prod_option, insertFlag, Option.elim'_none,
    Option.elim'_some, Pi.single_apply, reduceCtorEq, ↓reduceIte, Fintype.card_fin,
    OfNat.ofNat_ne_zero, and_false, Nat.cast_one, inv_one, map_one, one_mul, inverse,
    Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A boundary inside the four-point factor retains its edge, with the two
outer rational markings replacing the flag on the intermediate component. -/
theorem nested_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Marks → I → NovikovSeries D K) (i : Fin 3) :
    contracted c a (inner i) = (factors c).stratumCoefficient (nested i) a := by
  rw [contracted_eq, inner, nested, Factors.stratumCoefficient_relabel]
  simp only [Factors.stratumCoefficient_relabel, bridge_coefficient _ hn, bridge_automorphisms,
    Fintype.card_fin, OfNat.ofNat_ne_zero, false_and, and_false, if_false, Nat.cast_one,
    inv_one, map_one, one_mul, Fintype.prod_option, Fintype.prod_sum_type, Function.comp_apply]
  have hf : GiventalRationalTailRestriction.rightLabels (choose i) (.inr none) = none := rfl
  have hl (t : Fin 2) : GiventalRationalTailRestriction.rightLabels (choose i) (.inl t) =
      some (choose i (.inl t)) := rfl
  have hr (t : Fin 1) : GiventalRationalTailRestriction.rightLabels (choose i) (.inr (some t)) =
      some (choose i (.inr t)) := rfl
  simp only [hf, hl, hr, insertFlag, Option.elim'_none, Option.elim'_some, Function.comp_apply,
    flag_zero, ite_mul, mul_ite, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]
  rfl

end AxiomaticGW.GKM.GiventalFivePointCoefficients
