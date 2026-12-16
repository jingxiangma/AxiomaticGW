/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.GKM.GiventalUnitBoundary
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.Tautological.KappaRealization
public import AxiomaticGW.Tautological.WDVV

/-! # Four-point cancellation at a flat unit

The new unit's cotangent coefficient cancels the translation coefficient.
For each of the three remaining labels its cotangent coefficient cancels the
boundary where that label and the unit lie on the same rational component. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFourPointCoefficients
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalUnitBoundary GiventalNodeFactorization
open GiventalGraphAction (Factors kappaDegree)

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

private theorem unit_label (t : Fin 3) : WDVV.labels t (.inl 0) = 0 := by
  revert t
  decide +kernel

private theorem old_label (t : Fin 3) : WDVV.labels t (.inl 1) = t.succ := by
  revert t
  decide +kernel

private theorem new_cancels (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 4 → I → NovikovSeries D K) (ha : a 0 = 1) :
    (factors c).stratumCoefficient (kappaGenerator 0 (Fin 4) WDVV.stableArity 1) a +
      (factors c).stratumCoefficient (oneVertex 0 _ WDVV.stableArity 0 (Pi.single 0 1)) a = 0 := by
  unfold kappaGenerator
  rw [corolla_coefficient, corolla_coefficient, ← Finset.sum_add_distrib]
  · apply Finset.sum_eq_zero
    intro i _
    simp only [Fin.prod_univ_succ (n := 3), Pi.single_apply, Fin.succ_ne_zero, if_false,
      if_true, ha, GiventalNovikovGraphAction.leg_zero, Pi.one_apply, map_one, one_mul]
    have H := new_mark c hn 0 i
    linear_combination (∏ t : Fin 3, project D E (a t.succ i)) * H
  · simpa [kappaDegree, Pi.single_apply] using hn
  · simpa [kappaDegree] using hn

private theorem old_cancels (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 4 → I → NovikovSeries D K) (ha : a 0 = 1) (t : Fin 3) :
    (factors c).stratumCoefficient (oneVertex 0 _ WDVV.stableArity 0 (Pi.single t.succ 1)) a +
      (factors c).stratumCoefficient (WDVV.columns t) a = 0 := by
  let J := factors c
  let l := WDVV.labels t
  let w (i : I) := J.vertex i 0 0 *
    (J.leg 0 i (a (l (.inr 0))) * J.leg 0 i (a (l (.inr 1))))
  have h0 (i : I) : J.leg 0 i 1 = 1 := by
    rw [show J.leg 0 i 1 = project D E ((1 : I → NovikovSeries D K) i) from
      GiventalNovikovGraphAction.leg_zero c i 1, Pi.one_apply, map_one]
  have hψ : J.stratumCoefficient (oneVertex 0 _ WDVV.stableArity 0 (Pi.single t.succ 1)) a =
      ∑ i, w i * J.leg 1 i (a t.succ) := by
    rw [corolla_coefficient]
    · apply Finset.sum_congr rfl
      intro i _
      let f (s : Fin 4) := J.leg ((Pi.single t.succ 1 : Fin 4 → ℕ) s) i (a s)
      change J.vertex i 0 0 * (∏ s, f s) = _
      have hp : (∏ s, f s) = ∏ s, f (l s) := (Fintype.prod_equiv l _ _ (fun _ ↦ rfl)).symm
      rw [hp, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two]
      have P (x : Fin 2 ⊕ Fin 2) : (Pi.single t.succ 1 : Fin 4 → ℕ) (l x) =
          if x = .inl 1 then 1 else 0 := by
        rw [Pi.single_apply, ← old_label t]
        simp only [l, EmbeddingLike.apply_eq_iff_eq]
      simp only [f, P, Sum.inl.injEq, Fin.zero_ne_one, if_false, if_true, Sum.inr_ne_inl]
      simp only [l, unit_label, old_label, ha, w]
      rw [h0 i]
      ring
    · simpa [kappaDegree, Pi.single_apply] using hn
  have hb : J.stratumCoefficient (WDVV.columns t) a =
      ∑ i, w i * ∑ j, J.edge 0 0 i j * J.vertex j 0 0 * J.leg 0 j (a t.succ) := by
    rw [WDVV.columns_eq_relabel_separating, Factors.stratumCoefficient_relabel]
    change J.stratumCoefficient (bridge StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two).stratum (a ∘ l) = _
    rw [bridge_coefficient _ hn, bridge_automorphisms]
    simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, and_false, if_false, Nat.cast_one, inv_one,
      map_one, one_mul, Fin.prod_univ_two, Function.comp_apply, l, unit_label, old_label, ha]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [J.swap 0 0 hn, h0 j]
    dsimp only [w, l]
    ring
  change J.stratumCoefficient _ a + J.stratumCoefficient _ a = 0
  rw [hψ, hb, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← mul_add]
  exact congrArg (w i * ·) (rational_tail_cancellation c i (a t.succ)) |>.trans (mul_zero _)

/-- In the bounded Novikov ring, the translated corolla, four cotangent corollas,
and three labelled separating divisors cancel after insertion of the unit at label zero. -/
theorem divisors_unit (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 4 → I → NovikovSeries D K) (ha : a 0 = 1) :
    (factors c).stratumCoefficient (kappaGenerator 0 (Fin 4) WDVV.stableArity 1) a +
      (∑ s : Fin 4, (factors c).stratumCoefficient
        (oneVertex 0 _ WDVV.stableArity 0 (Pi.single s 1)) a) +
      (∑ t : Fin 3, (factors c).stratumCoefficient (WDVV.columns t) a) = 0 := by
  rw [Fin.sum_univ_succ, ← add_assoc, new_cancels c hn a ha, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun t _ ↦ old_cancels c hn a ha t)

end AxiomaticGW.GKM.GiventalFourPointCoefficients
