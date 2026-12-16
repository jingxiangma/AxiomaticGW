/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoFrame
public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.GiventalUnitBoundary

/-! # Sewing coefficients at the twice-marked elliptic boundary

The two node flags on the four-point normalization carry the same idempotent
in a diagonal metric contraction. The channel with the two flags together
recovers the elliptic rational-tail coefficient. Each of the two channels
separating the flags cancels one flagged cotangent contribution.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTwoCoefficients
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalUnitBoundary GiventalNodeFactorization GiventalEllipticTwoFrame
open GiventalGraphAction (Factors kappaDegree)

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Ordered inputs on the normalization in the four-point relation frame. -/
def inputs (i : I) (a : Fin 2 → I → NovikovSeries D K) :
    Fin 4 → I → NovikovSeries D K := ![Pi.single i 1, Pi.single i 1, a 0, a 1]

private theorem flag_leg (c : Certified D E N g h R T) (i j : I) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem vertex_handle (c : Certified D E N g h R T) (i : I) (κ : ℕ+ →₀ ℕ) :
    project D E (h i) * (factors c).vertex i 0 κ = (factors c).vertex i 1 κ := by
  simp only [factors, pow_zero, pow_one, mul_one]
  ring

private theorem smooth (c : Certified D E N g h R T) (κ : ℕ+ →₀ ℕ)
    (x y : ℕ) (hp : kappaDegree κ + (x + y) ≤ N) (a : Fin 2 → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (oneVertex 0 _ WDVV.stableArity κ ![0,0,x,y]) (inputs i a)) =
      (factors c).stratumCoefficient (oneVertex 1 _ stable κ ![x,y]) a := by
  have hp₄ : kappaDegree κ + ∑ j, (![0,0,x,y] : Fin 4 → ℕ) j ≤ N := by
    simpa only [Fin.sum_univ_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
      zero_add] using hp
  have hp₂ : kappaDegree κ + ∑ j, (![x,y] : Fin 2 → ℕ) j ≤ N := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] using hp
  simp only [corolla_coefficient _ _ _ _ _ hp₄, corolla_coefficient _ _ _ _ _ hp₂,
    Fin.prod_univ_four, Fin.prod_univ_two, inputs, Matrix.cons_val, flag_leg, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, vertex_handle]

private theorem bridge_four (c : Certified D E N g h R T) (hn : 1 ≤ N) (t : Fin 3)
    (a : Fin 4 → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (WDVV.columns t) a =
      ∑ i, ∑ j, (factors c).edge 0 0 i j *
        ((factors c).vertex i 0 0 * ((factors c).leg 0 i (a (WDVV.labels t (.inl 0))) *
          (factors c).leg 0 i (a (WDVV.labels t (.inl 1))))) *
        ((factors c).vertex j 0 0 * ((factors c).leg 0 j (a (WDVV.labels t (.inr 0))) *
          (factors c).leg 0 j (a (WDVV.labels t (.inr 1))))) := by
  rw [WDVV.columns_eq_relabel_separating, Factors.stratumCoefficient_relabel]
  change (factors c).stratumCoefficient (bridge StableArity.zero_option_fin_two
    StableArity.zero_option_fin_two).stratum (a ∘ WDVV.labels t) = _
  rw [bridge_coefficient _ hn, bridge_automorphisms]
  simp only [Fintype.card_fin, OfNat.ofNat_ne_zero, and_false, if_false, Nat.cast_one,
    inv_one, map_one, one_mul, Fin.prod_univ_two, Function.comp_apply]

private theorem joint_channel (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (WDVV.columns 0) (inputs i a)) = (factors c).stratumCoefficient tail a := by
  rw [tail, Factors.stratumCoefficient_relabel, bridge_coefficient _ hn, bridge_automorphisms]
  simp only [one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.prod_univ_two, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [bridge_four c hn]
  change project D E (h i) * (∑ j, ∑ k, (factors c).edge 0 0 j k *
    ((factors c).vertex j 0 0 * ((factors c).leg 0 j (Pi.single i 1) *
      (factors c).leg 0 j (Pi.single i 1))) * ((factors c).vertex k 0 0 *
        ((factors c).leg 0 k (a 0) * (factors c).leg 0 k (a 1)))) = _
  rw [Finset.sum_eq_single i]
  · simp only [flag_leg, if_true, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← vertex_handle c i]
    change _ = (factors c).edge 0 0 i j * (project D E (h i) * (factors c).vertex i 0 0) *
      ((factors c).vertex j 0 0 * ((factors c).leg 0 j (a 0) * (factors c).leg 0 j (a 1)))
    ring
  · intro j _ hji
    simp only [flag_leg, if_neg hji, mul_zero, zero_mul, Finset.sum_const_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private theorem mixed_channel (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (i : I) (a : Fin 2 → I → NovikovSeries D K) (t : Fin 2) :
    (factors c).stratumCoefficient (WDVV.columns t.succ) (inputs i a) =
      (factors c).edge 0 0 i i * (factors c).vertex i 0 0 ^ 2 *
        (factors c).leg 0 i (a 0) * (factors c).leg 0 i (a 1) := by
  let J := factors c
  have left (j : I) :
      J.leg 0 j (inputs i a (WDVV.labels t.succ (.inl 0))) *
        J.leg 0 j (inputs i a (WDVV.labels t.succ (.inl 1))) =
        (if j = i then 1 else 0) * J.leg 0 j (a t) := by
    fin_cases t <;> exact congrArg (· * _) (flag_leg c i j)
  have right (j : I) :
      J.leg 0 j (inputs i a (WDVV.labels t.succ (.inr 0))) *
        J.leg 0 j (inputs i a (WDVV.labels t.succ (.inr 1))) =
        (if j = i then 1 else 0) * J.leg 0 j (a t.rev) := by
    fin_cases t
    · exact congrArg (· * _) (flag_leg c i j)
    · exact (mul_comm _ _).trans (congrArg (· * _) (flag_leg c i j))
  rw [bridge_four c hn]
  dsimp only [J] at left right
  simp only [left, right, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases (show t = 0 ∨ t = 1 by fin_cases t <;> decide) with rfl | rfl
  · rw [show (0 : Fin 2).rev = 1 from rfl]
    ring
  · rw [show (1 : Fin 2).rev = 0 from rfl]
    ring

abbrev markedPsi (s : Fin 4) :=
  oneVertex 0 (Fin 4) WDVV.stableArity 0 (Pi.single s 1)

private theorem branch_psi (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (i : I) (a : Fin 2 → I → NovikovSeries D K) (t : Fin 2) :
    (factors c).stratumCoefficient (markedPsi (Fin.castAdd 2 t)) (inputs i a) =
      (factors c).vertex i 0 0 * (factors c).leg 1 i (Pi.single i 1) *
        (factors c).leg 0 i (a 0) * (factors c).leg 0 i (a 1) := by
  rw [markedPsi, corolla_coefficient]
  · have hp : ∀ t : Fin 2, (Pi.single (Fin.castAdd 2 t) 1 : Fin 4 → ℕ) =
        ![if t = 0 then 1 else 0, if t = 1 then 1 else 0, 0, 0] := by decide +kernel
    rw [hp]
    rcases (show t = 0 ∨ t = 1 by fin_cases t <;> decide) with rfl | rfl <;>
      simp only [Fin.prod_univ_four, inputs, Matrix.cons_val, Fin.reduceEq, if_true, if_false,
        flag_leg, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, mul_assoc]
  · simpa [kappaDegree, Pi.single_apply] using hn

/-- In the moving Novikov ring each channel separating the new branches cancels
the cotangent on one of them. This calculation includes the diagonal loop entry. -/
theorem branch_cancel (c : Certified D E N g h R T) (hn : 1 ≤ N) (i : I)
    (a : Fin 2 → I → NovikovSeries D K) (t : Fin 2) :
    (factors c).stratumCoefficient (markedPsi (Fin.castAdd 2 t)) (inputs i a) +
      (factors c).stratumCoefficient (WDVV.columns t.succ) (inputs i a) = 0 := by
  rw [branch_psi c hn, mixed_channel c hn]
  have hc := rational_tail_cancellation c i (Pi.single i 1)
  simp only [flag_leg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hc
  linear_combination ((factors c).vertex i 0 0 * (factors c).leg 0 i (a 0) *
    (factors c).leg 0 i (a 1)) * hc

private theorem smooth_unmarked (c : Certified D E N g h R T) (κ : ℕ+ →₀ ℕ)
    (hp : kappaDegree κ ≤ N) (a : Fin 2 → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (oneVertex 0 _ WDVV.stableArity κ 0) (inputs i a)) =
      (factors c).stratumCoefficient (oneVertex 1 _ stable κ 0) a := by
  have e₄ : (![0,0,0,0] : Fin 4 → ℕ) = 0 := by funext s; fin_cases s <;> rfl
  have e₂ : (![0,0] : Fin 2 → ℕ) = 0 := by funext s; fin_cases s <;> rfl
  have hsm := smooth c κ 0 0 (by simpa only [add_zero] using hp) a
  rw [e₄, e₂] at hsm
  exact hsm

/-- The complete fundamental coefficient after contracting the ordered flags. -/
theorem fundamental_sewing (c : Certified D E N g h R T) (a : Fin 2 → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (fundamental 0 _ WDVV.stableArity) (inputs i a)) =
      (factors c).stratumCoefficient (fundamental 1 _ stable) a :=
  smooth_unmarked c 0 (by simp [kappaDegree]) a

private theorem old_psi (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) (t : Fin 2) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (markedPsi (Fin.natAdd 2 t)) (inputs i a)) = (factors c).stratumCoefficient (psi t) a := by
  rcases (show t = 0 ∨ t = 1 by fin_cases t <;> decide) with rfl | rfl
  · have e₄ : (![0,0,1,0] : Fin 4 → ℕ) = Pi.single (Fin.natAdd 2 (0 : Fin 2)) 1 := by
      funext s; fin_cases s <;> rfl
    have e₂ : (![1,0] : Fin 2 → ℕ) = Pi.single 0 1 := by funext s; fin_cases s <;> rfl
    have hsm := smooth c 0 1 0 (by simpa [kappaDegree] using hn) a
    rw [e₄, e₂] at hsm
    exact hsm
  · have e₄ : (![0,0,0,1] : Fin 4 → ℕ) = Pi.single (Fin.natAdd 2 (1 : Fin 2)) 1 := by
      funext s; fin_cases s <;> rfl
    have e₂ : (![0,1] : Fin 2 → ℕ) = Pi.single 1 1 := by funext s; fin_cases s <;> rfl
    have hsm := smooth c 0 0 1 (by simpa [kappaDegree] using hn) a
    rw [e₄, e₂] at hsm
    exact hsm

/-- Contraction of all eight four-point divisor terms gives exactly the four surviving
divisors on the elliptic normalization. -/
theorem divisor_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) :
    let J := factors c
    (∑ i, project D E (h i) *
      (J.stratumCoefficient (kappaGenerator 0 _ WDVV.stableArity 1) (inputs i a) +
        (∑ s, J.stratumCoefficient (markedPsi s) (inputs i a)) +
        ∑ t, J.stratumCoefficient (WDVV.columns t) (inputs i a))) =
      J.stratumCoefficient (kappaGenerator 1 _ stable 1) a +
        (J.stratumCoefficient (psi 0) a + J.stratumCoefficient (psi 1) a) +
        J.stratumCoefficient tail a := by
  let J := factors c
  let k (i : I) := J.stratumCoefficient (kappaGenerator 0 _ WDVV.stableArity 1) (inputs i a)
  let p (i : I) (j : Fin 4) := J.stratumCoefficient (markedPsi j) (inputs i a)
  let b (i : I) (t : Fin 3) := J.stratumCoefficient (WDVV.columns t) (inputs i a)
  change (∑ i, project D E (h i) * (k i + (∑ s, p i s) + ∑ t, b i t)) = _
  have hc (i : I) : k i + (∑ s, p i s) + ∑ t, b i t =
      k i + (p i 2 + p i 3) + b i 0 := by
    rw [Fin.sum_univ_four, Fin.sum_univ_three]
    have h₀ : p i 0 + b i 1 = 0 := branch_cancel c hn i a 0
    have h₁ : p i 1 + b i 2 = 0 := branch_cancel c hn i a 1
    linear_combination h₀ + h₁
  have hk : (∑ i, project D E (h i) * k i) = J.stratumCoefficient
      (kappaGenerator 1 _ stable 1) a :=
    smooth_unmarked c (Finsupp.single 1 1) (by simpa [kappaDegree] using hn) a
  have h₂ : (∑ i, project D E (h i) * p i 2) = J.stratumCoefficient (psi 0) a :=
    old_psi c hn a 0
  have h₃ : (∑ i, project D E (h i) * p i 3) = J.stratumCoefficient (psi 1) a :=
    old_psi c hn a 1
  simp only [hc, mul_add, Finset.sum_add_distrib, hk, h₂, h₃]
  rw [show (∑ i, project D E (h i) * b i 0) = J.stratumCoefficient tail a from
    joint_channel c hn a]

end AxiomaticGW.GKM.GiventalEllipticTwoCoefficients
