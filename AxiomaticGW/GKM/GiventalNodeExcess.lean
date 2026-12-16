/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalActionTensor
public import AxiomaticGW.GKM.GiventalNovikovInverse
public import AxiomaticGW.CohFT.Tautological

/-! # Excess at a retained node of the Givental graph

At a node common to a graph and a boundary pullback, the normal line contributes
the negative sum of its cotangent classes. Multiplying the mixed edge by that
normal class and adding the undecorated inverse metric recovers contraction of
the two cut legs, through the available total cotangent degree. All moving
coefficients multiply before extracting a curve class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNodeExcess
open PowerSeries Finset.HasAntidiagonal GiventalNovikovJet GiventalNovikovEdge

variable {A L : Type*} [CommRing A] [CommRing L]

/-- Evaluate a homogeneous two-flag coefficient in the two actual cotangent classes.
The additive map can extract a specified Novikov class after weighting the full graph. -/
def flagPart (w : A →+ L) (x y : L) (f : ℕ → ℕ → A) (d : ℕ) : L :=
  ∑ t ∈ antidiagonal d, w (f t.1 t.2) * x ^ t.1 * y ^ t.2

private theorem flagSum_part (w : A →+ L) (x y : L) (f : ℕ → ℕ → A) (d : ℕ) :
    flagPart w x y (fun p q ↦ coeff q (coeff p (GiventalMetricEdge.flagSum A *
      PowerSeries.mk (fun a ↦ PowerSeries.mk (f a))))) (d + 1) =
        (x + y) * flagPart w x y f d := by
  let F : PowerSeries (PowerSeries A) := PowerSeries.mk (fun a ↦ PowerSeries.mk (f a))
  change (∑ t ∈ antidiagonal (d + 1), w (coeff t.2 (coeff t.1 ((X + C X) * F))) *
    x ^ t.1 * y ^ t.2) = _
  simp only [add_mul, map_add, Finset.sum_add_distrib]
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'
    (f := fun t ↦ w (coeff t.2 (coeff t.1 (C X * F))) * x ^ t.1 * y ^ t.2)]
  simp only [coeff_zero_X_mul, coeff_succ_X_mul, coeff_C_mul, map_zero, zero_mul,
    zero_add, F, coeff_mk, flagPart, Finset.mul_sum, pow_succ]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro t _ <;> ring

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
  {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K}

/-- The two legs on the normalization, contracted with its moving inverse metric. -/
def cutLegs (D : EffectiveCurveMonoid B) (E : ℕ) (g h : ι → NovikovSeries D K)
    (R : ℕ → Matrix ι ι (NovikovSeries D K)) (i j : ι) (p q : ℕ) : Coefficients D K E :=
  ∑ k, inverseLeg D E g h R p i k * project D E (h k) * inverseLeg D E g h R q j k

private theorem normal_coeff (c : Certified D E N g h R T) (p q : ℕ) (hd : p + q ≤ N)
    (i j : ι) :
    coeff q (coeff p (GiventalMetricEdge.flagSum (Coefficients D K E) *
      PowerSeries.mk (fun a ↦ PowerSeries.mk (fun b ↦ edge D E g h R a b i j)))) =
        (if p + q = 0 ∧ i = j then project D E (h i) else 0) - cutLegs D E g h R i j p q := by
  let F := GiventalJet.Certified.matrixSeries (fun n ↦ (R n).map (project D E))
  have hF (n : ℕ) (_ : n ≤ N) : GiventalJet.matrixCoeff F n = (R n).map (project D E) := by
    funext k l
    exact coeff_mk _ _
  rw [division_eq_inverse c F hF p q hd i j]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inverseLeg_eq_inverse c F hF p (by omega), inverseLeg_eq_inverse c F hF q (by omega)]

/-- In every available positive cotangent degree the two cut legs contract to the
mixed edge times the first Chern class of the boundary normal line. -/
theorem cutLegs_succ (c : Certified D E N g h R T) (w : Coefficients D K E →+ L)
    (x y : L) (i j : ι) (d : ℕ) (hd : d + 1 ≤ N) :
    flagPart w x y (cutLegs D E g h R i j) (d + 1) =
      -(x + y) * flagPart w x y (fun p q ↦ edge D E g h R p q i j) d := by
  rw [neg_mul, ← flagSum_part]
  unfold flagPart
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have hs : t.1 + t.2 = d + 1 := Finset.mem_antidiagonal.mp ht
  dsimp only
  rw [normal_coeff c _ _ (hs.trans_le hd), if_neg (by omega), zero_sub, map_neg,
    neg_mul, neg_mul, neg_neg]

/-- The sum of all sectors through the supplied dimension, with no normal term at
order zero. At a common edge use the two branch psi classes for `x` and `y`. -/
theorem sewing_through (c : Certified D E N g h R T) (w : Coefficients D K E →+ L)
    (x y : L) (i j : ι) (d : ℕ) (hd : d ≤ N) :
    (∑ n ∈ Finset.range (d + 1), flagPart w x y (cutLegs D E g h R i j) n) =
      w (if i = j then project D E (h i) else 0) -
        (x + y) * ∑ n ∈ Finset.range d, flagPart w x y (fun p q ↦ edge D E g h R p q i j) n := by
  induction d with
  | zero =>
    have hc := normal_coeff c 0 0 (Nat.zero_le _) i j
    simp only [GiventalMetricEdge.flagSum, add_mul, map_add, coeff_zero_X_mul,
      coeff_C_mul, zero_add, true_and] at hc
    have he := sub_eq_zero.mp hc.symm
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, mul_zero, sub_zero, flagPart, Finset.Nat.antidiagonal_zero,
      pow_zero, mul_one, he]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih (by omega), cutLegs_succ c w x y i j d hd,
      Finset.sum_range_succ]
    ring

/-- Select the requested curve only after multiplying the node by the weight of the
remaining decorated graph. This additive map also applies to a tensor-product target. -/
def curveWeight [Algebra K L] (β : {b // b ∈ D.bounded E}) (v : Coefficients D K E) :
    Coefficients D K E →+ L :=
  (algebraMap K L).toAddMonoidHom.comp
    ((GiventalNovikovGraphAction.coeffAtLinear β).toAddMonoidHom.comp (AddMonoidHom.mulLeft v))

private theorem rectangular (w : A →+ L) (x y : L) (f : ℕ → ℕ → A) (d : ℕ)
    (vanishes : ∀ p q, d < p + q → x ^ p * y ^ q = 0) :
    (∑ n ∈ Finset.range (d + 1), flagPart w x y f n) =
      ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1), w (f p q) * x^p * y^q := by
  classical
  let box := Finset.range (d + 1) ×ˢ Finset.range (d + 1)
  let term (t : ℕ × ℕ) := w (f t.1 t.2) * x ^ t.1 * y ^ t.2
  have slice (n : ℕ) (hn : n ∈ Finset.range (d + 1)) :
      antidiagonal n = box.filter (fun t ↦ t.1 + t.2 = n) := by
    ext t
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_antidiagonal]
    have := Finset.mem_range.mp hn
    omega
  calc
    _ = ∑ n ∈ Finset.range (d + 1), ∑ t ∈ box, if t.1+t.2 = n then term t else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [flagPart, slice n hn, Finset.sum_filter]
    _ = ∑ t ∈ box, term t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Finset.sum_ite_eq, Finset.mem_range]
      split
      · rfl
      · rename_i h
        change 0 = w (f t.1 t.2) * x ^ t.1 * y ^ t.2
        rw [mul_assoc, vanishes _ _ (by omega), mul_zero]
    _ = _ := Finset.sum_product' _ _ (fun p q ↦ w (f p q) * x ^ p * y ^ q)

/-- Evaluate the two independent cut-leg powers through the full boundary dimension.
Degree vanishing permits their separate truncation; all coefficients at a node are
still convolved before applying the additive output map. -/
def cutValue (w : Coefficients D K E →+ L) (x y : L) (i j : ι) (d : ℕ)
    (g h : ι → NovikovSeries D K) (R : ℕ → Matrix ι ι (NovikovSeries D K)) : L :=
  ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1),
    w (cutLegs D E g h R i j p q) * x^p * y^q

/-- Edge decorations through degree `d-1`. A further degree is supplied by its normal. -/
def edgeValue (w : Coefficients D K E →+ L) (x y : L) (i j : ι) (d : ℕ)
    (g h : ι → NovikovSeries D K) (R : ℕ → Matrix ι ι (NovikovSeries D K)) : L :=
  ∑ n ∈ Finset.range d, flagPart w x y (fun p q ↦ edge D E g h R p q i j) n

theorem cutValue_eq (c : Certified D E N g h R T) (w : Coefficients D K E →+ L)
    (x y : L) (i j : ι) (d : ℕ) (hd : d ≤ N)
    (vanishes : ∀ p q, d < p + q → x ^ p * y ^ q = 0) :
    cutValue w x y i j d g h R = w (if i = j then project D E (h i) else 0) +
      -(x + y) * edgeValue w x y i j d g h R := by
  rw [cutValue, ← rectangular _ _ _ _ _ vanishes, sewing_through c _ _ _ _ _ d hd]
  rw [edgeValue, neg_mul, sub_eq_add_neg]

open scoped TensorProduct
variable [Algebra ℚ K] {C : StableCurveCohomology K} (P : PsiClasses C)

/-- On the connected normalization both branch cotangents live on the same curve.
The two labelled half-edges of the nonseparating clutching map are `none` and
`some none`. The projection reads the coefficient of the complete weighted node. -/
theorem nonseparating (c : Certified D E N g h R T) (β : {b // b ∈ D.bounded E})
    (v : Coefficients D K E) (i j : ι) (a : ℕ) (S : Type) [Fintype S]
    (st : StableArity a (Option (Option S)))
    (hd : StableArity.dimension a (Option (Option S)) ≤ N) :
    let d := StableArity.dimension a (Option (Option S))
    let x := P.psi a _ st none
    let y := P.psi a _ st (some none)
    let w := curveWeight (L := C.H a (Option (Option S))) β v
    cutValue w x y i j d g h R = w (if i = j then project D E (h i) else 0) +
      -(x + y) * edgeValue w x y i j d g h R := by
  apply cutValue_eq c _ _ _ _ _ _ hd
  intro p q hpq
  apply C.eq_zero_of_dimension_lt _ _ st (p+q) _ _ hpq
  simpa only [smul_eq_mul, mul_one] using SetLike.mul_mem_graded
    (SetLike.pow_mem_graded p (P.psi_degree a _ st none))
    (SetLike.pow_mem_graded q (P.psi_degree a _ st (some none)))

/-- For a separating node the cotangents are pulled from the two factors. The total
source dimension bounds their product even when each component has a different genus. -/
theorem separating (c : Certified D E N g h R T) (β : {b // b ∈ D.bounded E})
    (v : Coefficients D K E) (i j : ι) (a b : ℕ) (S U : Type) [Fintype S] [Fintype U]
    (s : StableArity a (Option S)) (t : StableArity b (Option U))
    (hd : StableArity.dimension a (Option S) + StableArity.dimension b (Option U) ≤ N) :
    let d := StableArity.dimension a (Option S) + StableArity.dimension b (Option U)
    let x := P.psi a _ s none ⊗ₜ[K] (1 : C.H b (Option U))
    let y := (1 : C.H a (Option S)) ⊗ₜ[K] P.psi b _ t none
    let w := curveWeight (L := C.H a (Option S) ⊗[K] C.H b (Option U)) β v
    cutValue w x y i j d g h R = w (if i = j then project D E (h i) else 0) +
      -(x + y) * edgeValue w x y i j d g h R := by
  apply cutValue_eq c _ _ _ _ _ _ hd
  intro p q hpq
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one]
  by_cases hleft : StableArity.dimension a (Option S) < p
  · have hz : P.psi a _ s none ^ p = 0 := by
      apply C.eq_zero_of_dimension_lt _ _ s p _ _ hleft
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded p (P.psi_degree a _ s none)
    rw [hz, TensorProduct.zero_tmul]
  · have hz : P.psi b _ t none ^ q = 0 := by
      apply C.eq_zero_of_dimension_lt _ _ t q _ _ (by omega)
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded q (P.psi_degree b _ t none)
    rw [hz, TensorProduct.tmul_zero]

end AxiomaticGW.GKM.GiventalNodeExcess
