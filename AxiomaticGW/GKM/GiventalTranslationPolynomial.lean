/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum
public import AxiomaticGW.GKM.GiventalTranslationFactorial
public import Mathlib.Algebra.MvPolynomial.Basic

/-! # The kappa polynomial of a Givental vertex translation

A homogeneous graph coefficient can be read from the simultaneous forgetful
polynomial in independent kappa variables. The factorial and every repeated
output monomial are those of the vertex coefficients used by the packet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslationPolynomial
open ForgottenCotangentProducts GiventalGraphAction MvPolynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Contribution of exactly `m` forgotten marks with positive kappa indices at most `d`.
The index `j+1` uses the supplied translation coefficient at cotangent power `j+2`. -/
def layer (d m : ℕ) (t k : ℕ → A) : A :=
  algebraMap ℚ A (m.factorial : ℚ)⁻¹ * ∑ f : Fin m → Fin d,
    (∏ j, t ((f j).val + 2)) * polynomial k (terms (List.ofFn (fun j ↦ (f j).val + 1)))

omit [Algebra ℚ A] in
private theorem value_X (l : List ℕ) :
    value (MvPolynomial.X : ℕ → MvPolynomial ℕ A) l =
      monomial ((l : Multiset ℕ).toFinsupp) 1 := by
  induction l with
  | nil => simp only [value, List.map_nil, List.prod_nil, Multiset.coe_nil,
      Multiset.toFinsupp_zero, monomial_zero', map_one]
  | cons a l ih =>
    change X a * value X l = _
    rw [ih, X, monomial_mul, one_mul]
    apply congrArg (fun u : ℕ →₀ ℕ ↦ monomial u (1 : A))
    change Finsupp.single a 1 + (l : Multiset ℕ).toFinsupp =
      Multiset.toFinsupp ({a} + (l : Multiset ℕ))
    rw [Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

omit [Algebra ℚ A] in
/-- A coefficient of the universal geometric polynomial counts the actual occurrences
of the corresponding kappa monomial, including repeats from successive forgetting. -/
theorem coeff_polynomial_X (α : Multiset ℕ) (ls : List (List ℕ)) :
    coeff α.toFinsupp (polynomial (MvPolynomial.X : ℕ → MvPolynomial ℕ A) ls) =
      (ls.countP (fun l : List ℕ ↦ decide ((l : Multiset ℕ) = α)) : A) := by
  induction ls with
  | nil => simp only [polynomial, List.map_nil, List.sum_nil, coeff_zero, List.countP_nil,
      Nat.cast_zero]
  | cons l ls ih =>
    change coeff α.toFinsupp (value X l + polynomial X ls) = _
    rw [coeff_add, ih, value_X, coeff_monomial]
    by_cases he : (l : Multiset ℕ) = α
    · simp only [he, if_true, decide_true, List.countP_cons,
        Nat.cast_add, Nat.cast_one, add_comm]
    · have hne : (l : Multiset ℕ).toFinsupp ≠ α.toFinsupp :=
        fun h ↦ he (Multiset.toFinsupp.injective h)
      simp only [hne, he, if_false, decide_false, List.countP_cons, Bool.false_eq_true,
        add_zero, zero_add]

/-- The finite polynomial in the independent kappa classes associated to a colour. -/
def vertexPolynomial (d : ℕ) (t : ℕ → A) : MvPolynomial ℕ A :=
  ∑ m : Fin (d + 1), layer d m.val (fun j ↦ C (t j)) X

/-- The graph engine's literal translation coefficient is the coefficient of its
kappa monomial in the finite vertex polynomial. -/
theorem coeff_vertexPolynomial {ι : Type*} (T : ℕ → ι → A) (i : ι) (κ : ℕ+ →₀ ℕ) :
    coeff (κ.toMultiset.map (fun j : ℕ+ ↦ (j : ℕ))).toFinsupp
      (vertexPolynomial (kappaDegree κ) (fun n ↦ T n i)) = translation T i κ := by
  unfold vertexPolynomial translation
  rw [coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [layer, MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_sum]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro f _
  rw [← map_prod, coeff_C_mul, coeff_polynomial_X, mul_comm]

private def wordWeight {d m : ℕ} (t : ℕ → A) (κ : ℕ+ →₀ ℕ) (f : Fin m → Fin d) : A :=
  let ls := terms (List.ofFn fun j ↦ (f j).val + 1)
  let n := ls.countP fun l : List ℕ ↦ decide ((l : Multiset ℕ) = κ.toMultiset.map (·.val))
  (n : A) * ∏ j, t ((f j).val + 2)

private theorem coeff_layer (d m : ℕ) (t : ℕ → A) (κ : ℕ+ →₀ ℕ) :
    coeff (κ.toMultiset.map (·.val)).toFinsupp (layer d m (fun j ↦ C (t j)) X) =
      algebraMap ℚ A (m.factorial : ℚ)⁻¹ * ∑ f : Fin m → Fin d, wordWeight t κ f := by
  rw [layer, MvPolynomial.algebraMap_apply, coeff_C_mul, coeff_sum]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro f _
  rw [← map_prod, coeff_C_mul, coeff_polynomial_X, mul_comm]
  rfl

omit [Algebra ℚ A] in
private theorem wordWeight_bounds {d m : ℕ} (t : ℕ → A) (κ : ℕ+ →₀ ℕ) (f : Fin m → Fin d)
    (h : wordWeight t κ f ≠ 0) : m ≤ kappaDegree κ ∧ ∀ j, (f j).val < kappaDegree κ := by
  let b := List.ofFn fun j ↦ (f j).val + 1
  have hn : (terms b).countP (fun l : List ℕ ↦ decide ((l : Multiset ℕ) =
      κ.toMultiset.map (·.val))) ≠ 0 := by
    intro hz
    apply h
    change (↑((terms b).countP _) : A) * _ = 0
    rw [hz, Nat.cast_zero, zero_mul]
  obtain ⟨v, hv, he⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hn)
  have hb : ∀ u ∈ b, 1 ≤ u := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact Nat.le_add_left 1 _
  have bounds := translation_bounds hb hv (of_decide_eq_true he)
  refine ⟨?_, fun j ↦ ?_⟩
  · simpa only [b, List.length_ofFn] using bounds.1
  · exact bounds.2 ((f j).val + 1) (List.mem_ofFn.mpr ⟨j, rfl⟩)

/-- A single vertex polynomial covers every kappa exponent within the packet order.
Increasing that order cannot alter the smaller graph's finite translation coefficient. -/
theorem coeff_vertexPolynomial_of_le {ι : Type*} (T : ℕ → ι → A) (i : ι)
    (κ : ℕ+ →₀ ℕ) (d : ℕ) (hd : kappaDegree κ ≤ d) :
    coeff (κ.toMultiset.map (·.val)).toFinsupp (vertexPolynomial d (fun n ↦ T n i)) =
      translation T i κ := by
  rw [← coeff_vertexPolynomial T i κ, vertexPolynomial, vertexPolynomial, coeff_sum, coeff_sum]
  symm
  let t := fun n ↦ T n i
  let k := kappaDegree κ
  let e : Fin (k + 1) → Fin (d + 1) := Fin.castLE (Nat.succ_le_succ hd)
  apply Fintype.sum_of_injective e (fun _ _ h ↦ Fin.ext (congrArg (fun z : Fin (d + 1) ↦ z.val) h))
  · intro m hm
    rw [coeff_layer]
    have hz (f : Fin m.val → Fin d) : wordWeight t κ f = 0 := by
      by_contra hn
      exact hm ⟨⟨m.val, Nat.lt_succ_of_le (wordWeight_bounds t κ f hn).1⟩, rfl⟩
    change _ * (∑ f : Fin m.val → Fin d, wordWeight t κ f) = 0
    simp only [hz, Finset.sum_const_zero, mul_zero]
  · intro m
    simp only [coeff_layer]
    apply congrArg (_ * ·)
    let lift : (Fin m.val → Fin k) → (Fin m.val → Fin d) := fun f j ↦ Fin.castLE hd (f j)
    apply Fintype.sum_of_injective lift
    · intro f g h
      funext j
      exact Fin.ext (congrArg (fun z : Fin d ↦ z.val) (congrFun h j))
    · intro f hf
      by_contra hn
      obtain ⟨_, h⟩ := wordWeight_bounds t κ f hn
      exact hf ⟨fun j ↦ ⟨(f j).val, h j⟩, rfl⟩
    · intro f
      rfl

/-- The finite translation at a vertex splits into the two independently translated
vertices when its kappa classes split additively. Both factorials are recovered from
the original ordered forgetful sum, including all repeated powers. -/
theorem layer_split (d m : ℕ) (t k h : ℕ → A) :
    layer d m t (fun j ↦ k j + h j) =
      ∑ ij ∈ Finset.antidiagonal m, layer d ij.1 t k * layer d ij.2 t h := by
  unfold layer
  simp_rw [GiventalTranslationSplitting.polynomial_split]
  rw [GiventalTranslationFactorial.weighted_placements m (fun x : Fin d ↦ x.val + 1)
    (fun x ↦ t (x.val + 2)) (fun L R ↦ polynomial k (terms L) * polynomial h (terms R))]
  apply Finset.sum_congr rfl
  intro ij _
  rw [mul_mul_mul_comm (algebraMap ℚ A _) _ (algebraMap ℚ A _) _]
  apply congrArg ((algebraMap ℚ A (ij.1.factorial : ℚ)⁻¹ *
    algebraMap ℚ A (ij.2.factorial : ℚ)⁻¹) * ·)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Evaluation at any two sets of geometric kappa classes recovers the independently
translated component layers through the same total marking bound. -/
theorem eval_vertexPolynomial (d : ℕ) (t k h : ℕ → A) :
    MvPolynomial.eval (fun j ↦ k j + h j) (vertexPolynomial d t) =
      ∑ m : Fin (d + 1), ∑ ij ∈ Finset.antidiagonal m.val, layer d ij.1 t k * layer d ij.2 t h := by
  unfold vertexPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← layer_split]
  let ev := MvPolynomial.eval (fun j ↦ k j + h j)
  have transport (ls : List (List ℕ)) :
      ev (polynomial X ls) = polynomial (fun j ↦ k j + h j) ls := by
    simp only [ev, polynomial, map_list_sum, List.map_map, Function.comp_def, value,
      map_list_prod, MvPolynomial.eval_X]
    rfl
  change ev _ = _
  simp only [layer, map_mul, map_sum, map_prod, MvPolynomial.algebraMap_apply,
    show ∀ x : A, ev (C x) = x from fun x ↦ MvPolynomial.eval_C x, transport]

end AxiomaticGW.GKM.GiventalTranslationPolynomial
