/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.HomogeneousSpecialization

/-! # Integer character degrees in the localized equivariant coefficient field

Both tangent characters have complex degree one. A homogeneous fraction has
the numerator degree minus the denominator degree. Nonzero homogeneous
fractions have unique degree independently of presentation. Arbitrary rational
functions in this field need not be homogeneous.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EquivariantCoefficients
open MvPolynomial

/-- Homogeneity in the two torus characters, allowing negative degrees and zero. -/
def CharacterDegree (k : ℤ) (f : Coefficient) : Prop :=
  f = 0 ∨ ∃ (a b : Polynomial) (l m : ℕ), a.IsHomogeneous l ∧ b.IsHomogeneous m ∧
    embed b ≠ 0 ∧ (l : ℤ) - m = k ∧ f = embed a / embed b

namespace CharacterDegree

theorem zero (k : ℤ) : CharacterDegree k 0 := Or.inl rfl

theorem polynomial {p : Polynomial} {n : ℕ} (h : p.IsHomogeneous n) :
    CharacterDegree n (embed p) := by
  refine Or.inr ⟨p, 1, n, 0, h, isHomogeneous_one _ _, ?_, by simp only [Nat.cast_zero, sub_zero],
    ?_⟩
  · rw [map_one]
    exact one_ne_zero
  · rw [map_one, div_one]

theorem rational (q : ℚ) : CharacterDegree 0 (q : Coefficient) := by
  rw [← embed_C]
  exact polynomial (isHomogeneous_C (σ := Fin 2) q)

theorem first : CharacterDegree 1 x := polynomial (isHomogeneous_X (R := ℚ) (0 : Fin 2))
theorem second : CharacterDegree 1 y := polynomial (isHomogeneous_X (R := ℚ) (1 : Fin 2))

theorem unique {k t : ℤ} {f : Coefficient} (hf : f ≠ 0)
    (h : CharacterDegree k f) (h' : CharacterDegree t f) : k = t := by
  obtain h | ⟨a, b, l, m, ha, hb, hbn, rfl, hf₁⟩ := h
  · exact (hf h).elim
  obtain h | ⟨c, d, n, p, hc, hd, hdn, rfl, hf₂⟩ := h'
  · exact (hf h).elim
  have he : a * d = c * b := by
    apply IsFractionRing.injective Polynomial Coefficient
    simpa only [map_mul] using (div_eq_div_iff hbn hdn).mp (hf₁.symm.trans hf₂)
  have hn : a * d ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp hz with h | h
    · exact hf (by rw [hf₁, h, map_zero, zero_div])
    · exact hdn (by rw [h, map_zero])
  have hdeg := (ha.mul hd).inj_right (he ▸ hc.mul hb) hn
  omega

theorem neg {k : ℤ} {f : Coefficient} (h : CharacterDegree k f) : CharacterDegree k (-f) := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hn, hk, rfl⟩ := h
  · simpa only [neg_zero] using zero k
  · exact Or.inr ⟨-a, b, l, m, ha.neg, hb, hn, hk, by rw [map_neg, neg_div]⟩

theorem add {k : ℤ} {f g : Coefficient} (h : CharacterDegree k f) (h' : CharacterDegree k g) :
    CharacterDegree k (f + g) := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hbn, hk, rfl⟩ := h
  · simpa only [zero_add] using h'
  obtain rfl | ⟨c, d, n, p, hc, hd, hdn, hk', rfl⟩ := h'
  · rw [add_zero]
    exact Or.inr ⟨a, b, l, m, ha, hb, hbn, hk, rfl⟩
  have hh : n + m = l + p := by omega
  refine Or.inr ⟨a*d+c*b, b*d, l+p, m+p, (ha.mul hd).add (hh ▸ hc.mul hb), hb.mul hd,
    by rw [map_mul]; exact mul_ne_zero hbn hdn, by omega, ?_⟩
  rw [map_add, map_mul, map_mul, map_mul]
  rw [div_add_div _ _ hbn hdn, mul_comm (embed b) (embed c)]

theorem sub {k : ℤ} {f g : Coefficient} (h : CharacterDegree k f) (h' : CharacterDegree k g) :
    CharacterDegree k (f - g) := sub_eq_add_neg f g ▸ h.add h'.neg

theorem mul {k t : ℤ} {f g : Coefficient} (h : CharacterDegree k f) (h' : CharacterDegree t g) :
    CharacterDegree (k+t) (f*g) := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hbn, rfl, rfl⟩ := h
  · rw [zero_mul]
    exact zero _
  obtain rfl | ⟨c, d, n, p, hc, hd, hdn, rfl, rfl⟩ := h'
  · rw [mul_zero]
    exact zero _
  exact Or.inr ⟨a*c, b*d, l+n, m+p, ha.mul hc, hb.mul hd,
    by rw [map_mul]; exact mul_ne_zero hbn hdn, by omega,
    by rw [map_mul, map_mul, div_mul_div_comm]⟩

/-- Taking a natural power multiplies the character degree by the exponent. -/
theorem pow {k : ℤ} {f : Coefficient} (h : CharacterDegree k f) (n : ℕ) :
    CharacterDegree ((n : ℤ) * k) (f ^ n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero, Rat.cast_one] using rational 1
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul, pow_succ] using ih.mul h

theorem inv {k : ℤ} {f : Coefficient} (h : CharacterDegree k f) : CharacterDegree (-k) f⁻¹ := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hbn, rfl, rfl⟩ := h
  · rw [inv_zero]
    exact zero _
  by_cases han : embed a = 0
  · rw [han, zero_div, inv_zero]
    exact zero _
  exact Or.inr ⟨b, a, m, l, hb, ha, han, by omega, inv_div ..⟩

theorem div {k t : ℤ} {f g : Coefficient} (h : CharacterDegree k f) (h' : CharacterDegree t g) :
    CharacterDegree (k-t) (f/g) := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul h'.inv

theorem sum {ι : Type*} (s : Finset ι) {k : ℤ} {a : ι → Coefficient}
    (h : ∀ i ∈ s, CharacterDegree k (a i)) : CharacterDegree k (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {w : ι → ℤ} {a : ι → Coefficient}
    (h : ∀ i ∈ s, CharacterDegree (w i) (a i)) :
    CharacterDegree (∑ i ∈ s, w i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty, Rat.cast_one] using rational 1
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A homogeneous negative-weight function with a regular ordinary value is identically zero. -/
theorem negative_regular {k : ℤ} {f : Coefficient} {q : ℚ}
    (h : CharacterDegree k f) (hk : k < 0) (hs : Specializes f q) : f = 0 := by
  obtain h | ⟨a, b, l, m, ha, hb, hn, rfl, rfl⟩ := h
  · exact h
  rw [eq_zero_of_negative_degree ha hb (by omega) hn hs, map_zero, zero_div]

/-- For a regular homogeneous function of degree zero the ordinary value is the entire function. -/
theorem constant_regular {f : Coefficient} {q : ℚ} (h : CharacterDegree 0 f)
    (hs : Specializes f q) : f = (q : Coefficient) := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hn, hk, rfl⟩ := h
  · have h0 : Specializes (0 : Coefficient) 0 := by
      exact ⟨0,1, by rw [map_one]; exact one_ne_zero, by rw [map_zero, zero_div],
        by rw [map_zero, zero_div]⟩
    rw [hs.unique h0, Rat.cast_zero]
  · have he : l = m := by omega
    subst l
    exact eq_constant_of_homogeneous ha hb hn hs

/-- A regular function of nonnegative character degree is represented by a homogeneous
polynomial of that exact degree, including when its original presentation has a pole. -/
theorem regular_polynomial {k : ℕ} {f : Coefficient} {q : ℚ}
    (h : CharacterDegree k f) (hs : Specializes f q) :
    ∃ p : Polynomial, p.IsHomogeneous k ∧ f = embed p := by
  obtain rfl | ⟨a, b, l, m, ha, hb, hn, hk, rfl⟩ := h
  · exact ⟨0, isHomogeneous_zero _ _ _, (map_zero embed).symm⟩
  obtain ⟨n, d, hd, he, _⟩ := hs
  have hl : l = k + m := by omega
  obtain ⟨hp, hv⟩ := homogeneous_regular_polynomial (hl ▸ ha) hb hn hd he.symm
  exact ⟨_, hp, hv⟩

/-- A nonzero character degree forces the ordinary value of a regular fraction to vanish. -/
theorem regular_value_zero {k : ℤ} {f : Coefficient} {q : ℚ}
    (h : CharacterDegree k f) (hk : k ≠ 0) (hs : Specializes f q) : q = 0 := by
  cases k with
  | negSucc n =>
    have hf := h.negative_regular (by omega) hs
    simpa only [map_zero] using
      hs.unique (specializes_of_eq_polynomial 0 (hf.trans (map_zero _).symm))
  | ofNat n =>
    obtain ⟨p, hp, hf⟩ := h.regular_polynomial hs
    have hn : 0 ≠ n := fun hn ↦ hk (by rw [← hn]; rfl)
    have hz := hp.coeff_eq_zero (d := 0) (by simpa only [map_zero] using hn)
    have eq := hs.unique (specializes_of_eq_polynomial p hf)
    change q = MvPolynomial.eval (0 : Fin 2 → ℚ) p at eq
    simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hz] using eq

end CharacterDegree
end AxiomaticGW.GKM.EquivariantCoefficients
