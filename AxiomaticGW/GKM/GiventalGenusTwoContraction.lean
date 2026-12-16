/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum
public import AxiomaticGW.Tautological.Fixtures.AdmcyclesGenusTwo

/-! # Unmarked genus-two contractions on the eight codimension-two columns

The linear test gives each raw graph a rational mass. The factors supply
the decorated automorphism divisor. A branch decoration breaks the swap
symmetry, so the cotangent-decorated loop carries no factor of one half.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoContraction

open GiventalGraphAction AdmcyclesGenusTwo DecoratedStableGraph

variable {A ι W : Type*} [CommRing A] [Algebra ℚ A] (J : Factors 2 A ι W)

/-- Smooth genus two, the two one-loop terms, and the double loop. -/
def oneVertex (mass : Fin 8 → ℚ) (i : ι) : A :=
  let m := algebraMap ℚ A
  m (mass 0) * J.vertex i 2 (Finsupp.single 2 1) +
  m (mass 1) * J.vertex i 2 (Finsupp.single 1 2) +
  m (mass 4 / 2) * (J.vertex i 1 (Finsupp.single 1 1) * J.edge 0 0 i i) +
  m (mass 5) * (J.vertex i 1 0 * J.edge 1 0 i i) +
  m (mass 7 / 8) * (J.vertex i 0 0 * J.edge 0 0 i i ^ 2)

/-- The two decorated bridges and the rational loop joined to an elliptic vertex. -/
def twoVertices (mass : Fin 8 → ℚ) (i j : ι) : A :=
  let m := algebraMap ℚ A
  m (mass 2) * (J.vertex i 1 (Finsupp.single 1 1) * J.vertex j 1 0 * J.edge 0 0 i j) +
  m (mass 3) * (J.vertex i 1 0 * J.vertex j 1 0 * J.edge 1 0 i j) +
  m (mass 6 / 2) * (J.vertex i 0 0 * J.vertex j 1 0 * (J.edge 0 0 i i * J.edge 0 0 i j))

private def rep : Fin 8 → DecoratedStableGraph (Fin 0) :=
  ![toDecoration graph0Candidate graph0Valid graph0Exponents,
    toDecoration graph1Candidate graph1Valid graph1Exponents,
    toDecoration graph2Candidate graph2Valid graph2Exponents,
    toDecoration graph3Candidate graph3Valid graph3Exponents,
    toDecoration graph4Candidate graph4Valid graph4Exponents,
    toDecoration graph5Candidate graph5Valid graph5Exponents,
    toDecoration graph6Candidate graph6Valid graph6Exponents,
    toDecoration graph7Candidate graph7Valid graph7Exponents]

private theorem genus (r : Fin 8) : (rep r).graph.totalGenus = 2 := by
  fin_cases r <;> decide +kernel

private theorem rep_eq (r : Fin 8) : TautologicalStratum.mk (rep r) (genus r) = columns r := by
  fin_cases r <;> rfl

private def symmetry : Fin 8 → ℕ := ![1, 1, 1, 1, 2, 1, 2, 8]

private theorem symmetry_eq (r : Fin 8) : (rep r).automorphismCount = symmetry r := by
  simp only [rep, toDecoration_eq_mk]
  fin_cases r <;> decide +kernel

-- Evaluate products at the actual vertex and edge counts without
-- expanding the enumeration of a dependent finite type.
private def product : {n : ℕ} → (Fin n → A) → A
  | 0, _ => 1
  | 1, f => f 0
  | 2, f => f 0 * f 1
  | _ + 3, f => ∏ i, f i

omit [Algebra ℚ A] in
private theorem product_eq {n : ℕ} (f : Fin n → A) : product f = ∏ i, f i := by
  match n with
  | 0 => rw [product, Finset.univ_eq_empty, Finset.prod_empty]
  | 1 => rw [product, Fin.prod_univ_one]
  | 2 => rw [product, Fin.prod_univ_two]
  | _ + 3 => rfl

private def color {n : ℕ} (i j : ι) (v : Fin n) : ι := if v.val = 0 then i else j

private def term (G : DecoratedStableGraph (Fin 0)) (i j : ι) : A :=
  let c := color (n := G.graph.vertexCount) i j
  product (fun v ↦ J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
  product (fun e ↦ J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
    (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1)))

private def κ (x y : ℕ) := kappaVector 2 ![x,y]

omit [Algebra ℚ A] in
private theorem term_eq (r : Fin 8) (i j : ι) : term J (rep r) i j =
    ![J.vertex i 2 (κ 0 1) * 1,
      J.vertex i 2 (κ 2 0) * 1,
      J.vertex i 1 (κ 1 0) * J.vertex j 1 (κ 0 0) * J.edge 0 0 i j,
      J.vertex i 1 (κ 0 0) * J.vertex j 1 (κ 0 0) * J.edge 1 0 i j,
      J.vertex i 1 (κ 1 0) * J.edge 0 0 i i,
      J.vertex i 1 (κ 0 0) * J.edge 1 0 i i,
      J.vertex i 0 (κ 0 0) * J.vertex j 1 (κ 0 0) * (J.edge 0 0 i i * J.edge 0 0 i j),
      J.vertex i 0 (κ 0 0) * (J.edge 0 0 i i * J.edge 0 0 i i)] r := by
  simp only [rep, toDecoration_eq_mk]
  fin_cases r <;> rfl

private theorem κ_one (m : ℕ) : κ m 0 = Finsupp.single 1 m := by
  have h : ∀ i : ℕ+, 2 < i.val → (Finsupp.single 1 m : ℕ+ →₀ ℕ) i = 0 :=
    fun i hi ↦ Finsupp.single_eq_of_ne (show i ≠ 1 by
      intro he
      subst i
      exact (by decide : ¬ 2 < (1 : ℕ+).val) hi)
  rw [← kappaVector_truncate 2 _ h]
  apply congrArg (kappaVector 2)
  funext i
  fin_cases i <;> simp +decide only [Finsupp.single_apply, ↓reduceIte] <;> rfl

private theorem κ_two : κ 0 1 = Finsupp.single 2 1 := by
  have h : ∀ i : ℕ+, 2 < i.val → (Finsupp.single 2 1 : ℕ+ →₀ ℕ) i = 0 :=
    fun _ hi ↦ Finsupp.single_eq_of_ne (ne_of_gt hi)
  rw [← kappaVector_truncate 2 _ h]
  apply congrArg (kappaVector 2)
  funext i
  fin_cases i <;> simp only [Finsupp.single_apply] <;> decide +kernel

variable [Fintype ι] (a : Fin 0 → W) (mass : Fin 8 → ℚ)

omit [Algebra ℚ A] in
private theorem sum_colored (r : Fin 8) :
    ∑ c, J.colored (rep r) c a =
    if (rep r).graph.vertexCount = 1 then ∑ i, term J (rep r) i i
    else ∑ i, ∑ j, term J (rep r) i j := by
  have h (i j : ι) :
      J.colored (rep r) (color i j) a = term J (rep r) i j := by
    simp only [Factors.colored, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      term, product_eq]
  have one {n : ℕ} (hn : n = 1) (f : (Fin n → ι) → A) :
      ∑ c, f c = ∑ i, f (color i i) := by
    subst n
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
    intro c
    apply congrArg f
    funext v
    fin_cases v
    rfl
  have two {n : ℕ} (hn : n = 2) (f : (Fin n → ι) → A) :
      ∑ c, f c = ∑ i, ∑ j, f (color i j) := by
    subst n
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (finTwoArrowEquiv ι)
    intro c
    apply congrArg f
    funext v
    fin_cases v <;> rfl
  have size : (rep r).graph.vertexCount = 1 ∨ (rep r).graph.vertexCount = 2 := by
    fin_cases r <;> decide +kernel
  split_ifs with hr
  · rw [one hr]
    simp only [h]
  · rw [two (size.resolve_left hr)]
    simp only [h]

private theorem weighted (r : Fin 8) :
    algebraMap ℚ A (mass r) * J.stratumCoefficient (columns r) a =
      algebraMap ℚ A (mass r / symmetry r) *
        (if (rep r).graph.vertexCount = 1 then ∑ i, term J (rep r) i i
         else ∑ i, ∑ j, term J (rep r) i j) := by
  have hd := columns_codimension r
  rw [← rep_eq, TautologicalStratum.codimension_mk] at hd
  rw [← rep_eq]
  change _ * (if (rep r).codimension ≤ 2 then J.coefficient (rep r) a else 0) = _
  rw [if_pos hd.le, Factors.coefficient, symmetry_eq, ← mul_assoc, ← map_mul, div_eq_mul_inv,
    sum_colored]

/-- Evaluate the complete unmarked codimension-two action against arbitrary
raw test masses, retaining the ordered colors on every separating graph. -/
theorem contract :
    ∑ r, algebraMap ℚ A (mass r) * J.stratumCoefficient (columns r) a =
      ∑ i, (oneVertex J mass i + ∑ j, twoVertices J mass i j) := by
  have hv (r : Fin 8) : (rep r).graph.vertexCount = ![1,1,2,2,1,1,2,1] r := by
    fin_cases r <;> rfl
  have hm (r : Fin 8) : mass r =
      ![mass 0, mass 1, mass 2, mass 3, mass 4, mass 5, mass 6, mass 7] r := by
    fin_cases r <;> rfl
  simp only [weighted, hv, term_eq, κ_one, κ_two, symmetry, oneVertex, twoVertices]
  conv_lhs =>
    enter [2, r]
    rw [hm]
  norm_num [Fin.sum_univ_succ, Finset.mul_sum, Finset.sum_add_distrib, pow_two]
  ac_rfl

end AxiomaticGW.GKM.GiventalGenusTwoContraction
