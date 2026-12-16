/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.ForgottenCotangentProducts
public import AxiomaticGW.Tautological.GraphEnumeration
public import AxiomaticGW.Tautological.StrataRealization
public import Mathlib.Data.Finsupp.Multiset

/-! # Stable-graph summation with coefficients in a rational algebra

The graph factors may take values in a truncated Novikov ring. A coefficient
can be extracted after multiplying all factors, before realizing the stratum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction
variable {K ι : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι]
variable {S : Type} [Fintype S]

/-- The sum of the indices of a kappa monomial, counted with their multiplicities. -/
def kappaDegree (κ : ℕ+ →₀ ℕ) : ℕ := κ.sum fun d m ↦ (d : ℕ) * m

private theorem merge_sum {l t : List ℕ} {b : ℕ}
    (ht : t ∈ ForgottenCotangentProducts.merge l b) : t.sum = l.sum + b := by
  induction l generalizing t b with
  | nil =>
    obtain rfl := List.mem_singleton.mp ht
    simp only [List.sum_cons, List.sum_nil, add_zero, zero_add]
  | cons a l ih =>
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      simp only [List.sum_cons, ih hu, Nat.add_assoc]
    · rw [ih h, List.sum_cons]
      omega

private theorem terms_sum {b t : List ℕ} (ht : t ∈ ForgottenCotangentProducts.terms b) :
    t.sum = b.sum := by
  induction b generalizing t with
  | nil =>
    obtain rfl := List.mem_singleton.mp ht
    rfl
  | cons a b ih =>
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp ht
    rw [merge_sum ht, ih hu, List.sum_cons, Nat.add_comm]

private theorem sum_kappa (κ : ℕ+ →₀ ℕ) :
    (κ.toMultiset.map fun x : ℕ+ ↦ (x : ℕ)).sum = kappaDegree κ := by
  refine κ.induction ?_ ?_
  · rfl
  · intro a n f _ _ ih
    have hs : (Finsupp.single a n).sum (fun (x : ℕ+) (m : ℕ) ↦ (x : ℕ) * m) = (a : ℕ) * n :=
      Finsupp.sum_single_index (Nat.mul_zero _)
    simp only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.map_add,
      Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_nsmul,
      Multiset.sum_singleton, ih, kappaDegree, Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _)
        (fun _ _ _ ↦ Nat.mul_add ..), hs, nsmul_eq_mul]
    rw [Nat.mul_comm]
    rfl

/-- If forgetting positive powers contributes to κ, every forgotten index and
the number of forgotten markings lie in the finite ranges used by the action. -/
theorem translation_bounds {b t : List ℕ} {κ : ℕ+ →₀ ℕ} (hp : ∀ x ∈ b, 1 ≤ x)
    (ht : t ∈ ForgottenCotangentProducts.terms b)
    (hκ : (t : Multiset ℕ) = κ.toMultiset.map (fun x : ℕ+ ↦ (x : ℕ))) :
    b.length ≤ kappaDegree κ ∧ ∀ x ∈ b, x ≤ kappaDegree κ := by
  have hs : b.sum = kappaDegree κ := by
    rw [← terms_sum ht, ← Multiset.sum_coe, hκ, sum_kappa]
  rw [← hs]
  exact ⟨List.length_le_sum_of_one_le b hp, fun _ hx ↦ List.le_sum_of_mem hx⟩

/-- Coefficient of one vertex kappa monomial arising from the flat-unit translation.
The ordered forgotten marks contribute their factorial, and a power b+1 pushes to index b. -/
def translation (T : ℕ → ι → K) (i : ι) (κ : ℕ+ →₀ ℕ) : K :=
  let D := kappaDegree κ
  ∑ m : Fin (D + 1), (algebraMap ℚ K (m.val.factorial : ℚ)⁻¹) *
    ∑ f : Fin m.val → Fin D,
      let b := List.ofFn (fun j ↦ (f j).val + 1)
      let groups := ForgottenCotangentProducts.terms b
      let multiplicity := groups.countP fun (l : List ℕ) ↦
        decide ((l : Multiset ℕ) = κ.toMultiset.map (fun x : ℕ+ ↦ (x : ℕ)))
      (multiplicity : K) * ∏ j, T ((f j).val + 2) i

omit [Fintype ι] in
/-- The undecorated vertex has translation coefficient one. -/
theorem translation_zero (T : ℕ → ι → K) (i : ι) : translation T i 0 = 1 := by
  simp only [translation, kappaDegree, Finsupp.sum_zero_index, Nat.reduceAdd, Finset.univ_unique,
    Fin.default_eq_zero, Fin.isValue, Fin.val_eq_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    map_one, map_zero, Multiset.map_zero, Multiset.coe_eq_zero, List.ofFn_zero,
    ForgottenCotangentProducts.terms, decide_true, List.countP_cons_of_pos, List.countP_nil,
    zero_add, one_mul, Finset.sum_singleton, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, Finset.card_singleton, one_smul]

/-- A single forgotten marking of cotangent power two has κ₁ coefficient one. -/
theorem translation_single_one {A I : Type*} [CommRing A] [Algebra ℚ A]
    (t : ℕ → I → A) (i : I) :
    translation t i (Finsupp.single 1 1) = t 2 i := by
  classical
  unfold translation
  have hd : kappaDegree (Finsupp.single 1 1) = 1 := by
    simp [kappaDegree]
  rw [hd, Fin.sum_univ_two]
  simp [Finset.univ_unique, List.ofFn_succ, Finsupp.toMultiset_single,
    ForgottenCotangentProducts.terms, ForgottenCotangentProducts.merge]

omit [Fintype ι] in
/-- A vertex translation term only uses T through one order above its retained codimension. -/
theorem translation_congr {T U : ℕ → ι → K} (i : ι) (κ : ℕ+ →₀ ℕ)
    (h : ∀ m ≤ kappaDegree κ + 1, T m = U m) : translation T i κ = translation U i κ := by
  unfold translation
  apply Finset.sum_congr rfl
  intro m _
  have ht (f : Fin m.val → Fin (kappaDegree κ)) (j) : T ((f j).val + 2) = U ((f j).val + 2) :=
    h _ (by have := (f j).isLt; omega)
  simp only [ht]

theorem jet_bounds (G : DecoratedStableGraph S) :
    (∀ v, kappaDegree (G.kappaPower v) ≤ G.codimension) ∧
    (∀ s, G.legPsiPower s ≤ G.codimension) ∧
    (∀ j, G.halfEdgePsiPower j 0 + G.halfEdgePsiPower j 1 + 1 ≤ G.codimension) := by
  constructor
  · intro v
    have h : kappaDegree (G.kappaPower v) ≤ G.kappaCodimension :=
      Finset.single_le_sum (f := fun i ↦ kappaDegree (G.kappaPower i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    unfold DecoratedStableGraph.codimension
    omega
  constructor
  · intro s
    have h : G.legPsiPower s ≤ G.legPsiCodimension :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
    unfold DecoratedStableGraph.codimension
    omega
  · intro j
    have h : ∑ i, G.halfEdgePsiPower j i ≤ G.halfEdgePsiCodimension :=
      Finset.single_le_sum (f := fun j ↦ ∑ i, G.halfEdgePsiPower j i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [Fin.sum_univ_two] at h
    have := j.isLt
    unfold DecoratedStableGraph.codimension
    omega

/-- Vertex, leg and edge factors for a finite sum through codimension N. -/
structure Factors (N : ℕ) (A ι W : Type*) where
  /-- One handle and all translations at a vertex are included in its weight. -/
  vertex : ι → ℕ → (ℕ+ →₀ ℕ) → A
  /-- The leg action on an insertion, at its prescribed ancestor power. -/
  leg : ℕ → ι → W → A
  /-- Coefficient of the two cotangent flags, with both colouring indices. -/
  edge : ℕ → ℕ → ι → ι → A
  /-- Reversing a branch exchanges both cotangent powers and endpoint indices. -/
  swap : ∀ p q, p + q + 1 ≤ N → ∀ i j, edge p q i j = edge q p j i

namespace Factors
variable {N M : ℕ} {W : Type*}

/-- Multiply all factors for a fixed assignment of idempotents. -/
def colored (J : Factors N K ι W) (G : DecoratedStableGraph S)
    (c : Fin G.graph.vertexCount → ι) (a : S → W) : K :=
  (∏ v, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
  (∏ s, J.leg (G.legPsiPower s) (c (G.graph.legVertex s)) (a s)) *
  ∏ j, J.edge (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
    (c (G.graph.endpoint j 0)) (c (G.graph.endpoint j 1))

/-- Sum all assignments and divide the raw stratum by its decorated automorphism order. -/
def coefficient (J : Factors N K ι W) (G : DecoratedStableGraph S) (a : S → W) : K :=
  algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ * ∑ c, J.colored G c a

private theorem branch_cases (b : Fin 2 ≃ Fin 2) :
    (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 0) := by
  revert b
  decide

omit [Algebra ℚ K] [Fintype ι] in
private theorem colored_iso (J : Factors N K ι W) {G H : DecoratedStableGraph S} (φ : G.Iso H)
    (hd : G.codimension ≤ N) (c : Fin H.graph.vertexCount → ι) (a : S → W) :
    J.colored G (c ∘ φ.graphIso.vertexEquiv) a = J.colored H c a := by
  have hκ (v) : H.kappaPower (φ.graphIso.vertexEquiv v) = G.kappaPower v :=
    Finsupp.ext (φ.kappaPower_comm v)
  unfold colored
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Fintype.prod_equiv φ.graphIso.vertexEquiv
      intro v
      simp only [Function.comp_apply, φ.graphIso.genus_comm, hκ]
    · apply Finset.prod_congr rfl
      intro s _
      simp only [Function.comp_apply, φ.graphIso.legVertex_comm, φ.legPsiPower_comm]
  · apply Fintype.prod_equiv φ.graphIso.edgeEquiv
    intro j
    have h0 := φ.halfEdgePsiPower_comm j 0
    have h1 := φ.halfEdgePsiPower_comm j 1
    simp only [Function.comp_apply, φ.graphIso.endpoint_comm]
    rcases branch_cases (φ.graphIso.branchEquiv j) with ⟨b0, b1⟩ | ⟨b0, b1⟩
    · simp only [b0, b1] at h0 h1 ⊢
      rw [h0, h1]
    · simp only [b0, b1] at h0 h1 ⊢
      rw [h0, h1]
      exact J.swap _ _ (((jet_bounds G).2.2 j).trans hd) _ _

/-- Graph isomorphisms preserve the sum, including changes of branch orientation. -/
theorem coefficient_iso (J : Factors N K ι W) {G H : DecoratedStableGraph S} (φ : G.Iso H)
    (hd : G.codimension ≤ N) (a : S → W) : J.coefficient G a = J.coefficient H a := by
  unfold coefficient
  rw [φ.automorphismCount_eq]
  congr 1
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr φ.graphIso.vertexEquiv.symm (Equiv.refl ι))
  intro c
  exact (colored_iso J φ hd c a).symm

/-- Coefficient on the isomorphism class, extended by zero above the packet's order. -/
def stratumCoefficient (J : Factors N K ι W) {g : ℕ} (x : TautologicalStratum g S)
    (a : S → W) : K :=
  Quotient.liftOn x (fun G ↦ if G.1.codimension ≤ N then J.coefficient G.1 a else 0)
    fun G H h ↦ by
      obtain ⟨φ⟩ := h
      by_cases hd : G.1.codimension ≤ N
      · simp only [← φ.codimension_eq, if_pos hd, coefficient_iso J φ hd]
      · simp only [← φ.codimension_eq, if_neg hd]

variable {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}

/-- Realize the sum after evaluating each complete graph coefficient in the target scalars. -/
def graphClass (J : Factors N K ι W) (out : K → L) (g : ℕ) (Z : StrataRealization C g S)
    (a : S → W) : C.H g S := by
  classical
  exact ∑ x ∈ TautologicalStratum.boundedStrata S g N,
    out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x)

/-- Any jet covering the stable dimension realizes as a sum over exactly that dimension bound. -/
theorem class_at_dimension (J : Factors N K ι W) (out : K → L)
    {g : ℕ} (h : StableArity g S) (hd : StableArity.dimension g S ≤ N)
    (Z : StrataRealization C g S) (a : S → W) :
    J.graphClass out g Z a =
      ∑ x ∈ @TautologicalStratum.boundedStrata S _ (Classical.decEq S) g
          (StableArity.dimension g S),
        out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x) := by
  classical
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (TautologicalStratum.mem_boundedStrata _ _ _ _).mpr
      (((TautologicalStratum.mem_boundedStrata _ _ _ _).mp hx).trans hd)
  · intro x _ hx
    have hv := lt_of_not_ge (fun hd ↦ hx ((TautologicalStratum.mem_boundedStrata _ _ _ _).mpr hd))
    rw [C.eq_zero_of_dimension_lt g S h x.codimension _ (Z.map_basis_degree x) hv, smul_zero]

/-- Sums through the dimension agree when their realized graph coefficients agree there.
This allows extraction of a Novikov coefficient after the complete graph product. -/
theorem graphClass_congr (J : Factors N K ι W) {K' : Type*} [CommRing K'] [Algebra ℚ K']
    (J' : Factors M K' ι W) (out : K → L) (out' : K' → L) {g : ℕ} (h : StableArity g S)
    (hN : StableArity.dimension g S ≤ N) (hM : StableArity.dimension g S ≤ M)
    (Z : StrataRealization C g S) (a : S → W)
    (hc : ∀ G : DecoratedStableGraph S, G.codimension ≤ StableArity.dimension g S →
      out (J.coefficient G a) = out' (J'.coefficient G a)) :
    J.graphClass out g Z a = J'.graphClass out' g Z a := by
  classical
  rw [class_at_dimension J out h hN, class_at_dimension J' out' h hM]
  apply Finset.sum_congr rfl
  intro x hx
  have hd := (TautologicalStratum.mem_boundedStrata _ _ _ _).mp hx
  apply congrArg (fun c : L ↦ c • Z.map (StrataModule.basis x))
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ _ at hd
    change out (if G.1.codimension ≤ N then _ else _) = out' (if G.1.codimension ≤ M then _ else _)
    rw [if_pos (hd.trans hN), if_pos (hd.trans hM)]
    exact hc _ hd

end Factors
end AxiomaticGW.GKM.GiventalGraphAction
