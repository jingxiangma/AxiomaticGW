/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTranslatedVertexSewing

/-! # Dimension bounds for geometric vertex translations

Forgetting a marking of cotangent power `b + 1` leaves degree `b`, in
addition to the degrees at all the old markings. A surviving translated
vertex has at most as many forgotten points as its remaining dimension.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslatedVertexPrecision
open ForgottenCotangentProducts

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- Degree of the actual successive pushforward, for arbitrary old cotangents
and any ordered list of forgotten powers. -/
theorem push_degree {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S)
    (k : S → ℕ) (t : List ℕ) :
    push U P g S s k t ∈ (C.H g S).degree ((∑ j, k j) + t.sum) := by
  induction t generalizing S with
  | nil => simpa only [push, List.sum_nil, Nat.add_zero] using P.monomial_degree g S s k
  | cons b t ih =>
    apply U.push_degree
    have h := ih s.option (fun j : Option S ↦ j.elim (b + 1) k)
    have e : (∑ j : Option S, j.elim (b + 1) k) = b + 1 + ∑ j, k j := by
      rw [Fintype.sum_option]
      rfl
    rwa [e, show b + 1 + (∑ j, k j) + t.sum = (∑ j, k j) + (b :: t).sum + 1 by
      rw [List.sum_cons]; omega] at h

/-- If a word of input exponents contributes, its length and each individual
index fit in the dimension left by the marked cotangent powers. -/
theorem word_bounds {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S)
    (k : S → ℕ) {m d : ℕ} (f : Fin m → Fin d)
    (hv : push U P g S s k (List.ofFn fun j ↦ (f j).val + 1) ≠ 0) :
    (∑ j, k j) + m ≤ StableArity.dimension g S ∧
      ∀ j, (∑ i, k i) + (f j).val + 1 ≤ StableArity.dimension g S := by
  let l := List.ofFn fun j ↦ (f j).val + 1
  have hd : (∑ j, k j) + l.sum ≤ StableArity.dimension g S := by
    by_contra! e
    exact hv (C.eq_zero_of_dimension_lt g S s _ _ (push_degree U P s k l) e)
  have hs : l.sum = (∑ j, (f j).val) + m := by
    simp only [l, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  constructor
  · omega
  · intro j
    have he : (f j).val + 1 ≤ l.sum := by
      rw [show l.sum = ∑ i, ((f i).val + 1) from List.sum_ofFn]
      exact Finset.single_le_sum (f := fun i ↦ (f i).val + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    omega

open GiventalTranslatedVertexSewing
open scoped TensorProduct

/-- A homogeneous translation layer vanishes when its forgotten marks already
use more dimension than is available after the old cotangents. -/
theorem vertex_zero {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S)
    (k : S → ℕ) (d m : ℕ) (t : ℕ → K) (hm : StableArity.dimension g S < (∑ i, k i) + m) :
    vertex U P d m t g S s k = 0 := by
  unfold vertex weighted
  rw [Finset.sum_eq_zero, smul_zero]
  intro f _
  rw [show push U P g S s k (List.ofFn fun j ↦ (f j).val + 1) = 0 from
    by_contra fun hn ↦ hm.not_ge (word_bounds U P s k f hn).1, smul_zero]

/-- Enlarging the allowed exponent alphabet beyond the vertex dimension leaves
each geometric translation layer unchanged. -/
theorem vertex_window {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S)
    (k : S → ℕ) (m : ℕ) (t : ℕ → K) (d : ℕ) (hd : StableArity.dimension g S ≤ d) :
    vertex U P (StableArity.dimension g S) m t g S s k = vertex U P d m t g S s k := by
  unfold vertex weighted
  congr 1
  let lift : (Fin m → Fin (StableArity.dimension g S)) → (Fin m → Fin d) :=
    fun f j ↦ Fin.castLE hd (f j)
  apply Fintype.sum_of_injective lift
  · intro f w hh
    funext j
    exact Fin.ext (congrArg (fun z : Fin d ↦ z.val) (congrFun hh j))
  · intro f hf
    suffices hv : push U P g S s k (List.ofFn fun j ↦ (f j).val + 1) = 0 by rw [hv, smul_zero]
    by_contra hv
    have hb := (word_bounds U P s k f hv).2
    exact hf ⟨fun j ↦ ⟨(f j).val, by have := hb j; omega⟩, rfl⟩
  · intro f
    rfl

/-- The full geometric translation at one vertex, with its two finite bounds supplied
by the dimension of that vertex. -/
def fullVertex (t : ℕ → K) (g : ℕ) (S : Type) [Fintype S] (s : StableArity g S) (p : S → ℕ) :
    C.H g S :=
  ∑ m ∈ Finset.range (StableArity.dimension g S + 1), vertex U P (StableArity.dimension g S)
    m t g S s p

private theorem sum_layers {V : Type*} [AddCommMonoid V] (f : ℕ × ℕ → V) (n l r : ℕ)
    (h : l + r ≤ n) (hz : ∀ p, l < p.1 ∨ r < p.2 → f p = 0) :
    (∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m, f p) =
      ∑ i ∈ Finset.range (l + 1), ∑ j ∈ Finset.range (r + 1), f (i,j) := by
  let box := Finset.range (l + 1) ×ˢ Finset.range (r + 1)
  have maps (p : ℕ × ℕ) (hp : p ∈ box) : p.1 + p.2 ∈ Finset.range (n + 1) := by
    simp only [box, Finset.mem_product, Finset.mem_range] at hp
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_product']
  change _ = ∑ p ∈ box, f p
  rw [← Finset.sum_fiberwise_of_maps_to maps f]
  apply Finset.sum_congr rfl
  intro m _
  symm
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  · intro p hp he
    apply hz
    have e := Finset.mem_antidiagonal.mp hp
    simp only [Finset.mem_filter, box, Finset.mem_product, Finset.mem_range, e, and_true] at he
    omega

variable (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (Kψ : PsiForgetFormula P) (Q : ForgetfulSquareCompatibility U F)
    (hK : PsiBoundaryExpansion.TailCompatible Kψ F N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C)
    (B : GluingForgetfulCompatibility F N) (J : ForgetfulSeparatingComposition U F)

section Separating
include F N Kψ Q hK H B J
/-- At a separating node the dimension-complete translated vertex factors into the
two independently dimension-complete vertices. The test class on the ordered boundary
is arbitrary. All old labelled cotangent powers are retained on their own components. -/
theorem separating_full (t : ℕ → K) {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (q : StableArity h (Option T)) (p : S ⊕ T → ℕ)
    (z : C.H g (Option S) ⊗[K] C.H h (Option T)) :
    fullVertex U P t (g + h) _ (s.separating q) p * F.push g h S T s q z =
      F.push g h S T s q
        ((fullVertex U P t g _ s (PsiClasses.separatingLeftPowers p) ⊗ₜ[K]
          fullVertex U P t h _ q (PsiClasses.separatingRightPowers p)) * z) := by
  let l := StableArity.dimension g (Option S)
  let r := StableArity.dimension h (Option T)
  let n := StableArity.dimension (g + h) (S ⊕ T)
  have dims : l + r + 1 = n := StableArity.dimension_separating s q
  have hdim : l + r ≤ n := by omega
  have hl : StableArity.dimension g (Option S) ≤ n := (Nat.le_add_right l r).trans hdim
  have hr : StableArity.dimension h (Option T) ≤ n := (Nat.le_add_left r l).trans hdim
  let L (i : ℕ) := vertex U P n i t g _ s (PsiClasses.separatingLeftPowers p)
  let R (j : ℕ) := vertex U P n j t h _ q (PsiClasses.separatingRightPowers p)
  have hz (b : ℕ × ℕ) (hb : l < b.1 ∨ r < b.2) : L b.1 ⊗ₜ[K] R b.2 = 0 := by
    rcases hb with hl | hr
    · rw [show L b.1 = 0 from vertex_zero U P s _ n _ t (by dsimp [l] at hl; omega),
        TensorProduct.zero_tmul]
    · rw [show R b.2 = 0 from vertex_zero U P q _ n _ t (by dsimp [r] at hr; omega),
        TensorProduct.tmul_zero]
  unfold fullVertex
  rw [Finset.sum_mul]
  simp_rw [GiventalTranslatedVertexSewing.separating U F N P Kψ Q hK H B J]
  rw [← map_sum, ← Finset.sum_mul]
  apply congrArg (F.push g h S T s q)
  apply congrArg (· * z)
  change (∑ m ∈ Finset.range (n + 1), ∑ ij ∈ Finset.antidiagonal m, L ij.1 ⊗ₜ[K] R ij.2) = _
  rw [sum_layers _ n l r hdim hz, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [vertex_window U P s _ i t n hl, vertex_window U P q _ j t n hr]

/-- Class equality before integration, whenever the cup-product pairing on the
normalization separates classes. -/
theorem separating_pullback (t : ℕ → K) {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (q : StableArity h (Option T)) (p : S ⊕ T → ℕ)
    (dual : Function.Injective (fun x : C.H g (Option S) ⊗[K] C.H h (Option T) ↦
      fun z ↦ I.tensorIntegral g h _ _ s q (x * z))) :
    C.separating g h S T s q (fullVertex U P t (g + h) _ (s.separating q) p) =
      fullVertex U P t g _ s (PsiClasses.separatingLeftPowers p) ⊗ₜ[K]
        fullVertex U P t h _ q (PsiClasses.separatingRightPowers p) := by
  apply dual
  funext z
  dsimp only
  rw [← F.integrate_mul_push, separating_full U P F N Kψ Q hK H B J, F.integrate_push]

end Separating

variable (Jh : ForgetfulNonseparatingComposition U N)
include F N Kψ Q hK H B Jh

/-- An ordered nonseparating normalization keeps all old powers and all forgotten points. -/
theorem handle_layer (d m : ℕ) (t : ℕ → K) (g : ℕ) (S : Type) [Fintype S]
    (s : StableArity (g + 1) S) (p : S → ℕ) (z : C.H g (Option (Option S))) :
    vertex U P d m t (g + 1) S s p * N.push g S s z =
      N.push g S s (vertex U P d m t g _ (StableArity.double_option_iff.mpr s)
        (PsiClasses.nonseparatingPowers p) * z) := by
  simp only [vertex, weighted, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum,
    GiventalTranslatedCorolla.handle U F N P Kψ Q hK H B Jh]

/-- The full vertex on the normalization uses its own smaller dimension for both
the number of translation markings and the exponent at each such marking. -/
theorem handle_full (t : ℕ → K) (g : ℕ) (S : Type) [Fintype S] (s : StableArity (g + 1) S)
    (p : S → ℕ) (z : C.H g (Option (Option S))) :
    fullVertex U P t (g + 1) S s p * N.push g S s z =
      N.push g S s (fullVertex U P t g _ (StableArity.double_option_iff.mpr s)
        (PsiClasses.nonseparatingPowers p) * z) := by
  let l := StableArity.dimension g (Option (Option S))
  let n := StableArity.dimension (g + 1) S
  have dims : l + 1 = n := StableArity.dimension_nonseparating s
  let u := StableArity.double_option_iff.mpr s
  let q := PsiClasses.nonseparatingPowers p
  unfold fullVertex
  rw [Finset.sum_mul]
  simp_rw [handle_layer U P F N Kψ Q hK H B Jh]
  rw [← map_sum, ← Finset.sum_mul]
  apply congrArg (N.push g S s)
  apply congrArg (· * z)
  change (∑ i ∈ Finset.range (n + 1), vertex U P n i t g _ u q) = _
  rw [← dims, Finset.sum_range_succ, vertex_zero U P u q (l + 1) (l + 1) t
    (by change l < _ + (l + 1); omega), add_zero]
  apply Finset.sum_congr rfl
  intro i _
  exact (vertex_window U P u q i t (l + 1) (Nat.le_succ l)).symm

/-- Actual pullback of the full vertex under nonseparating normalization when the
cup-product pairing separates classes there. -/
theorem handle_pullback (t : ℕ → K) (g : ℕ) (S : Type) [Fintype S] (s : StableArity (g + 1) S)
    (p : S → ℕ) (dual : Function.Injective (fun x : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (x * z))) :
    C.nonseparating g S s (fullVertex U P t (g + 1) S s p) =
      fullVertex U P t g _ (StableArity.double_option_iff.mpr s)
        (PsiClasses.nonseparatingPowers p) := by
  apply dual
  funext z
  dsimp only
  rw [← N.integrate_mul_push, handle_full U P F N Kψ Q hK H B Jh, N.integrate_push]

end AxiomaticGW.GKM.GiventalTranslatedVertexPrecision
