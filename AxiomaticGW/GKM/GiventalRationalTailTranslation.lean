/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailDecorations
public import Mathlib.Algebra.MvPolynomial.Rename

/-! # Self-pullback of translated rational-tail vertices

A simultaneous forgetful pushforward with positive input indices produces only
positive kappa indices. The entire dimension-truncated translation therefore
extends from a rational tail, including its old cotangent powers and the
metric weight of its submitted packet.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailTranslation
open ForgottenCotangentProducts GiventalTranslationPolynomial GiventalTranslatedVertexPrecision
open GiventalRationalTailDecorations PsiBoundaryExpansion
open scoped TensorProduct

private theorem merge_positive {l v : List ℕ} {b : ℕ} (hl : ∀ i ∈ l, 0 < i) (hb : 0 < b)
    (hv : v ∈ merge l b) : ∀ i ∈ v, 0 < i := by
  induction l generalizing v b with
  | nil =>
    obtain rfl := List.mem_singleton.mp hv
    intro i hi
    simpa only [List.mem_singleton.mp hi] using hb
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht (i) (hi : i ∈ l) := hl i (List.mem_cons_of_mem _ hi)
    rcases List.mem_append.mp hv with old | grouped
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp old
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha
      · exact ih ht hb hw i hi
    · exact ih ht (by omega) grouped

/-- Grouping initially positive forgotten indices never produces a zero kappa index. -/
theorem terms_positive {l v : List ℕ} (hl : ∀ i ∈ l, 0 < i) (hv : v ∈ terms l) :
    ∀ i ∈ v, 0 < i := by
  induction l generalizing v with
  | nil =>
    obtain rfl := List.mem_singleton.mp hv
    simp only [List.not_mem_nil, false_implies, implies_true]
  | cons a l ih =>
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp hv
    exact merge_positive (ih (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)) hw)
      (hl a List.mem_cons_self) hv

variable {K : Type*} [CommRing K] [Algebra ℚ K]

omit [Algebra ℚ K] in
private theorem evaluate_groups {A : Type*} [CommRing A] [Algebra K A] (x : ℕ → A)
    (ls : List (List ℕ)) :
    MvPolynomial.aeval x (polynomial (MvPolynomial.X : ℕ → MvPolynomial ℕ K) ls) =
      polynomial x ls := by
  simp only [polynomial, map_list_sum, List.map_map, Function.comp_def,
    ForgottenCotangentProducts.value, map_list_prod,
    MvPolynomial.aeval_X]
  rfl

/-- Two evaluations of the literal vertex polynomial agree whenever they agree at
positive indices, even if their values at zero differ. -/
theorem vertex_congr_positive {A : Type*} [CommRing A] [Algebra K A]
    (d : ℕ) (t : ℕ → K) (x y : ℕ → A) (h : ∀ j : ℕ+, x j = y j) :
    MvPolynomial.aeval x (vertexPolynomial d t) = MvPolynomial.aeval y (vertexPolynomial d t) := by
  simp only [vertexPolynomial, layer, MvPolynomial.algebraMap_apply, map_sum, map_mul, map_prod,
    MvPolynomial.aeval_C, evaluate_groups]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  apply h ⟨j, terms_positive (l := List.ofFn fun i ↦ (f i).val + 1) ?_ hv j hj⟩
  intro n hn
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hn
  exact Nat.succ_pos _

/-- The same finite vertex polynomial in strictly positive kappa variables. -/
def positiveVertex (d : ℕ) (t : ℕ → K) : MvPolynomial ℕ+ K :=
  MvPolynomial.aeval (fun n ↦ match n with
    | 0 => 0
    | m + 1 => MvPolynomial.X ⟨m + 1, Nat.succ_pos _⟩) (vertexPolynomial d t)

/-- Including the positive variables gives back the complete original polynomial. -/
theorem rename_positiveVertex (d : ℕ) (t : ℕ → K) :
    MvPolynomial.rename (fun n : ℕ+ ↦ n.val) (positiveVertex d t) = vertexPolynomial d t := by
  rw [positiveVertex, MvPolynomial.comp_aeval_apply]
  apply Eq.trans ?_ (MvPolynomial.aeval_X_left_apply _)
  apply vertex_congr_positive
  rintro ⟨(_ | n), hn⟩
  · exact (Nat.not_lt_zero _ hn).elim
  · exact MvPolynomial.rename_X _ _

variable {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I)
    (P : PsiClasses C) (B : GluingForgetfulCompatibility F N) (Q : ForgetfulSquareCompatibility U F)
    (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    {T S : Type} [Fintype T] [Fintype S] {g : ℕ}

/-- The tail polynomial includes its cotangent at each original flag, the attaching
flag among them, and every translation layer allowed by the stable dimension. -/
def tailPolynomial (t : ℕ → K) (p : Option T → ℕ) : MvPolynomial (Option T ⊕ ℕ+) K :=
  cotangents K p *
    MvPolynomial.rename Sum.inr (positiveVertex (StableArity.dimension 0 (Option T)) t)

include F N Q Kψ hK H in
/-- Evaluating the extendible tail polynomial gives the actual simultaneous
forgetful-pushforward vertex. No geometric kappa-zero identity is used. -/
theorem evaluate_tailPolynomial (t : ℕ → K) (k : StableArity 0 (Option T)) (p : Option T → ℕ) :
    evaluate U P k (tailPolynomial t p) = fullVertex U P t 0 (Option T) k p := by
  rw [tailPolynomial, map_mul, evaluate_cotangents,
    GiventalTranslatedVertexEvaluation.full_vertex U F N P Kψ Q hK H]
  congr 1
  let d := StableArity.dimension 0 (Option T)
  have eq := congrArg (MvPolynomial.aeval (P.kappa U 0 _ k)) (rename_positiveVertex d t)
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval₂Hom] at eq
  unfold evaluate
  rw [MvPolynomial.aeval_rename]
  exact eq

include F B Q Kψ hK H in
/-- The whole scalar-weighted translated vertex extends along this boundary
as a single ambient class. -/
theorem full_extension (t : ℕ → K) (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (p : Option T → ℕ) (w : K) :
    ∃ x : C.H (0 + g) (T ⊕ S), C.separating 0 g T S k s x =
      (w • fullVertex U P t 0 (Option T) k p) ⊗ₜ[K] (1 : C.H g (Option S)) := by
  obtain ⟨f, hf⟩ := extension U F P B Q Kψ hK H k s
  refine ⟨f (w • tailPolynomial t p), ?_⟩
  rw [hf, map_smul, evaluate_tailPolynomial U F N P Q Kψ hK H]

include F B Q Kψ hK H in
/-- The signed normal class acts on the original full tail vertex and an
independent main-vertex class. -/
theorem self_full (t : ℕ → K) (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (p : Option T → ℕ) (w : K) (a : C.H g (Option S)) :
    let z := (w • fullVertex U P t 0 (Option T) k p) ⊗ₜ[K] a
    C.separating 0 g T S k s (F.push 0 g T S k s z) =
      -(P.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option T)) ⊗ₜ[K] P.psi g _ s none) * z := by
  simpa only [map_smul, evaluate_tailPolynomial U F N P Q Kψ hK H] using
    self_pullback U F P B Q Kψ hK H k s (w • tailPolynomial t p) a


section Packet
open GiventalNovikovJet GiventalNovikovEdge
variable {Dg A ι : Type*} [AddCancelCommMonoid Dg] [DecidableEq Dg] [CommRing A] [Algebra ℚ A]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Dg} {E n : ℕ}
    {metric inverseMetric : ι → NovikovSeries D A} {cal : ℕ → Matrix ι ι (NovikovSeries D A)}
    {shift : ℕ → ι → NovikovSeries D A}
local instance : Algebra ℚ (Coefficients D A E) := rationalAlgebra D A E
variable {C' : StableCurveCohomology (Coefficients D A E)} {I' : StableCurveIntegration C'}
    (U' : ForgetfulPushforward C' I') (F' : SeparatingPushforward C' I')
    (N' : NonseparatingPushforward C' I') (P' : PsiClasses C')
    (B' : GluingForgetfulCompatibility F' N')
    (Q' : ForgetfulSquareCompatibility U' F') (K' : PsiForgetFormula P')
    (hK' : TailCompatible K' F' N') (H' : TailForgetCompatible C')

/-- The entire geometric vertex of a submitted colour, multiplied by the graph
engine's coefficient at the empty kappa monomial. -/
def packetVertex (c : Certified D E n metric inverseMetric cal shift) (i : ι)
    {l : ℕ} {V : Type} [Fintype V] (s : StableArity l V) (p : V → ℕ) : C'.H l V :=
  (GiventalNovikovGraphAction.factors c).vertex i l 0 •
    fullVertex U' P' (fun j ↦ project D E (shift j i)) l V s p

/-- The empty kappa coefficient is exactly the original moving metric times the
inverse metric to the vertex genus. -/
theorem packetVertex_weight (c : Certified D E n metric inverseMetric cal shift) (i : ι)
    {l : ℕ} {V : Type} [Fintype V] (s : StableArity l V) (p : V → ℕ) :
    packetVertex U' P' c i s p = (project D E (metric i) * project D E (inverseMetric i) ^ l) •
      fullVertex U' P' (fun j ↦ project D E (shift j i)) l V s p := by
  simp only [packetVertex, GiventalNovikovGraphAction.factors,
    GiventalGraphAction.translation_zero, mul_one]

include F' N' Q' K' hK' H' in
/-- The packet polynomial whose monomial coefficients are the graph engine's
vertex factors evaluates to the very same coloured geometric vertex. -/
theorem packetVertex_evaluation (c : Certified D E n metric inverseMetric cal shift) (i : ι)
    {l : ℕ} {V : Type} [Fintype V] (s : StableArity l V) (p : V → ℕ) :
    P'.monomial l V s p * MvPolynomial.eval₂Hom (algebraMap (Coefficients D A E) (C'.H l V))
      (P'.kappa U' l V s) (GiventalTranslatedVertexEvaluation.packetPolynomial
        metric inverseMetric shift E (StableArity.dimension l V) l i) =
      packetVertex U' P' c i s p := by
  rw [packetVertex_weight]
  exact GiventalTranslatedVertexEvaluation.packet_evaluation U' F' N' P' K' Q' hK' H'
    metric inverseMetric shift i s p

include F' B' Q' K' hK' H' in
/-- Self-intersection for two literal, independently coloured, full translated
vertices of the same certified packet. The edge factor can be contracted with
this equality in the finite-energy ring before taking curve coefficients. -/
theorem self_packet (c : Certified D E n metric inverseMetric cal shift) (i j : ι)
    (k : StableArity 0 (Option T)) (s : StableArity g (Option S))
    (p : Option T → ℕ) (q : Option S → ℕ) :
    let z := packetVertex U' P' c i k p ⊗ₜ[Coefficients D A E] packetVertex U' P' c j s q
    C'.separating 0 g T S k s (F'.push 0 g T S k s z) =
      -(P'.psi 0 _ k none ⊗ₜ[Coefficients D A E] (1 : C'.H g (Option S)) +
        (1 : C'.H 0 (Option T)) ⊗ₜ[Coefficients D A E] P'.psi g _ s none) * z :=
  self_full U' F' N' P' B' Q' K' hK' H' (fun l ↦ project D E (shift l i)) k s p
    ((GiventalNovikovGraphAction.factors c).vertex i 0 0) (packetVertex U' P' c j s q)

end Packet

end AxiomaticGW.GKM.GiventalRationalTailTranslation
