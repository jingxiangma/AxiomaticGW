/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementOrbits
public import AxiomaticGW.Tautological.CorollaForgetfulRealization
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometry
public import AxiomaticGW.GKM.GiventalRationalTailKappa
public import AxiomaticGW.GKM.GiventalTranslatedCorolla

/-! # Geometric evaluation of the transverse refinement of a smooth stratum

The sole new edge of a decorated corolla contributes no excess class. The old
marked cotangents stay on their labelled components. Every positive kappa factor
on the original vertex ranges independently over all vertices of its fibre.
The numbered refinement polynomial can therefore be compared to the actual
clutching pullback before integration, including its mixed monomials.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementGeometricComparison
open GiventalBoundaryLifts GiventalBoundaryContraction GiventalRefinementDecoration
open GiventalNodeFactorization GiventalRefinementTerms PsiBoundaryExpansion
open scoped TensorProduct

variable {S T : Type} [Fintype S] [Fintype T] {g h : ℕ}

/-- On a one-edge presentation, a chosen ordering of its new edge gives the
flag map contracting it to the smooth graph with the prescribed decorations. -/
def contract (G : DecoratedStableGraph S) (t : GiventalNodeOrbits.Flag G)
    (he : ∀ j, j = t.1) (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    Maps G (DecoratedStableGraph.oneVertex g S s κ d) where
  boundary := t
  input := ⟨fun b ↦ Fin.elim0 b.1, fun b ↦ Fin.elim0 b.1⟩
  paired b := Fin.elim0 b.1
  cover j := Or.inl (he j)

/-- The connected fibre over the smooth vertex contains every refinement vertex. -/
def smoothFibre {G : DecoratedStableGraph S} {s : StableArity g S} {κ : ℕ+ →₀ ℕ} {d : S → ℕ}
    (m : Maps G (DecoratedStableGraph.oneVertex g S s κ d)) : VertexMap m :=
  vertexMap m (fun t ↦ Fin.elim0 t.1)

private theorem full_fibre {G : DecoratedStableGraph S} {s : StableArity g S}
    {κ : ℕ+ →₀ ℕ} {d : S → ℕ} (m : Maps G (DecoratedStableGraph.oneVertex g S s κ d))
    (f : VertexMap m) (v : Fin 1) : f.verticesOver v = Finset.univ := by
  ext u
  simp only [VertexMap.mem_verticesOver, Finset.mem_univ, iff_true]
  exact @Subsingleton.elim (Fin 1) _ _ _

/-- The numbered contraction preserves every marking and the arithmetic genus of
the whole contracted fibre, including the loop contribution. -/
theorem contracts_to_smooth {G : DecoratedStableGraph S} {s : StableArity g S}
    {κ : ℕ+ →₀ ℕ} {d : S → ℕ} (m : Maps G (DecoratedStableGraph.oneVertex g S s κ d))
    (hg : G.graph.totalGenus = g) : ContractsTo m := by
  classical
  let f := smoothFibre m
  refine ⟨f, fun i ↦ @Subsingleton.elim (Fin 1) _ _ _, fun w ↦ ?_⟩
  have edges : f.edgesOver w = Finset.univ := by
    ext j
    simp only [VertexMap.mem_edgesOver, Finset.mem_univ, iff_true]
    exact ⟨fun ⟨i, _⟩ ↦ Fin.elim0 i, @Subsingleton.elim (Fin 1) _ _ _⟩
  have vertices := full_fibre m f w
  rw [VertexMap.arithmeticGenus, edges, vertices, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]
  exact hg

/-- The exact refinement transfer for a smooth input, for every numbering and
either choice of the new first flag. -/
theorem smooth_transfer {G : DecoratedStableGraph S} {s : StableArity g S}
    {κ : ℕ+ →₀ ℕ} {d : S → ℕ} (m : Maps G (DecoratedStableGraph.oneVertex g S s κ d))
    (f : VertexMap m) {A : Type*} [CommRing A] (x : Symbol G → A) :
    transfer m f x = (∏ i, x (.leg i) ^ d i) *
      κ.prod (fun j n ↦ (∑ v, x (.kappa v j)) ^ n) := by
  classical
  have he : m.boundary.1 ∉ Set.range m.inputEdges := fun ⟨i, _⟩ ↦ Fin.elim0 i
  simp only [transfer, monomial, excess, if_neg he, mul_one, generator, full_fibre]
  change ((∏ i, x (.leg i) ^ d i) * (∏ b : Fin 0 × Fin 2, _) *
    ∏ _ : Fin 1, κ.prod (fun j n ↦ (∑ v, x (.kappa v j)) ^ n)) = _
  simp only [Fintype.prod_empty (ι := Fin 0 × Fin 2), mul_one, Fin.prod_univ_one]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- Geometric value of the input corolla with independent positive kappa powers. -/
def smoothClass (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) : C.H g S :=
  P.monomial g S s d * κ.prod (fun j n ↦ P.kappa U g S s j.val ^ n)

/-- The actual labelled node and external cotangents and the kappa classes at
the two numbered vertices of an ordered separating refinement. -/
def separatingValue (s : StableArity g (Option S)) (t : StableArity h (Option T)) :
    Symbol (bridge s t).graph → C.H g (Option S) ⊗[K] C.H h (Option T)
  | .leg (.inl i) => P.psi g _ s (some i) ⊗ₜ[K] 1
  | .leg (.inr i) => 1 ⊗ₜ[K] P.psi h _ t (some i)
  | .flag (_, b) => if b = 0 then P.psi g _ s none ⊗ₜ[K] 1 else 1 ⊗ₜ[K] P.psi h _ t none
  | .kappa v j => if v.val = 0 then P.kappa U g _ s j.val ⊗ₜ[K] 1 else 1 ⊗ₜ[K] P.kappa U h _ t j.val

/-- Both new flags of a handle receive their literal cotangent labels on its normalization. -/
def handleValue (s : StableArity (g + 1) S) :
    Symbol (loop (StableArity.double_option_iff.mpr s)).graph → C.H g (Option (Option S))
  | .leg i => P.psi g _ (StableArity.double_option_iff.mpr s) (some (some i))
  | .flag (_, b) =>
    P.psi g _ (StableArity.double_option_iff.mpr s) (if b = 0 then none else some none)
  | .kappa _ j => P.kappa U g _ (StableArity.double_option_iff.mpr s) j.val

private theorem sep_sum (s : StableArity g (Option S)) (t : StableArity h (Option T)) (j : ℕ+) :
    (∑ v, separatingValue U P s t (.kappa v j)) =
      P.kappa U g _ s j.val ⊗ₜ[K] (1 : C.H h (Option T)) +
      (1 : C.H g (Option S)) ⊗ₜ[K] P.kappa U h _ t j.val := by
  change (∑ v : Fin 2, _) = _
  rw [Fin.sum_univ_two]
  rfl

private theorem sep_leg (s : StableArity g (Option S)) (t : StableArity h (Option T)) (i : S ⊕ T) :
    C.separating g h S T s t (P.psi (g + h) _ (s.separating t) i) =
      separatingValue U P s t (.leg i) := by
  cases i with
  | inl a => exact P.separating_psi_left g h S T s t a
  | inr b => exact P.separating_psi_right g h S T s t b

private theorem separating_of_kappa (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ)
    (m : Maps (bridge s t).graph (DecoratedStableGraph.oneVertex (g + h) _ (s.separating t) κ d))
    (f : VertexMap m)
    (hk : ∀ j : ℕ+, C.separating g h S T s t (P.kappa U (g + h) _ (s.separating t) j.val) =
      ∑ v, separatingValue U P s t (.kappa v j)) :
    C.separating g h S T s t (smoothClass U P (s.separating t) κ d) =
      transfer m f (separatingValue U P s t) := by
  simp only [smoothClass, PsiClasses.monomial, Finsupp.prod, map_mul, map_prod, map_pow,
    hk, sep_leg U P, smooth_transfer]

private theorem handle_of_kappa (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (m : Maps (loop (StableArity.double_option_iff.mpr s)).graph
      (DecoratedStableGraph.oneVertex (g + 1) _ s κ d)) (f : VertexMap m)
    (hk : ∀ j : ℕ+, C.nonseparating g S s (P.kappa U (g + 1) _ s j.val) =
      P.kappa U g _ (StableArity.double_option_iff.mpr s) j.val) :
    C.nonseparating g S s (smoothClass U P s κ d) = transfer m f (handleValue U P s) := by
  simp only [smoothClass, PsiClasses.monomial, Finsupp.prod, map_mul, map_prod, map_pow,
    hk, P.nonseparating_psi, smooth_transfer]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  change P.kappa U g _ (StableArity.double_option_iff.mpr s) j.val =
    ∑ _ : Fin 1, P.kappa U g _ (StableArity.double_option_iff.mpr s) j.val
  rw [Fin.sum_univ_one]

/-- The actual ordered bridge, contracting its only edge to the input corolla. -/
def bridgeMap (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (b : Fin 2) :
    Maps (bridge s t).graph (DecoratedStableGraph.oneVertex (g + h) _ (s.separating t) κ d) :=
  contract _ ((0 : Fin 1), b) (fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _) _ κ d

/-- The corresponding ordered contraction of the one-loop graph. -/
def handleMap (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (b : Fin 2) :
    Maps (loop (StableArity.double_option_iff.mpr s)).graph
      (DecoratedStableGraph.oneVertex (g + 1) _ s κ d) :=
  contract _ ((0 : Fin 1), b) (fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _) _ κ d

variable {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (B : GluingForgetfulCompatibility F N)

include Q Kψ hK H in
/-- On a rational tail the class-valued restriction is the formal transverse
transfer with both positive kappa distributions, with no duality hypothesis. -/
theorem rational_tail (s : StableArity 0 (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (b : Fin 2) :
    let m := bridgeMap s t κ d b
    C.separating 0 h S T s t (smoothClass U P (s.separating t) κ d) =
      transfer m (smoothFibre m) (separatingValue U P s t) := by
  apply separating_of_kappa
  intro j
  rw [sep_sum]
  exact GiventalRationalTailKappa.pullback U P Q Kψ hK H s t j.val j.2

include Q Kψ hK H in
/-- With the rational vertex in the second slot, all old labels and tensor factors
retain their submitted order. -/
theorem rational_tail_right (s : StableArity g (Option S)) (t : StableArity 0 (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (b : Fin 2) :
    let m := bridgeMap s t κ d b
    C.separating g 0 S T s t (smoothClass U P (s.separating t) κ d) =
      transfer m (smoothFibre m) (separatingValue U P s t) := by
  apply separating_of_kappa
  intro j
  rw [sep_sum]
  exact GiventalRationalTailKappa.pullback_right U P Q Kψ hK H s t j.val j.2

include Q Kψ hK H in
/-- For an elliptic corolla normalization, every positive kappa power and every
labelled cotangent is retained with its exact refinement coefficient. -/
theorem elliptic_handle (s : StableArity 1 S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (b : Fin 2) :
    let m := handleMap s κ d b
    C.nonseparating 0 S s (smoothClass U P s κ d) =
      transfer m (smoothFibre m) (handleValue U P s) := by
  apply handle_of_kappa
  intro j
  exact GiventalEllipticTwoGeometry.elliptic_kappa N P Q Kψ hK H s j.val j.2

private theorem move_factors {A E : Type*} [CommRing A] [CommRing E] (φ : E → A)
    {J : Type*} (t : Finset J) (x : J → A) (y : J → E) (n : J → ℕ)
    (hm : ∀ j z, x j * φ z = φ (y j * z)) (z : E) :
    (∏ j ∈ t, x j ^ n j) * φ z = φ ((∏ j ∈ t, y j ^ n j) * z) := by
  classical
  have pow (j : J) (n : ℕ) (z : E) : x j ^ n * φ z = φ (y j ^ n * z) := by
    induction n generalizing z with
    | zero => simp only [pow_zero, one_mul]
    | succ n ih => rw [pow_succ, mul_assoc, hm, ih, pow_succ, mul_assoc]
  induction t using Finset.induction_on generalizing z with
  | empty => simp only [Finset.prod_empty, one_mul]
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj,
      mul_assoc, ih, pow, mul_assoc]

include B in
/-- Every ordered separating boundary satisfies the refinement formula paired with
an arbitrary test class, without a nondegeneracy or a rational-vertex hypothesis. -/
theorem separating_pair (J : ForgetfulSeparatingComposition U F)
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (b : Fin 2) (z : C.H g (Option S) ⊗[K] C.H h (Option T)) :
    let m := bridgeMap s t κ d b
    I.tensorIntegral g h _ _ s t (C.separating g h S T s t
      (smoothClass U P (s.separating t) κ d) * z) =
    I.tensorIntegral g h _ _ s t (transfer m (smoothFibre m) (separatingValue U P s t) * z) := by
  dsimp only
  rw [← F.integrate_mul_push, ← F.integrate_push]
  apply congrArg (I.integrate (g + h) _ (s.separating t))
  let x (j : ℕ+) := P.kappa U (g + h) _ (s.separating t) j.val
  let y (j : ℕ+) := ∑ v, separatingValue U P s t (.kappa v j)
  have cross (j : ℕ+) (w : C.H g (Option S) ⊗[K] C.H h (Option T)) :
      x j * F.push g h S T s t w = F.push g h S T s t (y j * w) := by
    rw [show y j = _ from sep_sum U P s t j]
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul l r =>
      rw [show x j = P.kappa U (g + h) _ (s.separating t) j.val from rfl,
        J.kappa_mul_push P N B, add_mul, map_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add v w hv hw => rw [map_add, mul_add, hv, hw, mul_add, map_add]
  have mv := move_factors (F.push g h S T s t) κ.support x y (κ ·) cross z
  simp only [smoothClass, Finsupp.prod, smooth_transfer]
  rw [mul_assoc, mv, ← F.projection_formula, PsiClasses.monomial]
  simp only [map_prod, map_pow, sep_leg U P, mul_assoc, y]

include B in
/-- Every handle, at arbitrary genus, satisfies the same class comparison against
any insertion on its ordered normalization. -/
theorem handle_pair (J : ForgetfulNonseparatingComposition U N) (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (b : Fin 2) (z : C.H g (Option (Option S))) :
    let m := handleMap s κ d b
    I.integrate g _ (StableArity.double_option_iff.mpr s)
      (C.nonseparating g S s (smoothClass U P s κ d) * z) =
    I.integrate g _ (StableArity.double_option_iff.mpr s)
      (transfer m (smoothFibre m) (handleValue U P s) * z) := by
  dsimp only
  rw [← N.integrate_mul_push g S s, ← N.integrate_push g S s]
  apply congrArg (I.integrate (g + 1) S s)
  let x (j : ℕ+) := P.kappa U (g + 1) _ s j.val
  let y (j : ℕ+) := P.kappa U g _ (StableArity.double_option_iff.mpr s) j.val
  have mv := move_factors (N.push g S s) κ.support x y (κ ·)
    (fun j z ↦ J.kappa_mul_push P F B g S s j.val z) z
  have sum (j : ℕ+) : (∑ v, handleValue U P s (.kappa v j)) = y j := by
    change (∑ _ : Fin 1, y j) = y j
    rw [Fin.sum_univ_one]
  simp only [smoothClass, Finsupp.prod, smooth_transfer, sum]
  rw [mul_assoc, mv, ← N.projection_formula, PsiClasses.monomial]
  simp only [map_prod, map_pow, P.nonseparating_psi, handleValue, mul_assoc]

/-- Geometric evaluation of all rational output monomials of a numbered refinement.
The rational coefficients act through the submitted coefficient ring. -/
def decoded {G V : DecoratedStableGraph S} (m : Maps G V) (f : VertexMap m)
    {A : Type*} [CommRing A] [Algebra K A] (x : Symbol G → A) : A :=
  ∑ u ∈ (polynomial m f).support,
    (algebraMap ℚ K ((polynomial m f).coeff u)) • monomial (decorate G u) x

theorem transfer_decoded {G V : DecoratedStableGraph S} (m : Maps G V) (f : VertexMap m)
    {A : Type*} [CommRing A] [Algebra K A] (x : Symbol G → A) :
    transfer m f x = decoded (K := K) m f x := by
  letI : Algebra ℚ A := ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra
  have h := eval_as_decorations m f x
  simp only [decoded, Algebra.smul_def]
  exact h

/-- Evaluating a collected isomorphism-class sum distributes over exactly the
decoded polynomial monomials. Only the basis values on its support are needed;
the statement applies to the cut realization after the formal orbit calculation. -/
theorem collect_decoded {G V : DecoratedStableGraph S} (m : Maps G V) (f : VertexMap m)
    {A : Type*} [CommRing A] [Algebra K A] [Module ℚ A] [IsScalarTower ℚ K A]
    (L : (GiventalRefinementOrbits.MarkedClass S →₀ ℚ) →ₗ[ℚ] A) (x : Symbol G → A)
    (hL : ∀ u ∈ (polynomial m f).support,
      L (Finsupp.single (GiventalRefinementOrbits.term G m.boundary u) 1) =
        monomial (decorate G u) x) :
    L (GiventalRefinementOrbits.collect m f) = decoded (K := K) m f x := by
  classical
  rw [GiventalRefinementOrbits.collect, map_sum, decoded]
  apply Finset.sum_congr rfl
  intro u hu
  have scalar (q : GiventalRefinementOrbits.MarkedClass S) (r : ℚ) :
      Finsupp.single q r = r • Finsupp.single q 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [scalar, map_smul, hL u hu, algebraMap_smul]

/-- The orbit sum enumerates bare refinement presentations. Reading the same
incidence as a decorated presentation leaves the decoded value independent of
the chosen contraction into the smooth vertex. -/
theorem bare_decoded {G : DecoratedStableGraph S} {s : StableArity g S}
    {κ : ℕ+ →₀ ℕ} {d : S → ℕ}
    (m : Maps G (DecoratedStableGraph.oneVertex g S s κ d)) (f : VertexMap m)
    (m' : Maps (GiventalRefinementOrbits.bare G.graph) (DecoratedStableGraph.oneVertex g S s κ d))
    (f' : VertexMap m') {A : Type*} [CommRing A] [Algebra K A] (x : Symbol G → A) :
    decoded (K := K) m' f' x = decoded (K := K) m f x := by
  rw [← transfer_decoded, ← transfer_decoded, smooth_transfer, smooth_transfer]
  rfl

include B in
/-- Comparing every boundary pairing gives the actual all-genus class when the
normalization's pairing separates classes. The right side is the decoded signed
polynomial from the formal graph operation. -/
theorem separating (J : ForgetfulSeparatingComposition U F)
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (b : Fin 2)
    (dual : Function.Injective (fun x : C.H g (Option S) ⊗[K] C.H h (Option T) ↦
      fun z ↦ I.tensorIntegral g h _ _ s t (x * z))) :
    let m := bridgeMap s t κ d b
    C.separating g h S T s t (smoothClass U P (s.separating t) κ d) =
      decoded (K := K) m (smoothFibre m) (separatingValue U P s t) := by
  dsimp only
  rw [← transfer_decoded]
  apply dual
  funext z
  exact separating_pair U P B J s t κ d b z

include B in
/-- Class-valued comparison to every decoded monomial on an arbitrary ordered
handle normalization whose cup-product pairing separates classes. -/
theorem handle (J : ForgetfulNonseparatingComposition U N) (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (b : Fin 2)
    (dual : Function.Injective (fun x : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (x * z))) :
    let m := handleMap s κ d b
    C.nonseparating g S s (smoothClass U P s κ d) =
      decoded (K := K) m (smoothFibre m) (handleValue U P s) := by
  dsimp only
  rw [← transfer_decoded]
  apply dual
  funext z
  exact handle_pair U P B J s κ d b z

section Realization

attribute [local instance] strataRealizationModule

private theorem realized (A : StrataRealization C g S) (s : StableArity g S)
    (hψ : A.LegPsiCompatible P s) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (hk : A.map (StrataModule.basis (TautologicalStratum.oneVertex g S s κ 0)) =
      κ.prod (fun j n ↦ P.kappa U g S s j.val ^ n)) :
    A.map (StrataModule.basis (TautologicalStratum.oneVertex g S s κ d)) =
      smoothClass U P s κ d := by
  have h := A.map_addLegPsi P s hψ (TautologicalStratum.oneVertex g S s κ 0) d
  rw [TautologicalStratum.addLegPsi_oneVertex, zero_add, hk] at h
  exact h.trans (mul_comm ..)

/-- Primitive normalization and the old-leg psi law identify the actual raw
input with its geometric value for every labelled cotangent monomial. -/
theorem realized_psi (A : StrataRealization C g S) (s : StableArity g S)
    (hψ : A.LegPsiCompatible P s) (h₁ : A.map (StrataModule.basis
      (TautologicalStratum.fundamental g S s)) = 1) (d : S → ℕ) :
    A.map (StrataModule.basis (TautologicalStratum.oneVertex g S s 0 d)) =
      smoothClass U P s 0 d := by
  apply realized U P A s hψ
  rw [Finsupp.prod_zero_index]
  exact h₁

/-- One positive kappa factor uses the existing geometric forgetful generator
law, with arbitrary cotangent decorations on the raw submitted corolla. -/
theorem realized_kappa (A : StrataRealization C g S) (E : StrataRealization C g (Option S))
    (s : StableArity g S) (hψ : A.LegPsiCompatible P s) (a : ℕ+)
    (hk : A.KappaForgetfulCompatible E U s a) (hψ' : E.LegPsiCompatible P s.option)
    (h₁ : E.map (StrataModule.basis (TautologicalStratum.fundamental g _ s.option)) = 1)
    (d : S → ℕ) :
    A.map (StrataModule.basis (TautologicalStratum.oneVertex g S s (Finsupp.single a 1) d)) =
      smoothClass U P s (Finsupp.single a 1) d := by
  apply realized U P A s hψ
  rw [Finsupp.prod_single_index
    (h := fun (j : ℕ+) (n : ℕ) ↦ P.kappa U g S s j.val ^ n) (pow_zero _), pow_one]
  exact A.map_kappaGenerator E U P s a hk hψ' h₁

include Q Kψ hK H in
/-- Two positive kappa factors, including a repeated index, use the ordinary
corolla forgetful operation and its primitive generator realization upstairs.
This identifies the raw input of the mixed-vertex refinement comparison. -/
theorem realized_two_kappa (A : StrataRealization C g S) (E : StrataRealization C g (Option S))
    (V : StrataRealization C g (Option (Option S))) (s : StableArity g S)
    (hψ : A.LegPsiCompatible P s) (a b : ℕ+) (hc : A.CorollaForgetfulCompatible E U s)
    (hk : E.KappaForgetfulCompatible V U s.option a) (hψ' : E.LegPsiCompatible P s.option)
    (hψ'' : V.LegPsiCompatible P s.option.option)
    (h₁ : E.map (StrataModule.basis (TautologicalStratum.fundamental g _ s.option)) = 1)
    (h₂ : V.map (StrataModule.basis (TautologicalStratum.fundamental g _ s.option.option)) = 1)
    (d : S → ℕ) :
    let κ := Finsupp.single a 1 + Finsupp.single b 1
    A.map (StrataModule.basis (TautologicalStratum.oneVertex g S s κ d)) =
      smoothClass U P s κ d := by
  dsimp only
  apply realized U P A s hψ
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
    Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦ P.kappa U g S s j.val ^ n) (pow_zero _),
    Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦ P.kappa U g S s j.val ^ n) (pow_zero _),
    pow_one, pow_one]
  exact A.map_two_kappa_corolla E V U F N P Kψ Q hK H s a b hc hk hψ' hψ'' h₁ h₂

end Realization

end AxiomaticGW.GKM.GiventalRefinementGeometricComparison
