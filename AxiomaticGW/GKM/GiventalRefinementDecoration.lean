/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryType
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Transfer of decorations in an ordered boundary refinement

Each external marking and each of the two flags of a retained edge has its own
cotangent variable. A positive-index kappa class at an input vertex restricts to the
sum over its actual connected vertex fibre. The self-intersection at a shared edge
contributes the negative sum of its two branch cotangents. Polynomials retain the
multiplicities of repeated kappa factors and of coincident output monomials.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementDecoration
open MulAction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalContractionOrbits GiventalBoundaryType

variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Independent variables on the moduli factors of a numbered stable graph. -/
inductive Variable (Γ : StableGraphCode S)
  | leg (s : S)
  | flag (t : Fin Γ.edgeCount × Fin 2)
  | kappa (v : Fin Γ.vertexCount) (i : ℕ+)

/-- The variable set depends only on the incidence graph of the decorated presentation. -/
abbrev Symbol (G : DecoratedStableGraph S) := Variable G.graph

/-- A change of graph numbering fixes external labels and acts on flags and vertices. -/
def renumberSymbol (a : Aut G) : Symbol G → Symbol G
  | .leg s => .leg s
  | .flag t => .flag (a • t)
  | .kappa v i => .kappa (a.graphIso.vertexEquiv v) i

variable {A : Type*} [CommRing A]

/-- Evaluate the complete decoration of the input presentation. -/
def monomial (H : DecoratedStableGraph S) (x : Symbol H → A) : A :=
  (∏ s, x (.leg s) ^ H.legPsiPower s) *
    (∏ t : Flag H, x (.flag t) ^ H.halfEdgePsiPower t.1 t.2) *
      ∏ v, (H.kappaPower v).prod (fun i n ↦ x (.kappa v i) ^ n)

/-- Pull back one of the independent input generators along the specified contraction. -/
def generator (m : Maps G H) (f : VertexMap m) (x : Symbol G → A) : Symbol H → A
  | .leg s => x (.leg s)
  | .flag t => x (.flag (m.input t))
  | .kappa w i => ∑ v ∈ f.verticesOver w, x (.kappa v i)

open Classical in
/-- The common-node normal factor retains both ordered branches. A transverse edge
contributes the multiplicative unit. -/
def excess (m : Maps G H) (x : Symbol G → A) : A :=
  if m.boundary.1 ∈ Set.range m.inputEdges then
    -(x (.flag m.boundary) + x (.flag (mate m.boundary))) else 1

/-- All transferred psi and kappa factors, multiplied by the common-edge excess. -/
def transfer (m : Maps G H) (f : VertexMap m) (x : Symbol G → A) : A :=
  monomial H (generator m f x) * excess m x

theorem generator_merged_kappa (m : Maps G H) (f : VertexMap m)
    (he : m.boundary.1 ∉ Set.range m.inputEdges) (x : Symbol G → A) (i : ℕ+)
    (hd : G.graph.endpoint m.boundary.1 0 ≠ G.graph.endpoint m.boundary.1 1) :
    generator m f x (.kappa (f.toFun (G.graph.endpoint m.boundary.1 0)) i) =
      x (.kappa (G.graph.endpoint m.boundary.1 0) i) +
        x (.kappa (G.graph.endpoint m.boundary.1 1) i) := by
  classical
  rw [generator, f.verticesOver_boundary he, Finset.sum_pair hd]

theorem generator_single_kappa (m : Maps G H) (f : VertexMap m) (v : Vertex G) (i : ℕ+)
    (x : Symbol G → A) (hs : f.verticesOver (f.toFun v) = {v}) :
    generator m f x (.kappa (f.toFun v) i) = x (.kappa v i) := by
  rw [generator, hs, Finset.sum_singleton]

/-- On a shared edge all original vertices are unchanged by the input contraction. -/
theorem shared_kappa (m : Maps G H) (f : VertexMap m) (he : m.boundary.1 ∈ Set.range m.inputEdges)
    (v : Vertex G) (i : ℕ+) (x : Symbol G → A) :
    generator m f x (.kappa (f.toFun v) i) = x (.kappa v i) := by
  apply generator_single_kappa
  ext u
  rw [VertexMap.mem_verticesOver, ← f.same, fiber_iff, Finset.mem_singleton]
  exact or_iff_left (fun h ↦ h.1 he)

/-- Each occurrence of a repeated kappa class can land at either vertex of a merged
fibre. Grouping like monomials gives the binomial coefficient. -/
theorem merged_kappa_pow (m : Maps G H) (f : VertexMap m)
    (he : m.boundary.1 ∉ Set.range m.inputEdges) (x : Symbol G → A) (i : ℕ+) (n : ℕ)
    (hd : G.graph.endpoint m.boundary.1 0 ≠ G.graph.endpoint m.boundary.1 1) :
    generator m f x (.kappa (f.toFun (G.graph.endpoint m.boundary.1 0)) i) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        x (.kappa (G.graph.endpoint m.boundary.1 0) i) ^ j *
        x (.kappa (G.graph.endpoint m.boundary.1 1) i) ^ (n - j) * n.choose j := by
  rw [generator_merged_kappa m f he x i hd, add_pow]

private theorem monomial_covariant (a : Aut H) (x y : Symbol H → A)
    (hy : ∀ s, y (renumberSymbol a s) = x s) : monomial H y = monomial H x := by
  unfold monomial
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun s _ ↦ congrArg (· ^ _) (hy (.leg s))
    · symm
      apply Fintype.prod_equiv (MulAction.toPerm a)
      intro t
      change x (.flag t) ^ H.halfEdgePsiPower t.1 t.2 =
        y (.flag (a • t)) ^ H.halfEdgePsiPower (a.graphIso.edgeEquiv t.1)
          (a.graphIso.branchEquiv t.1 t.2)
      rw [a.halfEdgePsiPower_comm, ← hy (.flag t)]
      rfl
  · symm
    apply Fintype.prod_equiv a.graphIso.vertexEquiv
    intro v
    have h : H.kappaPower (a.graphIso.vertexEquiv v) = H.kappaPower v :=
      Finsupp.ext (a.kappaPower_comm v)
    rw [h]
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (· ^ _) (hy (.kappa v i)).symm

theorem generator_covariant (p : Aut G × Aut H) (m : Maps G H) (f : VertexMap m)
    (x y : Symbol G → A) (h : ∀ a, y (renumberSymbol p.1 a) = x a) (a : Symbol H) :
    generator (p • m) (renumberMap p f) y (renumberSymbol p.2 a) = generator m f x a := by
  cases a with
  | leg s => exact h (.leg s)
  | flag t =>
    change y (.flag ((p • m).input (p.2 • t))) = x (.flag (m.input t))
    rw [renumber_input]
    exact h (.flag _)
  | kappa v i =>
    change (∑ u ∈ (renumberMap p f).verticesOver (p.2.graphIso.vertexEquiv v),
      y (.kappa u i)) = _
    rw [verticesOver_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun u _ ↦ h (.kappa u i)

theorem excess_covariant (p : Aut G × Aut H) (m : Maps G H)
    (x y : Symbol G → A) (h : ∀ a, y (renumberSymbol p.1 a) = x a) :
    excess (p • m) y = excess m x := by
  classical
  unfold excess
  by_cases he : m.boundary.1 ∈ Set.range m.inputEdges
  · have h' : (p • m).boundary.1 ∈ Set.range (p • m).inputEdges := (retained_edge p m _).mpr he
    rw [if_pos h', if_pos he]
    change -(y (.flag (p.1 • m.boundary)) + y (.flag (mate (p.1 • m.boundary)))) = _
    rw [mate_smul, show y (.flag (p.1 • m.boundary)) = _ from h (.flag m.boundary),
      show y (.flag (p.1 • mate m.boundary)) = _ from h (.flag (mate m.boundary))]
  · have h' : (p • m).boundary.1 ∉ Set.range (p • m).inputEdges := mt (retained_edge p m _).mp he
    rw [if_neg h', if_neg he]

/-- The full transferred value is independent of both graph numberings whenever the
evaluation on the refinement is transported by its actual decorated automorphism. -/
theorem transfer_covariant (p : Aut G × Aut H) (m : Maps G H) (f : VertexMap m)
    (x y : Symbol G → A) (h : ∀ a, y (renumberSymbol p.1 a) = x a) :
    transfer (p • m) (renumberMap p f) y = transfer m f x := by
  unfold transfer
  rw [excess_covariant p m x y h, monomial_covariant p.2 _ _ (generator_covariant p m f x y h)]

/-- The universal decoration computed on the original numbered refinement. -/
def polynomial (m : Maps G H) (f : VertexMap m) : MvPolynomial (Symbol G) ℚ :=
  transfer m f MvPolynomial.X

/-- Evaluation of the transferred generators commutes with coefficient homomorphisms. -/
theorem map_transfer {E : Type*} [CommRing E] (ϕ : A →+* E) (m : Maps G H)
    (f : VertexMap m) (x : Symbol G → A) :
    ϕ (transfer m f x) = transfer m f (fun s ↦ ϕ (x s)) := by
  classical
  have hg (a : Symbol H) : ϕ (generator m f x a) = generator m f (fun s ↦ ϕ (x s)) a := by
    cases a with
    | leg s => rfl
    | flag t => rfl
    | kappa v i => simp only [generator, map_sum]
  have he : ϕ (excess m x) = excess m (fun s ↦ ϕ (x s)) := by
    unfold excess
    split_ifs <;> simp only [map_neg, map_add, map_one]
  simp only [transfer, monomial, map_mul, map_prod, Finsupp.prod, map_pow, hg, he]

/-- Every evaluation is the image of the same exact rational polynomial. -/
theorem eval_polynomial [Algebra ℚ A] (m : Maps G H) (f : VertexMap m) (x : Symbol G → A) :
    MvPolynomial.aeval x (polynomial m f) = transfer m f x := by
  have h := map_transfer (A := MvPolynomial (Symbol G) ℚ) (E := A)
    (MvPolynomial.aeval (R := ℚ) x).toRingHom m f MvPolynomial.X
  simpa only [polynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] using h

/-- Extend by zero outside the flag data inducing actual input vertex fibres. -/
def contribution (m : Maps G H) (x : Symbol G → A) : A := by
  classical
  exact if h : Nonempty (VertexMap m) then transfer m h.some x else 0

theorem contribution_eq (m : Maps G H) (f : VertexMap m) (x : Symbol G → A) :
    contribution m x = transfer m f x := by
  classical
  unfold contribution
  rw [dif_pos ⟨f⟩]
  exact congrArg (fun v ↦ transfer m v x) (Subsingleton.elim _ _)

open Classical in
/-- The decorated common-refinement orbit sum. Eligibility tests the two prescribed
contractions, and the stabilizer keeps exactly the liftable input automorphisms. -/
theorem decorated_sum [Algebra ℚ A] (G H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (x : Maps G H → Symbol G → A)
    (hx : ∀ (p : Aut G × Aut H) m a, x (p • m) (renumberSymbol p.1 a) = x m a) :
    ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
      (∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
        contribution m (x m)) =
      ∑ q : orbitRel.Quotient (Aut G × Aut H) (Maps G H) with
          ContractsTo q.out ∧ Nonempty (B.Contraction q.out.boundary),
        (Nat.card (projection q.out).range : ℚ)⁻¹ • contribution q.out (x q.out) := by
  classical
  apply commonRefinement_sum
  intro p m
  by_cases h : Nonempty (VertexMap m)
  · rw [contribution_eq _ (renumberMap p h.some), contribution_eq _ h.some]
    exact transfer_covariant p m h.some _ _ (hx p m)
  · have hn : ¬ Nonempty (VertexMap (p • m)) := by
      rintro ⟨f⟩
      have hh : Nonempty (VertexMap (p⁻¹ • (p • m))) := ⟨renumberMap p⁻¹ f⟩
      exact h (by simpa only [inv_smul_smul] using hh)
    simp only [contribution, dif_neg hn, dif_neg h]

end AxiomaticGW.GKM.GiventalRefinementDecoration
