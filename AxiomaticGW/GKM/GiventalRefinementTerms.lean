/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementDecoration
public import AxiomaticGW.Tautological.StrataModule

/-! # Decorated graph terms of a boundary-refinement polynomial

Read each coefficient back as a decorated stable graph before cutting the marked node.
The two geometries give a class on the connected normalization or a tensor on the two
separating factors. Edge powers at the cut become the corresponding labelled cotangents.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementTerms
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalRefinementDecoration
open scoped TensorProduct
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- The finite exponent vector of a decorated graph in its independent variables. -/
def indices (G : DecoratedStableGraph S) : Symbol G →₀ ℕ :=
  (∑ s, Finsupp.single (.leg s) (G.legPsiPower s)) +
    (∑ t : Flag G, Finsupp.single (.flag t) (G.halfEdgePsiPower t.1 t.2)) +
      ∑ v, (G.kappaPower v).sum fun i n ↦ Finsupp.single (.kappa v i) n

/-- Reconstruct a decoration on the given incidence graph from a polynomial exponent. -/
def decorate (G : DecoratedStableGraph S) (u : Symbol G →₀ ℕ) : DecoratedStableGraph S where
  graph := G.graph
  legPsiPower s := u (.leg s)
  halfEdgePsiPower e b := u (.flag (e, b))
  kappaPower v := u.comapDomain (.kappa v) (fun _ _ _ _ h ↦ (Variable.kappa.inj h).2)

theorem indices_leg (G : DecoratedStableGraph S) (s : S) :
    indices G (.leg s) = G.legPsiPower s := by
  classical
  simp [indices, Finsupp.sum, Finsupp.single_apply]

theorem indices_flag (G : DecoratedStableGraph S) (t : Flag G) :
    indices G (.flag t) = G.halfEdgePsiPower t.1 t.2 := by
  classical
  simp [indices, Finsupp.sum, Finsupp.single_apply]

theorem indices_kappa (G : DecoratedStableGraph S) (v : Vertex G) (i : ℕ+) :
    indices G (.kappa v i) = G.kappaPower v i := by
  classical
  suffices h : (∑ w, ∑ j ∈ (G.kappaPower w).support,
      if w = v ∧ j = i then G.kappaPower w j else 0) = G.kappaPower v i by
    simpa [indices, Finsupp.sum, Finsupp.single_apply] using h
  rw [Finset.sum_eq_single v]
  · by_cases h : i ∈ (G.kappaPower v).support
    · simp only [true_and, Finset.sum_ite_eq', if_pos h]
    · simp [h, Finsupp.notMem_support_iff.mp h]
  · intro w _ hw
    simp [hw]
  · exact fun h ↦ (h (Finset.mem_univ v)).elim

theorem indices_decorate (G : DecoratedStableGraph S) (u : Symbol G →₀ ℕ) :
    indices (decorate G u) = u := by
  ext a
  cases a with
  | leg s => exact indices_leg (decorate G u) s
  | flag t => exact indices_flag (decorate G u) t
  | kappa v i => exact indices_kappa (decorate G u) v i

/-- The original decoration is the single monomial in exactly its exponent data. -/
theorem monomial_X (G : DecoratedStableGraph S) :
    monomial G (MvPolynomial.X : Symbol G → MvPolynomial (Symbol G) ℚ) =
      MvPolynomial.monomial (indices G) 1 := by
  simp only [monomial, Finsupp.prod, MvPolynomial.X_pow_eq_monomial,
    ← MvPolynomial.monomial_sum_one, MvPolynomial.monomial_mul, mul_one, indices, Finsupp.sum]

/-- Decoding and evaluating the output graphs reproduces the value of the complete
signed transfer polynomial. -/
theorem eval_as_decorations {A : Type*} [CommRing A] [Algebra ℚ A] (m : Maps G H)
    (f : VertexMap m) (x : Symbol G → A) :
    transfer m f x = ∑ u ∈ (polynomial m f).support,
      algebraMap ℚ A ((polynomial m f).coeff u) * monomial (decorate G u) x := by
  classical
  rw [← eval_polynomial, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (_ * ·)
  have hm : monomial (decorate G u) (MvPolynomial.X : Symbol G → MvPolynomial (Symbol G) ℚ) =
      MvPolynomial.monomial u 1 := (monomial_X (decorate G u)).trans
        (congrArg (fun j ↦ MvPolynomial.monomial j 1) (indices_decorate G u))
  have h := congrArg (MvPolynomial.aeval (R := ℚ) x) hm
  rw [MvPolynomial.aeval_monomial x u (1 : ℚ), map_one, one_mul] at h
  simpa only [monomial, Finsupp.prod, map_mul, map_prod, map_pow, MvPolynomial.aeval_X] using h.symm

/-- Actual graph stratum on the connected boundary normalization for one output exponent.
The branch numbering of the cut is that of the original refinement. -/
def connectedStratum (m : Maps G H) (h : G.graph.ConnectedAway m.boundary.1)
    (u : Symbol G →₀ ℕ) :
    TautologicalStratum (G.cutNonseparating m.boundary.1 h).graph.totalGenus (Option (Option S)) :=
  TautologicalStratum.mk ((decorate G u).cutNonseparating m.boundary.1 h) rfl

/-- Separating component stratum for one output exponent. Each new marking inherits its
own original branch power and each old marking keeps its label. -/
def separatingStratum (m : Maps G H) (P : G.graph.BridgePartition m.boundary.1) (b : Fin 2)
    (u : Symbol G →₀ ℕ) :
    TautologicalStratum (G.cutSeparating P b).graph.totalGenus (Option (P.Mark b)) :=
  TautologicalStratum.mk ((decorate G u).cutSeparating P b) rfl

/-- Finite, signed sum of the connected cut terms on its two-marked normalization. -/
def connectedTerms (m : Maps G H) (f : VertexMap m) (h : G.graph.ConnectedAway m.boundary.1) :
    StrataModule (G.cutNonseparating m.boundary.1 h).graph.totalGenus (Option (Option S)) :=
  let P := polynomial m f
  ∑ u ∈ P.support, P.coeff u • StrataModule.basis (connectedStratum m h u)

/-- Finite signed tensor of the two component classes. Branch indices `0` and `1`
refer to the actual cut components; the input's first branch is `m.boundary.2`. -/
def separatingTerms (m : Maps G H) (f : VertexMap m) (P : G.graph.BridgePartition m.boundary.1) :
    StrataModule (G.cutSeparating P 0).graph.totalGenus (Option (P.Mark 0)) ⊗[ℚ]
      StrataModule (G.cutSeparating P 1).graph.totalGenus (Option (P.Mark 1)) :=
  let p := polynomial m f
  ∑ u ∈ p.support, p.coeff u •
    (StrataModule.basis (separatingStratum m P 0 u) ⊗ₜ[ℚ]
      StrataModule.basis (separatingStratum m P 1 u))

end AxiomaticGW.GKM.GiventalRefinementTerms
