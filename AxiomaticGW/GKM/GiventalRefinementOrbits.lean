/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementTerms

/-!
# The exact sum of marked decorated common refinements

Terms lie in the free rational module on labelled, decorated graph isomorphism
classes with the first boundary branch distinguished. This common codomain retains the
information needed to cut the graph on the ordered boundary. Every polynomial monomial
is decoded before passing to isomorphism classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementOrbits
open MulAction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalContractionOrbits GiventalBoundaryType GiventalRefinementDecoration
open GiventalRefinementTerms

variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- A decorated output graph with the first boundary branch still identified. -/
structure Marked (S : Type) [Fintype S] where
  graph : DecoratedStableGraph S
  boundary : Flag graph

/-- The action of a decorated graph isomorphism on its individually ordered flags. -/
def flagIso {G H : DecoratedStableGraph S} (a : G.Iso H) (t : Flag G) : Flag H :=
  (a.graphIso.edgeEquiv t.1, a.graphIso.branchEquiv t.1 t.2)

def markedSetoid (S : Type) [Fintype S] : Setoid (Marked S) where
  r x y := ∃ a : x.graph.Iso y.graph, flagIso a x.boundary = y.boundary
  iseqv := {
    refl := fun x ↦ ⟨DecoratedStableGraph.Iso.refl x.graph, rfl⟩
    symm := by
      rintro x y ⟨a, h⟩
      refine ⟨a.symm, ?_⟩
      rw [← h]
      apply Prod.ext
      · exact a.graphIso.edgeEquiv.symm_apply_apply _
      · change (a.graphIso.branchEquiv (a.graphIso.edgeEquiv.symm
          (a.graphIso.edgeEquiv x.boundary.1))).symm (a.graphIso.branchEquiv x.boundary.1 _) = _
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    trans := by
      rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a.trans b, (congrArg (flagIso b) ha).trans hb⟩ }

/-- The signed output basis remembers both decorations and the ordered boundary. -/
abbrev MarkedClass (S : Type) [Fintype S] := Quotient (markedSetoid S)

/-- An output polynomial exponent, read in the original labelled graph presentation. -/
def term (G : DecoratedStableGraph S) (t : Flag G) (u : Symbol G →₀ ℕ) : MarkedClass S :=
  Quotient.mk _ ⟨decorate G u, t⟩

theorem renumber_injective (a : Aut G) : Function.Injective (renumberSymbol a) := by
  have inv (z : Symbol G) : renumberSymbol a⁻¹ (renumberSymbol a z) = z := by
    cases z with
    | leg s => rfl
    | flag t => exact congrArg Variable.flag (inv_smul_smul a t)
    | kappa v i =>
      exact congrArg (fun w ↦ Variable.kappa w i) (a.graphIso.vertexEquiv.symm_apply_apply v)
  exact Function.LeftInverse.injective inv

/-- Renumbering the exponent vector gives isomorphic decorated outputs with the
distinguished first flag transported by the same isomorphism. -/
theorem term_renumber (a : Aut G) (t : Flag G) (u : Symbol G →₀ ℕ) :
    term G (a • t) (u.mapDomain (renumberSymbol a)) = term G t u := by
  symm
  apply Quotient.sound
  have keep (z : Symbol G) : u.mapDomain (renumberSymbol a) (renumberSymbol a z) = u z :=
    Finsupp.mapDomain_apply (renumber_injective a) _ _
  exact ⟨{ graphIso := a.graphIso
           legPsiPower_comm := fun s ↦ keep (.leg s)
           kappaPower_comm := fun v i ↦ keep (.kappa v i)
           halfEdgePsiPower_comm := fun j b ↦ keep (.flag (j, b)) }, rfl⟩

/-- The polynomial on another numbering is the literal variable renaming of the original. -/
theorem polynomial_renumber (p : Aut G × Aut H) (m : Maps G H) (f : VertexMap m) :
    polynomial (p • m) (renumberMap p f) =
      MvPolynomial.rename (renumberSymbol p.1) (polynomial m f) := by
  let P := MvPolynomial (Symbol G) ℚ
  let x (z : Symbol G) : P := MvPolynomial.X (renumberSymbol p.1 z)
  have a := transfer_covariant p m f x (MvPolynomial.X : Symbol G → P) (fun _ ↦ rfl)
  have b := map_transfer (A := P) (E := P)
    (MvPolynomial.rename (R := ℚ) (renumberSymbol p.1)).toRingHom
    m f MvPolynomial.X
  rw [polynomial, polynomial, a]
  apply Eq.trans _ b.symm
  apply congrArg (transfer m f)
  funext v
  exact (MvPolynomial.rename_X (renumberSymbol p.1) v).symm

/-- Collect equal decorated marked graphs with their signed rational coefficients. -/
def collect (m : Maps G H) (f : VertexMap m) : MarkedClass S →₀ ℚ :=
  let P := polynomial m f
  ∑ u ∈ P.support, Finsupp.single (term G m.boundary u) (P.coeff u)

theorem collect_renumber (p : Aut G × Aut H) (m : Maps G H) (f : VertexMap m) :
    collect (p • m) (renumberMap p f) = collect m f := by
  classical
  let a := p.1
  have h := renumber_injective a
  simp only [collect, polynomial_renumber p m f]
  rw [MvPolynomial.support_rename_of_injective h,
    Finset.sum_image (Finsupp.mapDomain_injective h).injOn]
  apply Finset.sum_congr rfl
  intro u _
  rw [MvPolynomial.coeff_rename_mapDomain _ h]
  exact congrArg (fun k ↦ Finsupp.single k _) (term_renumber a _ _)

/-- Each actual input contraction has a unique vertex map. A map failing the
incidence condition contributes the zero formal sum. -/
def markedContribution (m : Maps G H) : MarkedClass S →₀ ℚ := by
  classical
  exact if h : Nonempty (VertexMap m) then collect m h.some else 0

theorem markedContribution_eq (m : Maps G H) (f : VertexMap m) :
    markedContribution m = collect m f := by
  classical
  rw [markedContribution, dif_pos ⟨f⟩]
  exact congrArg (collect m) (Subsingleton.elim _ _)

theorem markedContribution_smul (p : Aut G × Aut H) (m : Maps G H) :
    markedContribution (p • m) = markedContribution m := by
  classical
  by_cases h : Nonempty (VertexMap m)
  · rw [markedContribution_eq _ (renumberMap p h.some), markedContribution_eq _ h.some]
    exact collect_renumber p m h.some
  · have hn : ¬ Nonempty (VertexMap (p • m)) := by
      rintro ⟨f⟩
      have hh : Nonempty (VertexMap (p⁻¹ • (p • m))) := ⟨renumberMap p⁻¹ f⟩
      exact h (by simpa only [inv_smul_smul] using hh)
    simp only [markedContribution, dif_neg hn, dif_neg h]

/-- Use the full incidence-graph automorphism group before expanding decorations. -/
def bare (Γ : StableGraphCode S) : DecoratedStableGraph S where
  graph := Γ
  legPsiPower := 0
  halfEdgePsiPower := 0
  kappaPower := 0

open Classical in
/-- The full contribution of one underlying refinement incidence, in the free module
of oriented decorated graph classes. Each simultaneous orbit is divided by precisely
the order of its liftable input symmetries. -/
theorem formal_sum (Γ : StableGraphCode S) (H : DecoratedStableGraph S) (B : OrderedBoundary S) :
    (((bare Γ).automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
      (∑ m : Maps (bare Γ) H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
        markedContribution m) =
      ∑ q : orbitRel.Quotient (Aut (bare Γ) × Aut H) (Maps (bare Γ) H) with
          ContractsTo q.out ∧ Nonempty (B.Contraction q.out.boundary),
        (Nat.card (projection q.out).range : ℚ)⁻¹ • markedContribution q.out := by
  exact commonRefinement_sum _ _ _ _ markedContribution_smul

end AxiomaticGW.GKM.GiventalRefinementOrbits
