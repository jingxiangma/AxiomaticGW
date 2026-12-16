/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTailMultiplicity

/-! # Decorated elliptic tails on a handle

An ordered handle transverse to an elliptic rational tail preserves both vertex
sets bijectively. The two powers on the retained bridge stay on their own flags.
Every kappa factor stays at the unique preimage of its original vertex, and the
new loop is undecorated. The free source-orbit sum gives this one monomial
with raw coefficient one even when decorations break symmetries of the input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleDecoratedTailMultiplicity
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementDecoration GiventalRefinementTerms GiventalRefinementOrbits
open GiventalRefinementPacket GiventalHandleRationalTail GiventalHandleTransverse
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Placement of each generator when the vertex map of the contraction is bijective. -/
def symbol (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun) :
    Symbol H → Symbol G
  | .leg s => .leg s
  | .flag t => .flag (m.input t)
  | .kappa v i => .kappa ((Equiv.ofBijective f.toFun bij).symm v) i

private theorem symbol_injective (m : Maps G H) (f : VertexMap m)
    (bij : Function.Bijective f.toFun) : Function.Injective (symbol m f bij) := by
  intro a b eq
  cases a <;> cases b <;> simp only [symbol, Variable.leg.injEq, Variable.flag.injEq,
    Variable.kappa.injEq, reduceCtorEq, EmbeddingLike.apply_eq_iff_eq] at *
  all_goals assumption

/-- The complete finite vector of transferred cotangent and kappa exponents. -/
def exponents (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun) :
    Symbol G →₀ ℕ :=
  (indices H).mapDomain (symbol m f bij)

private theorem exponent (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (v : Symbol H) : exponents m f bij (symbol m f bij v) = indices H v :=
  Finsupp.mapDomain_apply (symbol_injective m f bij) _ _

theorem exponents_leg (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (s : S) : exponents m f bij (.leg s) = H.legPsiPower s :=
  (exponent m f bij (.leg s)).trans (indices_leg H s)

theorem exponents_flag (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (t : Flag H) : exponents m f bij (.flag (m.input t)) = H.halfEdgePsiPower t.1 t.2 :=
  (exponent m f bij (.flag t)).trans (indices_flag H t)

theorem exponents_kappa (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (v : Vertex G) (i : ℕ+) : exponents m f bij (.kappa v i) = H.kappaPower (f.toFun v) i := by
  let e := Equiv.ofBijective f.toFun bij
  have h := (exponent m f bij (.kappa (e v) i)).trans (indices_kappa H (e v) i)
  change exponents m f bij (.kappa (e.symm (e v)) i) = H.kappaPower (e v) i at h
  rw [e.symm_apply_apply] at h
  simpa only [e, Equiv.ofBijective_apply] using h

theorem exponents_boundary (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (ht : m.boundary.1 ∉ Set.range m.inputEdges) (b : Fin 2) :
    exponents m f bij (.flag (m.boundary.1,b)) = 0 := by
  apply Finsupp.mapDomain_notin_range
  rintro ⟨z,hz⟩
  cases z with
  | leg _ => contradiction
  | kappa _ _ => contradiction
  | flag t =>
    have flags : m.input t = (m.boundary.1, b) := Variable.flag.inj hz
    have index := congrArg (fun u : Flag G ↦ u.1) flags
    exact ht ⟨t.1, (m.input_edge t).symm.trans index⟩

private theorem mapped (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (z : Symbol H) :
    generator m f (MvPolynomial.X : Symbol G → MvPolynomial (Symbol G) ℚ) z =
      MvPolynomial.X (symbol m f bij z) := by
  cases z with
  | leg s => rfl
  | flag t => rfl
  | kappa v i =>
    let e := Equiv.ofBijective f.toFun bij
    have over : f.verticesOver v = {e.symm v} := by
      ext w
      rw [f.mem_verticesOver, Finset.mem_singleton]
      exact e.apply_eq_iff_eq_symm_apply
    change ∑ w ∈ f.verticesOver v, _ = _
    rw [over, Finset.sum_singleton]
    rfl

/-- A transverse, vertex-bijective contraction contributes one monomial with
the original labelled decorations and zero powers on the new edge. -/
theorem contribution (m : Maps G H) (f : VertexMap m) (bij : Function.Bijective f.toFun)
    (ht : m.boundary.1 ∉ Set.range m.inputEdges) :
    markedContribution m = Finsupp.single (term G m.boundary (exponents m f bij)) 1 := by
  classical
  let σ := symbol m f bij
  have hm := congrArg (MvPolynomial.rename (R := ℚ) σ) (monomial_X H)
  simp only [monomial, Finsupp.prod, map_mul, map_prod, map_pow, MvPolynomial.rename_X,
    MvPolynomial.rename_monomial] at hm
  have hp : polynomial m f = MvPolynomial.monomial (exponents m f bij) 1 := by
    unfold polynomial transfer excess
    rw [if_neg ht, mul_one]
    simpa only [monomial, mapped m f bij, Finsupp.prod, exponents, σ] using hm
  rw [markedContribution_eq _ f]
  change Finsupp.mapDomain.addMonoidHom (term G m.boundary)
    (AddMonoidAlgebra.coeff (polynomial m f)) = _
  rw [hp]
  exact Finsupp.mapDomain_single

/-- The complete raw pullback for an arbitrary decorated genus-one separating
tail along an ordered handle, with both original vertex decorations retained. -/
theorem rawBasis_of_lift {Γ : StableGraphCode S} {B : OrderedBoundary S}
    (m : Maps (bare Γ) H) (f : VertexMap m) (hc : ContractsTo m)
    (b : B.Contraction m.boundary) (hv : H.graph.vertexCount = 2) (he : H.graph.edgeCount = 1)
    (hg : H.graph.totalGenus = 1) (hb : B.graph.vertexCount = 1) {g : ℕ}
    (hH : H.graph.totalGenus = g) :
    rawBasis (TautologicalStratum.mk H hH) B =
      Finsupp.single (term (bare Γ) m.boundary
        (exponents m f (profile m f hc b hv he hg hb).bijective)) 1 := by
  rw [GiventalHandleTailMultiplicity.rawBasis_at_lift m hc b hv he hg hb hH]
  exact contribution m f _ (transverse_of_two m (profile m f hc b hv he hg hb).edges he)

end AxiomaticGW.GKM.GiventalHandleDecoratedTailMultiplicity
