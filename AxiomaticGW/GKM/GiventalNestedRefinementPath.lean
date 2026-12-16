/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinementBridge
public import AxiomaticGW.GKM.GiventalNestedRefinementExpansion

/-! # The common refinement assembled from the three actual rational-subtail components -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement
open GiventalNodeFactorization GiventalRationalTailNested GiventalRationalTailRestriction
open GiventalBoundaryType GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalRefinementOrbits
variable {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U] {g : ℕ}
variable (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
variable [Nonempty X]

/-- The main and middle vertices are sewn first; the last edge attaches the inner
rational component. The old labels are exactly those of the original cut. -/
def path : StableGraphCode (S ⊕ U) :=
  ((bridge m (middleStable X)).graph.graph.relabel (rightLabels e)).separating
    (StableGraphCode.oneVertex 0 (Option U) k)

private theorem ends (i b : Fin 2) : (path m k e).endpoint i b =
    (![![0, 1], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) i b := by
  fin_cases i <;> fin_cases b <;> rfl

private theorem genus (v : Fin 3) : (path m k e).genus v = (![g,0,0] : Fin 3 → ℕ) v := by
  fin_cases v <;> rfl

/-- The input edge is the first edge; the second edge is cut in its actual gluing order. -/
def pathMaps : Maps (bare (path m k e)) (outerDivisor m k e) where
  boundary := ((1 : Fin 2), 0)
  input :=
    { toFun := fun t ↦ ((0 : Fin 2), t.2)
      inj' := fun x y h ↦ Prod.ext (@Subsingleton.elim (Fin 1) _ x.1 y.1)
        (congrArg (fun z : Fin 2 × Fin 2 ↦ z.2) h) }
  paired := fun _ ↦ rfl
  cover := by
    intro j
    change Fin 2 at j
    fin_cases j
    · exact Or.inr ⟨((0 : Fin 1), 0), rfl⟩
    · exact Or.inl rfl

/-- Collapse the middle and inner vertices onto the tail. -/
def outerVertex : Fin 3 → Fin 2 := ![0, 1, 1]
/-- Collapse the main and middle vertices onto the first boundary component. -/
def innerVertex : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem isTransverse :
    (pathMaps m k e).boundary.1 ∉ Set.range (pathMaps m k e).inputEdges := by
  rintro ⟨j,h⟩
  exact Fin.zero_ne_one h

/-- The inner edge contracts the middle and inner vertices onto the outer tail. -/
def pathVertices : VertexMap (pathMaps m k e) where
  toFun := outerVertex
  incident := by
    rintro ⟨i,b⟩
    change Fin 1 at i
    fin_cases i
    fin_cases b <;> rfl
  same := by
    intro v w
    change Fin 3 at v w
    rw [fiber_iff]
    have h := isTransverse m k e
    change (v = w ∨ _ ∧ (v = _ ∨ v = _) ∧ (w = _ ∨ w = _)) ↔ outerVertex v = outerVertex w
    rw [and_iff_right h]
    change (v = w ∨ (v = 1 ∨ v = 2) ∧ (w = 1 ∨ w = 2)) ↔ outerVertex v = outerVertex w
    exact (by decide +kernel : ∀ v w : Fin 3,
      (v = w ∨ (v = 1 ∨ v = 2) ∧ (w = 1 ∨ w = 2)) ↔ outerVertex v = outerVertex w) v w
  onto := by
    intro w
    change Fin 2 at w
    fin_cases w
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩

private theorem leg (s : S ⊕ U) : (path m k e).legVertex s =
    (![0,1,2] : Fin 3 → Fin 3) (Sum.elim (fun _ : M ↦ (0 : Fin 3))
      (Sum.elim (fun _ : X ↦ 1) (fun _ : U ↦ 2)) ((ambientLabels e U).symm s)) := by
  obtain ⟨z, rfl⟩ := (ambientLabels e U).surjective s
  rw [Equiv.symm_apply_apply]
  rcases z with a | x | u
  · change (@finSumFinEquiv 2 1) (.inl ((bridge m (middleStable X)).graph.graph.legVertex
      ((rightLabels e).symm (some (e (.inl a)))))) = (0 : Fin 3)
    rw [show (rightLabels e).symm (some (e (.inl a))) = .inl a from
      (rightLabels e).symm_apply_eq.mpr rfl]
    rfl
  · change (@finSumFinEquiv 2 1) (.inl ((bridge m (middleStable X)).graph.graph.legVertex
      ((rightLabels e).symm (some (e (.inr x)))))) = (1 : Fin 3)
    rw [show (rightLabels e).symm (some (e (.inr x))) = .inr (some x) from
      (rightLabels e).symm_apply_eq.mpr rfl]
    rfl
  · rfl

/-- The explicit input contraction preserves every old leg and arithmetic genus. -/
theorem pathContracts : ContractsTo (pathMaps m k e) := by
  refine ⟨pathVertices m k e, ?_, ?_⟩
  · intro s
    change outerVertex ((path m k e).legVertex s) =
      (bridge m (outerStable k X)).graph.graph.legVertex ((ambientLabels e U).symm s)
    rw [leg]
    rcases (ambientLabels e U).symm s with a | x | u <;> rfl
  · intro w
    rw [VertexMap.arithmeticGenus_eq, if_neg (fun h ↦ (show (1 : Fin 3) ≠ 2 by decide) h.2.2)]
    change Fin 2 at w
    change (∑ v ∈ Finset.univ.filter (fun v : Fin 3 ↦ outerVertex v = w),
      (path m k e).genus v) + 0 = (outerDivisor m k e).graph.genus w
    simp only [genus, Finset.sum_filter, Fin.sum_univ_succ]
    fin_cases w <;> simp [outerVertex] <;> rfl

/-- Contract the main-to-middle edge to recover the prescribed cut, with both
ordered endpoints and both component genera checked. -/
def pathBoundary : (innerBoundary m k e).Contraction (pathMaps m k e).boundary where
  vertex := innerVertex
  onto := by
    intro w
    change Fin 2 at w
    fin_cases w
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩
  same := by
    intro x y
    constructor
    · intro p
      induction p with
      | refl => rfl
      | tail _ a h =>
        obtain ⟨⟨j, hj⟩, h' | h'⟩ := a
        all_goals
          change Fin 2 at j
          fin_cases j
          · obtain ⟨rfl, rfl⟩ := h'
            exact h
          · exact (hj rfl).elim
    · have left : (path m k e).AwayAdj (1 : Fin 2) (0 : Fin 3) (1 : Fin 3) :=
        ⟨⟨(0 : Fin 2), Fin.zero_ne_one⟩, Or.inl ⟨rfl,rfl⟩⟩
      have right : (path m k e).AwayAdj (1 : Fin 2) (1 : Fin 3) (0 : Fin 3) :=
        ⟨⟨(0 : Fin 2), Fin.zero_ne_one⟩, Or.inr ⟨rfl,rfl⟩⟩
      change Fin 3 at x y
      fin_cases x <;> fin_cases y <;> intro eq <;>
        first | exact .refl | exact .single left | exact .single right |
          exact (Fin.zero_ne_one eq).elim | exact (Fin.zero_ne_one eq.symm).elim
  first := rfl
  second := rfl
  markings := by
    intro s
    change innerVertex ((path m k e).legVertex s) = _
    rw [leg]
    obtain ⟨z, rfl⟩ := (ambientLabels e U).surjective s
    rw [Equiv.symm_apply_apply]
    rcases z with a | x | u <;> rfl
  genera := by
    intro w
    change Fin 2 at w
    change (∑ v ∈ Finset.univ.filter (fun v : Fin 3 ↦ innerVertex v = w),
      (path m k e).genus v) + ((Finset.univ.filter (fun j : Fin 2 ↦ j ≠ 1 ∧
      innerVertex ((path m k e).endpoint j 0) = w)).card + 1 -
      (Finset.univ.filter (fun v : Fin 3 ↦ innerVertex v = w)).card) = _
    rw [show ((Finset.univ.filter (fun j : Fin 2 ↦ j ≠ 1 ∧
      innerVertex ((path m k e).endpoint j 0) = w)).card + 1 -
      (Finset.univ.filter (fun v : Fin 3 ↦ innerVertex v = w)).card) = 0 by
        simp only [ends]
        fin_cases w <;> decide +kernel]
    simp only [genus, Finset.sum_filter, Fin.sum_univ_succ]
    fin_cases w <;> simp [innerVertex] <;> rfl

open GiventalRefinementPacket GiventalRefinementDecoration in
/-- With an old marking on the main side, the full formal pullback of the outer rational
divisor along the inner one is the coefficient-one path on the actual sewn components. -/
theorem rationalSubtail_rawBasis [Nonempty M] :
    rawBasis (TautologicalStratum.mk (outerDivisor m k e) rfl) (innerBoundary m k e) =
      Finsupp.single (term (bare (path m k e)) ((1 : Fin 2), 0) 0) 1 := by
  classical
  let d := rationalSubtail m k e
  let n := pathMaps m k e
  obtain ⟨f, hf, gen⟩ := pathContracts m k e
  rw [d.rawBasis_eq_collect n f hf gen (pathBoundary m k e) (by rfl), collect]
  have olds (s : S ⊕ U) : (outerDivisor m k e).legPsiPower s = 0 := by
    obtain ⟨z, rfl⟩ := (ambientLabels e U).surjective s
    change (bridge m (outerStable k X)).graph.legPsiPower
      ((ambientLabels e U).symm (ambientLabels e U z)) = 0
    rw [Equiv.symm_apply_apply]
    rcases z with a | z <;> rfl
  have flags (z : Flag (outerDivisor m k e)) :
      (outerDivisor m k e).halfEdgePsiPower z.1 z.2 = 0 := by
    obtain ⟨j,b⟩ := z
    change Fin 1 at j
    fin_cases j
    fin_cases b <;> rfl
  have kappas (v : Fin 2) : (outerDivisor m k e).kappaPower v = 0 := by
    fin_cases v <;> rfl
  have poly : polynomial n f = 1 := by
    rw [polynomial, transfer, excess, if_neg (isTransverse m k e)]
    simp only [monomial, olds, flags, kappas, pow_zero, Finsupp.prod_zero_index,
      Finset.prod_const_one, mul_one]
  rw [poly]
  simp only [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one, if_true]
  rfl

end AxiomaticGW.GKM.GiventalNestedRefinement
