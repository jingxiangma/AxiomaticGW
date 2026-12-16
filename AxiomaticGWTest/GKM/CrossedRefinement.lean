/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCrossedRefinement
public import AxiomaticGW.GKM.GiventalCorollaMultiplicity
public import AxiomaticGW.GKM.GiventalCoincidentSplit

/-! # Crossed and coincident labelled bridge refinements -/

@[expose] public noncomputable section
set_option autoImplicit false
namespace AxiomaticGWTest.GKM.CrossedRefinement

open AxiomaticGW AxiomaticGW.GKM
open GiventalNodeFactorization GiventalBoundaryType GiventalRefinementPacket
open GiventalCrossedRefinement
open GiventalRefinementSeparatingRealization

abbrev Labels := Unit ⊕ Unit
theorem side : StableArity 1 (Option Unit) := by
  unfold StableArity
  decide +kernel
theorem main : StableArity 2 (Option (Fin 0)) := by
  unfold StableArity
  decide +kernel
theorem tail : StableArity 0 (Option Labels) := by
  unfold StableArity
  decide +kernel

/-- All old markings lie on the rational tail. Both boundary sides have genus one. -/
theorem all_markings_on_tail (α β : ℕ+ →₀ ℕ) (p : Option (Fin 0) → ℕ) (b : Option Labels → ℕ) :
    let z := ((TautologicalStratum.oneVertex _ _ main α p).separating
      (TautologicalStratum.oneVertex _ _ tail β b)).relabel (Equiv.emptySum (Fin 0) Labels)
    rawBasis z (OrderedBoundary.bridge side side) = 0 := by
  dsimp only
  let x := DecoratedStableGraph.oneVertex _ _ main α p
  let y := DecoratedStableGraph.oneVertex _ _ tail β b
  let q := Equiv.emptySum (Fin 0) Labels
  let H := (x.separating y).relabel q
  let B := OrderedBoundary.bridge side side
  have h : left B ≠ right B := Fin.zero_ne_one
  have cross := rationalCrossed_bridge B h main tail q H rfl
    ⟨(.inl () : Labels), rfl⟩ ⟨(.inr () : Labels), rfl⟩ (.inl (by decide)) (.inl (by decide))
  exact rawBasis_rational_eq_zero H B (g := 2) ((x.graph.separating_totalGenus y.graph).trans
    (congrArg₂ (· + ·) (DecoratedStableGraph.oneVertex_totalGenus _ _ main α p)
      (DecoratedStableGraph.oneVertex_totalGenus _ _ tail β b))) cross

/-- Each trivalent rational component carries an old marking from each prescribed side. -/
theorem four_crossed_markings (p b : Option Labels → ℕ) :
    let q := Equiv.sumSumSumComm Unit Unit Unit Unit
    let x := ((bridge tail tail).relabel q).decoratedStratum (p, b)
    rawBasis x (OrderedBoundary.bridge tail tail) = 0 := by
  dsimp only
  let q := Equiv.sumSumSumComm Unit Unit Unit Unit
  let y := (bridge tail tail).relabel q
  let G := y.decoratedGraph (p, b)
  let B := OrderedBoundary.bridge tail tail
  have cross : Crossed G B := by
    refine ⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one, ?_, ?_⟩
    · exact ⟨.inl (.inl ()), .inr (.inl ()), rfl, rfl, Fin.zero_ne_one⟩
    · exact ⟨.inl (.inr ()), .inr (.inr ()), rfl, rfl, Fin.zero_ne_one⟩
  exact rawBasis_eq_zero G B (y.decoratedGraph_totalGenus (p, b)) cross

theorem elliptic : StableArity 1 (Option (Fin 0)) := by
  unfold StableArity
  decide +kernel

theorem rational : StableArity 0 (Option (Fin 4)) := by
  unfold StableArity
  decide +kernel

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalRefinementOrbits GiventalRefinementDecoration GiventalRefinementTerms
open GiventalCoincidentSplit

open Classical in
private theorem two_shifts {X : Type} (l r : X) (hne : l ≠ r)
    (u : X →₀ ℕ) (weight : (X →₀ ℕ) → ℚ)
    (eq : ∀ v, weight v = -((if u + Finsupp.single l 1 = v then 1 else 0) +
      (if u + Finsupp.single r 1 = v then 1 else 0))) :
    weight (u + Finsupp.single l 1) = -1 ∧ weight (u + Finsupp.single r 1) = -1 ∧
      weight u = 0 := by
  have diff : (Finsupp.single l 1 : X →₀ ℕ) ≠ Finsupp.single r 1 :=
    fun e ↦ hne (Finsupp.single_left_injective Nat.one_ne_zero e)
  simp only [eq, add_right_inj, diff, diff.symm, ↓reduceIte, add_zero, zero_add,
    add_eq_left, Finsupp.single_eq_zero, Nat.one_ne_zero, neg_zero, and_self]

private theorem decorated_shifts {S : Type} [Fintype S] (H : DecoratedStableGraph S)
    (t r : Flag H) (one : ∀ j, j = t.1) (anchor : Anchored H) (rev : mate t = r)
    (sep : atFlag H t ≠ atFlag H (mate t)) (u : Symbol H →₀ ℕ) (base : indices H = u) :
    let weight := fun v ↦ rawBasis (TautologicalStratum.mk H rfl) (boundary H t one)
      (term (bare H.graph) t v)
    weight (u + Finsupp.single (.flag t) 1) = -1 ∧
      weight (u + Finsupp.single (.flag r) 1) = -1 ∧ weight u = 0 := by
  classical
  subst r u
  let weight := fun v ↦ rawBasis (TautologicalStratum.mk H rfl) (boundary H t one)
    (term (bare H.graph) t v)
  have distinct : (Variable.flag t : Symbol H) ≠ .flag (mate t) := fun eq ↦
    sep (congrArg (atFlag H) (Variable.flag.inj eq))
  exact two_shifts _ _ distinct (indices H) weight (rawBasis_self_coefficient H t one sep anchor)

abbrev selfBridge := (bridge elliptic rational).graph

def oldMark : Symbol selfBridge →₀ ℕ := Finsupp.single (.leg (.inr (0 : Fin 4))) 1

abbrev selfGraph := decorate selfBridge oldMark

abbrev firstFlag : Flag selfGraph := ((0 : Fin 1), 0)

abbrev secondFlag : Flag selfGraph := ((0 : Fin 1), 1)

theorem onlyEdge (j : Fin selfGraph.graph.edgeCount) : j = firstFlag.1 :=
  @Subsingleton.elim (Fin 1) _ j 0

def selfWeight (v : Symbol selfGraph →₀ ℕ) : ℚ :=
  rawBasis (TautologicalStratum.mk selfGraph rfl) (boundary selfGraph firstFlag onlyEdge)
    (term (bare selfGraph.graph) firstFlag v)

/-- A separating self-pullback retains the old cotangent at rational marking zero.
The two node shifts each have coefficient minus one, and the unshifted decorated
graph has coefficient zero. The elliptic component has no old marking. -/
theorem elliptic_rational_self_coefficients :
    selfWeight (oldMark + Finsupp.single (.flag firstFlag) 1) = -1 ∧
      selfWeight (oldMark + Finsupp.single (.flag secondFlag) 1) = -1 ∧ selfWeight oldMark = 0 :=
  decorated_shifts selfGraph firstFlag secondFlag onlyEdge
    (anchored_of_rational selfGraph firstFlag onlyEdge (1 : Fin 2) rfl) rfl Fin.zero_ne_one oldMark
    (indices_decorate selfBridge oldMark)

end AxiomaticGWTest.GKM.CrossedRefinement
