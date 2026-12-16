/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeLayers
public import AxiomaticGW.GKM.Fixtures.HodgeBoundarySquareRows
import AxiomaticGW.GKM.Fixtures.HodgeKappaLoopProduct
import AxiomaticGW.GKM.Fixtures.HodgeKappaSeparatingProduct
import AxiomaticGW.GKM.Fixtures.HodgeSeparatingSquare
import AxiomaticGW.GKM.Fixtures.HodgeNodeNormal
import AxiomaticGW.GKM.Fixtures.LoopSquareGluing

/-! # Quadratic columns from the one-marked exceptional double

These identifications are for raw gluing maps. The decorated graph symmetry
orders belong to the coefficients. The marked component is first at a
separating node and the two loop flags are distinguished before pushing.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedNodeQuadratic

open EquivariantCoefficients (Coefficient)
open LoopSeparatingGysin (markedStable unmarkedStable loopStable LoopLabels
  separatingPush loopPush leftRefinement rightRefinement)
open EllipticPairVolumes (ellipticBoundary)
open PsiBoundaryExpansion (tailPush tailPush_one tailExpression)
open GenusOnePsi (stableArity)
open HodgeBoundarySquareRows (columns)
open AdmcyclesHodgeStrataCandidates
open HodgeDegreeTwoRawRelation (rawGraphIso3 rawGraphIso6 rawGraphIso11 rawGraphIso12)
open HodgeKappaSeparatingProduct (rawGraph13_eq_marked_first rawGraph26_eq_unmarked_second)
open HodgeSeparatingSquare (rawGraph10_eq_marked_node rawGraph11_eq_unmarked_node)
open HodgeLoopSeparatingProduct (rawGraph18_eq_leftRefinement rawGraph19_eq_rightRefinement)
open HodgeNodeNormal (rawGraph9_eq_first rawGraph23_eq_second)
open TautologicalStratum (fundamental kappaGenerator)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

local notation "M" => A 1 (Option (Fin 1))
local notation "B" => A 1 (Option (Fin 0))
local notation "J" => A 1 LoopLabels
local notation "Z" => A 2 (Fin 1)
local notation "m" => fundamental 1 _ markedStable
local notation "b" => fundamental 1 _ unmarkedStable
local notation "l" => fundamental 1 _ loopStable
local notation "e" => (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)

include L

private theorem split (x : TautologicalStratum 1 (Option (Fin 1)))
    (y : TautologicalStratum 1 (Option (Fin 0))) :
    (Z).map (basis ((x.separating y).relabel e)) =
      separatingPush S ((M).map (basis x) ⊗ₜ[Coefficient] (B).map (basis y)) := by
  rw [L.relabel 2 _ _ (markedStable.separating unmarkedStable)
    HodgeDegreeOneRealization.stable e, L.separating 1 1 _ _ markedStable unmarkedStable]
  rfl

private theorem loop (x : TautologicalStratum 1 LoopLabels) :
    (Z).map (basis x.nonseparating) = loopPush N ((J).map (basis x)) :=
  L.nonseparating 1 _ HodgeDegreeOneRealization.stable x

private theorem kappa {T : Type} [Fintype T] (s : StableArity 1 T) :
    (A 1 T).map (basis (kappaGenerator 1 T s 1)) = P.kappa U 1 _ s 1 :=
  (A 1 T).map_kappaGenerator (A 1 (Option T)) U P s 1
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.one _ _ _)

private theorem psi {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :
    (A 1 T).map (basis ((fundamental 1 T s).addLegPsi (Pi.single i 1))) = P.psi 1 _ s i := by
  rw [(A 1 T).map_addLegPsi_one P s (L.leg _ _ _), L.one, one_mul]

private theorem tail {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :
    (A 1 (Option T)).map (basis (tailExpression 1 T s i).stratum) = tailPush S s i 1 := by
  have h : (tailExpression 1 T s i).Compatible A S N :=
    ⟨⟨⟨L.one _ _ _, L.relabel _ _ _ _ _ _⟩, L.one _ _ _, L.separating _ _ _ _ _ _⟩,
      L.relabel _ _ _ _ _ _⟩
  rw [tailPush_one S N, GluingExpression.map_stratum_eq_classValue A S N _ h]

theorem sep_left_kappa :
    separatingPush S (P.kappa U 1 _ markedStable 1 ⊗ₜ[Coefficient] 1) =
      (Z).map (basis (columns 4)) := by
  change _ = (Z).map (basis rawGraph27)
  rw [rawGraphIso12, rawGraph13_eq_marked_first, split L]
  change _ = separatingPush S ((M).map (basis (kappaGenerator 1 _ markedStable 1)) ⊗ₜ[Coefficient]
    (B).map (basis b))
  rw [kappa L, L.one]

theorem sep_old :
    separatingPush S (P.psi 1 _ markedStable (some 0) ⊗ₜ[Coefficient] 1) =
      (Z).map (basis (columns 5)) := by
  have h : rawGraph22 = (((m).addLegPsi (Pi.single (some 0) 1)).separating b).relabel e := by
    apply TautologicalStratum.mk_eq_mk_of_isomorphic?
    simp only [DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  change _ = (Z).map (basis rawGraph22)
  rw [h, split L, psi L, L.one]

theorem sep_left_psi :
    separatingPush S (P.psi 1 _ markedStable none ⊗ₜ[Coefficient] 1) =
      (Z).map (basis (columns 6)) := by
  change _ = (Z).map (basis rawGraph25)
  rw [rawGraphIso6, rawGraph10_eq_marked_node, split L, HodgeSeparatingSquare.markedUnit,
    HodgeSeparatingSquare.unmarkedUnit, psi L, L.one]

/-- The marked rational center has an elliptic tail on either side (slot 11). -/
theorem sep_tail :
    separatingPush S (tailPush S stableArity 0 1 ⊗ₜ[Coefficient] 1) =
      (Z).map (basis (columns 7)) := by
  have h : rawGraph29 = ((tailExpression 1 _ stableArity 0).stratum.separating b).relabel e := by
    apply TautologicalStratum.mk_eq_mk_of_isomorphic?
    simp only [DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  change _ = (Z).map (basis rawGraph29)
  rw [h, split L, tail L, L.one]

theorem sep_right_kappa :
    separatingPush S (1 ⊗ₜ[Coefficient] P.kappa U 1 _ unmarkedStable 1) =
      (Z).map (basis (columns 8)) := by
  change _ = (Z).map (basis rawGraph14)
  rw [← rawGraphIso11, rawGraph26_eq_unmarked_second, split L]
  change _ = separatingPush S ((M).map (basis m) ⊗ₜ[Coefficient]
    (B).map (basis (kappaGenerator 1 _ unmarkedStable 1)))
  rw [kappa L, L.one]

theorem sep_right_psi :
    separatingPush S (1 ⊗ₜ[Coefficient] P.psi 1 _ unmarkedStable none) =
      (Z).map (basis (columns 9)) := by
  change _ = (Z).map (basis rawGraph11)
  rw [rawGraph11_eq_unmarked_node, split L, HodgeSeparatingSquare.markedUnit,
    HodgeSeparatingSquare.unmarkedUnit, psi L, L.one]

theorem loop_kappa :
    loopPush N (P.kappa U 1 _ loopStable 1) = (Z).map (basis (columns 10)) := by
  change _ = (Z).map (basis rawGraph17)
  rw [HodgeKappaLoopProduct.rawGraph17_eq_kappa_gluing, loop L, kappa L]

theorem loop_first :
    loopPush N (P.psi 1 _ loopStable none) = (Z).map (basis (columns 11)) := by
  change _ = (Z).map (basis rawGraph9)
  rw [rawGraph9_eq_first, loop L, (J).map_addLegPsi P loopStable (L.leg _ _ _),
    NonseparatingNode.monomial_firstPowers, HodgeNodeNormal.source, L.one, one_mul]

/-- The two choices of a decorated branch are isomorphic after gluing. -/
theorem loop_second :
    loopPush N (P.psi 1 _ loopStable (some none)) = (Z).map (basis (columns 11)) := by
  change _ = (Z).map (basis rawGraph9)
  rw [← rawGraphIso3, rawGraph23_eq_second, loop L, (J).map_addLegPsi P loopStable (L.leg _ _ _),
    NonseparatingNode.monomial_secondPowers, HodgeNodeNormal.source, L.one, one_mul]

theorem loop_old :
    loopPush N (P.psi 1 _ loopStable (some (some 0))) = (Z).map (basis (columns 12)) := by
  have h : rawGraph8 = ((l).addLegPsi (Pi.single (some (some 0)) 1)).nonseparating := by
    apply TautologicalStratum.mk_eq_mk_of_isomorphic?
    simp only [DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  change _ = (Z).map (basis rawGraph8)
  rw [h, loop L, psi L]

/-- One branch belongs to the marked rational component. The other
remains on the elliptic component, giving the parallel pair (slot 14). -/
theorem loop_tail :
    loopPush N (tailPush S markedStable (some 0) 1) = (Z).map (basis (columns 13)) := by
  have h : rawGraph28 = (tailExpression 1 _ markedStable (some 0)).stratum.nonseparating := by
    apply TautologicalStratum.mk_eq_mk_of_isomorphic?
    simp only [DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  change _ = (Z).map (basis rawGraph28)
  rw [h, loop L, tail L]

/-- Putting both loop branches on the tail leaves the old marking
on the elliptic component. -/
theorem loop_both :
    loopPush N (tailPush S markedStable none 1) = (Z).map (basis (columns 14)) := by
  have h : rawGraph19 = (tailExpression 1 _ markedStable none).stratum.nonseparating := by
    apply TautologicalStratum.mk_eq_mk_of_isomorphic?
    simp only [DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  change _ = (Z).map (basis rawGraph19)
  rw [h, loop L, tail L]

theorem sep_right_loop :
    separatingPush S (1 ⊗ₜ[Coefficient] N.push 0 _ unmarkedStable 1) =
      (Z).map (basis (columns 14)) := by
  have h : rightRefinement.Compatible A S N :=
    ⟨⟨L.one _ _ _, ⟨L.one _ _ _, L.nonseparating _ _ _⟩, L.separating _ _ _ _ _ _⟩,
      L.relabel _ _ _ _ _ _⟩
  change _ = (Z).map (basis rawGraph19)
  rw [rawGraph19_eq_rightRefinement, rightRefinement.map_stratum_eq_classValue A S N h,
    HodgeLoopSeparatingProduct.rightRefinement_operator_value]

theorem sep_left_loop :
    separatingPush S (N.push 0 _ markedStable 1 ⊗ₜ[Coefficient] 1) =
      (Z).map (basis (columns 15)) := by
  have h : leftRefinement.Compatible A S N :=
    ⟨⟨⟨L.one _ _ _, L.nonseparating _ _ _⟩, L.one _ _ _, L.separating _ _ _ _ _ _⟩,
      L.relabel _ _ _ _ _ _⟩
  change _ = (Z).map (basis rawGraph18)
  rw [rawGraph18_eq_leftRefinement, leftRefinement.map_stratum_eq_classValue A S N h,
    HodgeLoopSeparatingProduct.leftRefinement_operator_value]

theorem loop_loop :
    loopPush N (N.push 0 _ loopStable 1) = (Z).map (basis (columns 16)) := by
  have h : LoopSquareGluing.doubleLoopExpression.Compatible A S N :=
    ⟨⟨L.one _ _ _, L.nonseparating _ _ _⟩, L.nonseparating _ _ _⟩
  change _ = (Z).map (basis rawGraph12)
  rw [LoopSquareGluing.rawGraph12_eq_doubleLoop,
    LoopSquareGluing.doubleLoopExpression.map_stratum_eq_classValue A S N h]
  rfl

theorem sep_right_hodge :
    separatingPush S (1 ⊗ₜ[Coefficient] ellipticBoundary N unmarkedStable) =
      (1 / 24 : Coefficient) • (Z).map (basis (columns 14)) := by
  rw [ellipticBoundary, TensorProduct.tmul_smul, map_smul, sep_right_loop L]

theorem sep_left_hodge :
    separatingPush S (ellipticBoundary N markedStable ⊗ₜ[Coefficient] 1) =
      (1 / 24 : Coefficient) • (Z).map (basis (columns 15)) := by
  rw [ellipticBoundary, ← TensorProduct.smul_tmul', map_smul, sep_left_loop L]

theorem loop_hodge :
    loopPush N (ellipticBoundary N loopStable) =
      (1 / 24 : Coefficient) • (Z).map (basis (columns 16)) := by
  rw [ellipticBoundary, map_smul, loop_loop L]

end AxiomaticGW.GKM.HirzebruchTwoMarkedNodeQuadratic
