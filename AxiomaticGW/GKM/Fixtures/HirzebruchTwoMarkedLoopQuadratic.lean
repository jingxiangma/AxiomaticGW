/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeQuadraticHodge
public import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # The three-marked elliptic Hodge divisor on the normalization of a loop

Pulling the one-marked κ₁ identity along two forgetful maps gives all
four rational tails, including the two placements above the old section.
Adding half the raw ordered loop gives twelve times the elliptic Hodge
class in the divisor expression used by the graph action.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoopQuadratic

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary Geometry)
open GenusOnePsi (stableArity)
open LoopSeparatingGysin (LoopLabels loopStable markedStable loopPush)
open PsiBoundaryExpansion (tailPush tailLabels tailStable tailMainStable forget_psi_eq)
open GiventalRationalTailRestriction
open HodgeBoundarySquareRows (columns)
open HirzebruchTwoMarkedNodeQuadratic (loop_kappa loop_first loop_second loop_old
  loop_tail loop_both loop_loop)
open AdmcyclesHodgeStrataCandidates (rawGraph28 rawGraph18)
open StrataModule (basis)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}

local notation "h" => tailMainStable stableArity 0
local notation "e" => tailLabels (0 : Fin 1)
local notation "ψ" => P.psi 1 _ loopStable

/-- The first κ class equals the three cotangents minus the four tail divisors. -/
theorem kappa (G : Geometry U S N P) :
    P.kappa U 1 _ loopStable 1 =
      ψ (some (some 0)) + ψ (some none) + ψ none -
      tailPush S markedStable (some 0) 1 - tailPush S markedStable none 1 -
      divisor S (h).option tailStable (leftLabels e) -
      divisor S h tailStable.option (rightLabels e) := by
  have second := G.Q.forget_kappa N P G.K G.hK G.T 1 _ markedStable 1
  rw [HirzebruchTwoMarkedNodeQuadraticHodge.marked_kappa G, map_add, map_sub,
    forget_psi_eq S N P G.K G.hK, forget_psi_eq S N P G.K G.hK,
    tailPush_divisor S stableArity 0, forget_divisor S G.G, pow_one] at second
  rw [sub_eq_iff_eq_add.mp second.symm]
  abel

/-- The degree-one Bernoulli expression on the three-marked elliptic component. -/
theorem twelve (G : Geometry U S N P) :
    (12 : Coefficient) • ellipticBoundary N loopStable =
      P.kappa U 1 _ loopStable 1 - ψ (some (some 0)) - ψ (some none) - ψ none +
      (1/2 : Coefficient) • N.push 0 _ loopStable 1 +
      tailPush S markedStable (some 0) 1 + tailPush S markedStable none 1 +
      divisor S (h).option tailStable (leftLabels e) +
      divisor S h tailStable.option (rightLabels e) := by
  rw [kappa G, ellipticBoundary, smul_smul, show (12 : Coefficient) * (1 / 24) = 1/2 by norm_num]
  abel

private def close {M T : Type} [Fintype M] [Fintype T] (s : StableArity 1 (Option M))
    (t : StableArity 0 (Option T)) (q : M ⊕ T ≃ LoopLabels) : GluingExpression 2 (Fin 1) :=
  (((GluingExpression.fundamental 1 _ s).separating
    (GluingExpression.fundamental 0 _ t)).relabel q).nonseparating

private theorem pair_graph :
    (close (h).option tailStable (leftLabels e)).stratum = rawGraph28 := by
  apply TautologicalStratum.mk_eq_mk_of_isomorphic?
  simp only [DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem triple_graph :
    (close h tailStable.option (rightLabels e)).stratum = rawGraph18 := by
  apply TautologicalStratum.mk_eq_mk_of_isomorphic?
  simp only [DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

variable {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

local notation "Z" => A 2 (Fin 1)
attribute [local instance] strataRealizationModule

include L

private theorem close_divisor {M T : Type} [Fintype M] [Fintype T]
    (s : StableArity 1 (Option M)) (t : StableArity 0 (Option T)) (q : M ⊕ T ≃ LoopLabels) :
    loopPush N (divisor S s t q) = (Z).map (basis (close s t q).stratum) := by
  have hc : (close s t q).Compatible A S N :=
    ⟨⟨⟨L.one _ _ _, L.one _ _ _, L.separating _ _ _ _ _ _⟩, L.relabel _ _ _ _ _ _⟩,
      L.nonseparating _ _ _⟩
  rw [(close s t q).map_stratum_eq_classValue A S N hc]
  rfl

/-- A tail carrying the retained point and one branch gives parallel edges. -/
theorem loop_pair :
    loopPush N (divisor S (h).option tailStable (leftLabels e)) =
      (Z).map (basis (columns 13)) := by
  rw [close_divisor L, pair_graph]
  rfl

/-- A tail carrying the retained point and both branches gives the marked loop side. -/
theorem loop_all :
    loopPush N (divisor S h tailStable.option (rightLabels e)) =
      (Z).map (basis (columns 15)) := by
  rw [close_divisor L, triple_graph]
  rfl

local notation "col" => fun j ↦ StrataRealization.map Z (basis (columns j))

/-- The two branch cotangents agree after gluing, as do the two parallel
placements. The other two tails retain different sides of the loop. -/
theorem expansion (G : Geometry U S N P) :
    (12 : Coefficient) • loopPush N (ellipticBoundary N loopStable) =
      col 10 - (2 : Coefficient) • col 11 - col 12 + (2 : Coefficient) • col 13 +
        col 14 + col 15 + (1/2 : Coefficient) • col 16 := by
  rw [← map_smul, twelve G]
  simp only [map_add, map_sub, map_smul, loop_kappa L, loop_first L, loop_second L, loop_old L,
    loop_tail L, loop_both L, loop_pair L, loop_all L, loop_loop L, two_smul]
  abel

/-- The elliptic Hodge divisor after closing the two ordered branches,
in the seven corresponding columns of the marked quadratic frame. -/
theorem hodge (G : Geometry U S N P) :
    loopPush N (ellipticBoundary N loopStable) =
      (1/12 : Coefficient) • (col 10 - (2 : Coefficient) • col 11 - col 12 +
        (2 : Coefficient) • col 13 + col 14 + col 15 + (1/2 : Coefficient) • col 16) := by
  rw [← expansion L G, smul_smul, one_div, inv_mul_cancel₀ (by norm_num), one_smul]

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoopQuadratic
