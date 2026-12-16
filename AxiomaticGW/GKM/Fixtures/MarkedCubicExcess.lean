/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame
public import AxiomaticGW.GKM.GiventalKappaRealization

/-! # The thirteen omitted cubic strata

Four decorations have degree two on an elliptic leaf. The other nine put
one decoration on a trivalent rational component. In each case the class
vanishes on that component before the remaining graph is glued.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedCubicFrame

open TautologicalStratum StrataModule
open EllipticPairTopFrame (kappaPower)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)

namespace Excess

theorem marked : StableArity 1 (Option (Fin 1)) := by norm_num [StableArity]

/-- Degree-two decorations on a one-flag elliptic leaf of dimension one. -/
def leaf : Fin 4 → TautologicalStratum 1 (Option (Fin 0)) :=
  let h := oneVertex 1 _ handleStable
  ![h (kappaPower 2 1) 0, h (kappaPower 1 2) 0, h (kappaPower 1 1) (Pi.single none 1),
    h 0 (Pi.single none 2)]

/-- The three positive decorations needed on the trivalent rational component. -/
def tail : Fin 3 → TautologicalStratum 0 (Option (Fin 2)) :=
  let h := oneVertex 0 _ zero_option_fin_two
  ![h (kappaPower 1 1) 0, h 0 (Pi.single none 1), h 0 (Pi.single (some 1) 1)]

/-- Glue a marked elliptic component to one with only the attaching flag. -/
def attach (x : TautologicalStratum 1 (Option (Fin 1)))
    (y : TautologicalStratum 1 (Option (Fin 0))) :=
  (x.separating y).relabel (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)

/-- Undecorated elliptic source with a marking and an attaching flag. -/
def markedPoint := fundamental 1 _ marked

/-- Undecorated elliptic source carrying only the node. -/
def handle := fundamental 1 _ handleStable

/-- Label the two flags of the loop before attaching the rational component. -/
def loopLabels : Option (Fin 2) ≃ Option (Option (Option (Fin 0))) :=
  ((finSuccEquiv 1).trans (finSuccEquiv 0).optionCongr).optionCongr

/-- Keep the old marking when joining the last two flags of parallel edges. -/
def pairLabels : Fin 2 ⊕ Fin 1 ≃ Option (Option (Fin 1)) :=
  (finSumFinEquiv.trans (finSuccEquiv 2)).trans (finSuccEquiv' (1 : Fin 2)).optionCongr

/-- Identify the remaining flag for the second separating gluing. -/
def chainLabels : Fin 2 ⊕ Fin 0 ≃ Option (Fin 1) :=
  finSumFinEquiv.trans (finSuccEquiv 1)

/-- Attach a rational vertex by a bridge and a loop, two parallel edges,
or a pair of bridges. In the latter two cases label 1 is the old mark. -/
def attachTail (x : TautologicalStratum 0 (Option (Fin 2))) :
    Fin 3 → TautologicalStratum 2 (Fin 1) :=
  ![attach markedPoint (x.relabel loopLabels).nonseparating,
    ((x.separating markedPoint).relabel pairLabels).nonseparating,
    attach ((x.separating handle).relabel chainLabels) handle]

end Excess

open Excess

/-- The four elliptic and nine rational excesses in the formal graph quotient. -/
def excess : Fin 4 ⊕ Fin 3 × Fin 3 → TautologicalStratum 2 (Fin 1) :=
  Sum.elim (fun i ↦ attach markedPoint (leaf i)) (fun p ↦ attachTail (tail p.1) p.2)

theorem excess_codimension : ∀ j, (excess j).codimension = 3 := by
  decide +kernel

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

private theorem leaf_zero (j : Fin 4) : (A 1 _).map (basis (leaf j)) = 0 := by
  have h : ∀ k, (leaf k).codimension = 2 := by decide +kernel
  apply C.eq_zero_of_dimension_lt 1 _ handleStable _ _ ((A 1 _).map_basis_degree (leaf j))
  rw [h]
  decide

private theorem tail_zero (j : Fin 3) : (A 0 _).map (basis (tail j)) = 0 := by
  have h : ∀ k, (tail k).codimension = 1 := by decide +kernel
  apply C.eq_zero_of_dimension_lt 0 _ zero_option_fin_two _ _ ((A 0 _).map_basis_degree (tail j))
  rw [h]
  decide

include L

/-- Component dimension kills each discarded class. Only relabelling and
the two elementary gluing operations propagate the zero to the target. -/
theorem excess_zero (j) : (A 2 (Fin 1)).map (basis (excess j)) = 0 := by
  have st : StableArity 2 (Fin 1) := by norm_num [StableArity]
  have bridge := L.separating 1 1 _ _ marked handleStable
  have labels := L.relabel 2 _ _ (StableArity.separating marked handleStable) st
    (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)
  rcases j with i | ⟨i, k⟩
  · change (A 2 _).map (basis (attach markedPoint (leaf i))) = 0
    rw [attach, labels, bridge, leaf_zero, TensorProduct.tmul_zero, map_zero, map_zero]
  change (A 2 _).map (basis (attachTail (tail i) k)) = 0
  fin_cases k
  · change (A 2 _).map (basis (attach markedPoint ((tail i).relabel loopLabels).nonseparating)) = 0
    rw [attach, labels, bridge, L.nonseparating 0 _ handleStable,
      L.relabel 0 _ _ zero_option_fin_two (StableArity.double_option_iff.mpr handleStable),
      tail_zero, map_zero, map_zero, TensorProduct.tmul_zero, map_zero, map_zero]
  · change (A 2 _).map (basis
      (((tail i).separating markedPoint).relabel pairLabels).nonseparating) = 0
    rw [L.nonseparating 1 _ st, L.relabel 1 _ _ (StableArity.separating zero_option_fin_two marked)
      (StableArity.double_option_iff.mpr st), L.separating 0 1 _ _ zero_option_fin_two marked,
      tail_zero, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  · change (A 2 _).map (basis
      (attach (((tail i).separating handle).relabel chainLabels) handle)) = 0
    rw [attach, labels, bridge,
      L.relabel 1 _ _ (StableArity.separating zero_option_fin_two handleStable) marked,
      L.separating 0 1 _ _ zero_option_fin_two handleStable, tail_zero,
      TensorProduct.zero_tmul, map_zero, map_zero, TensorProduct.zero_tmul, map_zero, map_zero]

end AxiomaticGW.GKM.MarkedCubicFrame
