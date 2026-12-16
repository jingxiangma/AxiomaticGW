/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
public import AxiomaticGW.GKM.Fixtures.MarkedCubicExcess
public import AxiomaticGW.GKM.Fixtures.LoopSeparatingGysin
public import AxiomaticGW.Tautological.RationalTailPullback

/-! # Separating sources for the marked exceptional double in codimension three

The ordered source has dimensions two and one. A contribution therefore
has a divisor on each side or a top class on the marked side. Four formal
top classes put a positive decoration on a trivalent rational component.
They map to the already checked excess strata and vanish after realization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicFrame

open EquivariantCoefficients (Coefficient)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush)
open GenusOnePsi (stableArity)
open GenusTwoClassicalCubicRows (columns)
open MarkedCubicFrame (excess excess_zero)
open MarkedCubicFrame.Excess (attach handle)
open PsiBoundaryExpansion (tailExpression)
open TautologicalStratum (fundamental kappaGenerator oneVertex)
open StrataModule (basis)
open scoped TensorProduct

local notation "M" => Option (Fin 1)
local notation "B" => Option (Fin 0)

/-- Divisors of the marked component. Label zero of the original elliptic
pair becomes the node, label one the retained external marking. -/
def left : Fin 5 → TautologicalStratum 1 M :=
  ![kappaGenerator 1 _ markedStable 1,
    oneVertex 1 _ markedStable 0 (Pi.single none 1),
    oneVertex 1 _ markedStable 0 (Pi.single (some 0) 1),
    (fundamental 0 _ (StableArity.double_option_iff.mpr markedStable)).nonseparating,
    (tailExpression 1 _ stableArity 0).stratum]

/-- The other side carries only the attaching mark. -/
def right : Fin 3 → TautologicalStratum 1 B :=
  ![kappaGenerator 1 _ unmarkedStable 1,
    oneVertex 1 _ unmarkedStable 0 (Pi.single none 1),
    (fundamental 0 _ (StableArity.double_option_iff.mpr unmarkedStable)).nonseparating]

/-- Ordered pairs of divisors in the cubic graph order. -/
def pairColumn : Fin 5 → Fin 3 → Fin 49 :=
  ![![7, 12, 32], ![9, 16, 34], ![8, 15, 33], ![36, 40, 47], ![20, 21, 42]]

/-- Attach a fundamental elliptic leaf to the first of the two marks. -/
def topSource (j : Fin 19) : TautologicalStratum 1 M :=
  (EllipticPairTopFrame.columns j).relabel (finSuccEquiv 1)

/-- The three types of excess correspond to κ, a flag and the original
marking on the rational center. The two attaching flags give the same
stratum after gluing the unmarked elliptic leaf. -/
def topColumn : Fin 19 → Fin 49 ⊕ Fin 3 :=
  ![.inl 10, .inl 11, .inl 14, .inl 13, .inl 19, .inl 17, .inl 18,
    .inl 35, .inl 39, .inl 38, .inl 37, .inl 20, .inl 21,
    .inr 0, .inr 1, .inr 1, .inr 2, .inl 42, .inl 41]

set_option maxRecDepth 12000 in
-- The computations compare the decorated quotient representatives directly.
theorem pair_column : ∀ i j, attach (left i) (right j) = columns (pairColumn i j) := by
  simp only [left, right, kappaGenerator, EllipticPairTopFrame.single_eq,
    ← GenusTwoClassicalCubic.columns_eq, GenusTwoClassicalCubicRows.representative,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

set_option maxRecDepth 12000 in
theorem top_column : ∀ i, attach (topSource i) handle =
    Sum.elim columns (fun j ↦ excess (.inr (j, 2))) (topColumn i) := by
  simp only [topSource, ← EllipticPairTopFrame.columns_eq, EllipticPairTopFrame.representative,
    show columns = _ from (funext GenusTwoClassicalCubic.columns_eq).symm,
    GenusTwoClassicalCubicRows.representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

local notation "Z" => A 2 (Fin 1)
local notation "col" j:max => StrataRealization.map (A 2 (Fin 1)) (basis (columns j))

include L

theorem split (x : TautologicalStratum 1 M) (y : TautologicalStratum 1 B) :
    separatingPush S ((A 1 M).map (basis x) ⊗ₜ[Coefficient] (A 1 B).map (basis y)) =
      (Z).map (basis (attach x y)) := by
  rw [attach, L.relabel 2 _ _ (markedStable.separating unmarkedStable)
    HodgeDegreeOneRealization.stable (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1),
    L.separating 1 1 _ _ markedStable unmarkedStable]
  rfl

theorem pair (i : Fin 5) (j : Fin 3) :
    separatingPush S ((A 1 M).map (basis (left i)) ⊗ₜ[Coefficient] (A 1 B).map (basis (right j))) =
      col (pairColumn i j) := by
  rw [split L, pair_column]

theorem top (i : Fin 19) :
    separatingPush S ((A 1 M).map (basis (topSource i)) ⊗ₜ[Coefficient] 1) =
      Sum.elim (fun j ↦ col j) (fun _ ↦ 0) (topColumn i) := by
  have h : (A 1 B).map (basis handle) = 1 := L.one _ _ _
  rw [← h, split L, top_column]
  cases topColumn i with
  | inl => rfl
  | inr j => exact excess_zero L (.inr (j, 2))

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicFrame
