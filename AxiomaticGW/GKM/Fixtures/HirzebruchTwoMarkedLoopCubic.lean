/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopQuadratic
public import AxiomaticGW.GKM.Fixtures.MarkedCubicFrame

/-! # The two ordered loop branches at cubic order

Decorate each branch before closing the loop. A cotangent landing on a
trivalent rational component is kept until its vanishing in the given
realization. On a four-point rational component it must be retained.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubic

open EquivariantCoefficients (Coefficient)
open GenusOnePsi (stableArity)
open LoopSeparatingGysin (LoopLabels loopStable markedStable loopPush)
open PsiBoundaryExpansion (tailPush tailLabels tailStable tailMainStable)
open GiventalRationalTailRestriction (divisor leftLabels rightLabels)
open TautologicalStratum (fundamental kappaGenerator)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)
open MarkedCubicFrame (excess excess_zero)
open EllipticPairVolumes (ellipticBoundary Geometry)

local notation "main" => tailMainStable stableArity 0
local notation "labels" => tailLabels (0 : Fin 1)

/-- Insert the old point and the new branch together on a trivalent tail. -/
private def attach {T : Type} [Fintype T] [DecidableEq T] (i : T)
    (x : TautologicalStratum 1 T) : TautologicalStratum 1 (Option T) :=
  ((x.relabel (Equiv.optionSubtypeNe i).symm).separating
    (fundamental 0 _ tailStable)).relabel (tailLabels i)

private def split {M T : Type} [Fintype M] [Fintype T] (s : StableArity 1 (Option M))
    (t : StableArity 0 (Option T)) (q : M ⊕ T ≃ LoopLabels) :
    TautologicalStratum 1 LoopLabels :=
  ((fundamental 1 _ s).separating (fundamental 0 _ t)).relabel q

private def inner {T : Type} [Fintype T] (s : StableArity 1 T) : TautologicalStratum 1 T :=
  (fundamental 0 _ (StableArity.double_option_iff.mpr s)).nonseparating

private def leg {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :=
  (fundamental 1 _ s).addLegPsi (Pi.single i 1)

/-- The same branch can be chosen on each of two parallel placements. -/
def branch (b : Bool) : LoopLabels := if b then some none else none

private def close (b : Bool) (x : TautologicalStratum 1 LoopLabels) :=
  (x.addLegPsi (Pi.single (branch b) 1)).nonseparating

local notation "k" => kappaGenerator 1 _ loopStable 1
local notation "old" => leg loopStable (some (some 0))
local notation "nearTail" => attach (some 0) (fundamental 1 _ markedStable)
local notation "both" => attach none (fundamental 1 _ markedStable)
local notation "farTail" => split (StableArity.option main) tailStable (leftLabels labels)
local notation "allTail" => split main tailStable.option (rightLabels labels)

-- The same kernel isomorphism test covers the cubic frame and excess graphs.
local macro "loop_iso" : tactic => `(tactic|
  (apply TautologicalStratum.mk_eq_mk_of_isomorphic?
   try rw [DecoratedStableGraph.toDecoration_eq_mk]
   decide +kernel))

private theorem close_kappa (b : Bool) : close b k = columns 24 := by
  rw [kappaGenerator, EllipticPairTopFrame.single_eq]
  cases b <;> loop_iso

private theorem close_self (b : Bool) :
    close b (leg loopStable (branch b)) = columns 26 := by
  cases b <;> loop_iso

private theorem close_other (b : Bool) :
    close b (leg loopStable (branch (!b))) = columns 27 := by
  cases b <;> loop_iso

private theorem close_old (b : Bool) : close b old = columns 28 := by
  cases b <;> loop_iso

private theorem close_inner (b : Bool) : close b (inner loopStable) = columns 44 := by
  cases b <;> loop_iso

private theorem close_both (b : Bool) : close b both = excess (.inr (1, 0)) := by
  cases b <;> loop_iso

private theorem close_all (b : Bool) : close b allTail = columns 37 := by
  cases b <;> loop_iso

private theorem close_near (b : Bool) :
    close b nearTail = if b then columns 31 else excess (.inr (1, 1)) := by
  cases b <;> loop_iso

private theorem close_far (b : Bool) :
    close b farTail = if b then excess (.inr (1, 1)) else columns 31 := by
  cases b <;> loop_iso

private def center (x : TautologicalStratum 1 (Option (Fin 1))) :=
  (attach (some 0) x).nonseparating

private theorem center_kappa : center (kappaGenerator 1 _ markedStable 1) = columns 30 := by
  rw [kappaGenerator, EllipticPairTopFrame.single_eq]
  loop_iso

private theorem center_leg (i : Option (Fin 1)) : center (leg markedStable i) = columns 31 := by
  fin_cases i <;> loop_iso

private theorem center_inner : center (inner markedStable) = columns 46 := by
  loop_iso

private theorem center_tail :
    center (attach 0 (fundamental 1 _ stableArity)) = columns 41 := by
  loop_iso

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)
    (G : Geometry U S N P)

attribute [local instance] strataRealizationModule
local notation "val" x:max => StrataRealization.map (A 1 _) (basis x)
local notation "genusTwo" x:max => StrataRealization.map (A 2 (Fin 1)) (basis x)
local notation "col" j:max => genusTwo (columns j)
local notation "ψ" => P.psi 1 _ loopStable
local notation "ν" => P.psi 1 _ markedStable

include L

private theorem map_attach {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T)
    (i : T) (x : TautologicalStratum 1 T) :
    val (attach i x) = tailPush S s i (val x) := by
  rw [attach, L.relabel 1 _ _ ((tailMainStable s i).separating tailStable) s.option,
    L.separating 1 0 _ _ (tailMainStable s i) tailStable, L.one,
    L.relabel 1 _ _ s (tailMainStable s i)]
  rfl

private theorem map_split {M T : Type} [Fintype M] [Fintype T] (s : StableArity 1 (Option M))
    (t : StableArity 0 (Option T)) (q : M ⊕ T ≃ LoopLabels) :
    val (split s t q) = divisor S s t q := by
  rw [split, L.relabel 1 _ _ (s.separating t) loopStable q, L.separating 1 0 _ _ s t,
    L.one, L.one]
  rfl

private theorem map_leg {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :
    val (leg s i) = P.psi 1 _ s i := by
  rw [leg, (A 1 T).map_addLegPsi_one P s (L.leg 1 _ s), L.one, one_mul]

private theorem map_inner {T : Type} [Fintype T] (s : StableArity 1 T) :
    val (inner s) = N.push 0 _ s 1 := by
  rw [inner, L.nonseparating 0 _ s, L.one]

private theorem map_kappa {T : Type} [Fintype T] (s : StableArity 1 T) :
    val (kappaGenerator 1 _ s 1) = P.kappa U 1 _ s 1 :=
  (A 1 T).map_kappaGenerator (A 1 (Option T)) U P s 1
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.one _ _ _)

private theorem map_close (b : Bool) (x : TautologicalStratum 1 LoopLabels) :
    loopPush N (val x * ψ (branch b)) = genusTwo (close b x) := by
  rw [close, L.nonseparating 1 _ HodgeDegreeOneRealization.stable,
    (A 1 _).map_addLegPsi_one P loopStable (L.leg 1 _ loopStable)]
  rfl

private theorem map_center (x : TautologicalStratum 1 (Option (Fin 1))) :
    loopPush N (tailPush S markedStable (some 0) (val x)) = genusTwo (center x) := by
  rw [center, L.nonseparating 1 _ HodgeDegreeOneRealization.stable,
    map_attach L markedStable]
  rfl

private theorem map_tail {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :
    val (attach i (fundamental 1 _ s)) = tailPush S s i 1 := by
  rw [map_attach L s, L.one]

/-- Each of the two ordered flags gives the same squared cotangent column. -/
theorem square (b : Bool) : loopPush N (ψ (branch b) ^ 2) = col 26 := by
  rw [pow_two, ← close_self b, ← map_close L, map_leg L]

/-- The two distinct flags give the mixed column, without a factorial. -/
theorem mixed : loopPush N (ψ none * ψ (some none)) = col 27 := by
  rw [← close_other true, ← map_close L, map_leg L]
  rfl

/-- Both poles on the marked elliptic source of the trivalent center
lead to the same decorated parallel pair after gluing. -/
theorem center_psi (i : Option (Fin 1)) :
    loopPush N (tailPush S markedStable (some 0) (ν i)) = col 31 := by
  rw [← center_leg i, ← map_center L, map_leg L]

include G

/-- The rational center contributes a further node. Thus its Hodge
term only requires the elliptic divisor on the two-marked source. -/
theorem center_hodge :
    (12 : Coefficient) • loopPush N
      (tailPush S markedStable (some 0) (ellipticBoundary N markedStable)) =
      col 30 - (2 : Coefficient) • col 31 + (1/2 : Coefficient) • col 46 + col 41 := by
  have h := HirzebruchTwoMarkedNodeQuadraticHodge.marked G
  rw [← map_kappa L, ← map_leg L, ← map_leg L, ← map_inner L, ← map_tail L] at h
  rw [← map_smul, ← map_smul, h]
  simp only [map_add, map_sub, map_smul, map_center L, center_kappa, center_leg, center_inner,
    center_tail, two_smul]
  abel

/-- The cotangent on one specified branch times the three-marked
elliptic Hodge class. One of the two parallel placements vanishes,
as does the placement with both branches on the trivalent tail. -/
theorem branch_hodge (b : Bool) :
    (12 : Coefficient) • loopPush N (ellipticBoundary N loopStable * ψ (branch b)) =
      col 24 - col 28 - col 26 - col 27 + (1/2 : Coefficient) • col 44 + col 31 + col 37 := by
  have h := HirzebruchTwoMarkedLoopQuadratic.twelve G
  rw [← map_kappa L, ← map_leg L, ← map_leg L, ← map_leg L, ← map_inner L,
    ← map_tail L, ← map_tail L, ← map_split L, ← map_split L] at h
  rw [← map_smul, ← smul_mul_assoc, h]
  simp only [add_mul, sub_mul, smul_mul_assoc, map_add, map_sub, map_smul, map_close L,
    close_kappa, close_old, close_inner, close_both, close_near, close_far, close_all,
    excess_zero L]
  have hs := close_self b
  have ho := close_other b
  cases b <;>
    simp only [branch, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs ho <;>
    simp only [hs, ho, Bool.false_eq_true, ↓reduceIte, excess_zero L, add_zero]
  abel

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubic
