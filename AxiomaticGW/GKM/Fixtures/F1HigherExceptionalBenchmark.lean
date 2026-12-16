/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.F1HigherExceptionalFrame
public import AxiomaticGW.Surfaces.Fixtures.F1HigherExceptionalSingletons

/-! # Numerical consequences of the signed transfer on 3E and 4E

The string and dilaton insertions contribute the factors one and three.
The primary exceptional divisor contributes minus the multiplicity and
the cup correction. On a surviving unit the correction is the exceptional
singleton. On a surviving exceptional divisor it is minus the point singleton.
-/

@[expose] public section
namespace AxiomaticGW.GKM.F1HigherExceptionalBenchmark
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants
open F1HigherExceptionalHyperplane (X beta degree)
open F1HigherExceptionalFrame (block)

/-- Ordinary singletons for all four basis states on a fixed exceptional multiple. -/
def vector (b : Bool) : SurfaceBasisLabel X → ℚ
  | .unit => F1HigherExceptional.values b 0
  | .hyperplane => 0
  | .exceptional _ => F1HigherExceptional.values b 1
  | .point => F1HigherExceptional.values b 2

private theorem singletons (b : Bool) (a : SurfaceBasisLabel X) :
    queryValue? 0 (SingletonTransfer.request (beta b) a) = some (vector b a) := by
  cases a with
  | unit => cases b <;> exact F1HigherExceptional.accepted _ 0
  | hyperplane => cases b <;> exact F1HigherExceptionalHyperplane.accepted _
  | exceptional i =>
    have hi : i = 0 := @Subsingleton.elim (Fin 1) _ i 0
    subst i
    cases b <;> exact F1HigherExceptional.accepted _ 1
  | point => cases b <;> exact F1HigherExceptional.accepted _ 2

/-- The ordered query indexed by effective class, surviving label and equation. -/
abbrev requests := F1HigherExceptionalFrame.request

/-- Closed rational values including both terms of the primary divisor equation. -/
def values (i : Fin 28) : ℚ :=
  let v := vector (block i)
  let n := (i.val % 14 - 2) % 6 / 2
  let unit := i.val % 2 = 0
  let z := if unit then v .unit else v (.exceptional 0)
  match n with
  | 0 => z
  | 1 => 3 * z
  | _ => -(degree (block i) : ℚ) * z + if unit then v (.exceptional 0) else -v .point

/-- Each computation retains the full ordered request. -/
theorem accepted (i : Fin 28) : CheckedDescendant 0 (requests i) (values i) := by
  apply F1HigherExceptionalFrame.accepted i (singletons (block i))
  fin_cases i <;> decide +kernel

/-- Every request in the enlarged numerical frame has an ordinary certificate. -/
theorem covered_checked {q : SurfaceQuery .hirzebruchOne}
    (h : q ∈ F1HigherExceptionalFrame.covered) :
    FewMarkingQuery q ∧ ∃ z, CheckedDescendant 0 q z :=
  F1HigherExceptionalFrame.covered_checked accepted h

end AxiomaticGW.GKM.F1HigherExceptionalBenchmark
