/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationTripleData
public import AxiomaticGW.GKM.Fixtures.CalibrationSewingFrame
public import AxiomaticGW.GKM.Fixtures.BlowupTwoExceptionalGraphSupport

/-! # The two-point sewing frame at the sum of the three generators

The two rulings and the disconnected exceptional sum are the proper
two-generator classes. Both orientations of each split occur. At order
three the exceptional sum needs a coefficient absent from the archive.
The connected support is empty there, for either required power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.CalibrationTriple
open EquivariantCoefficients
open SmallQuantumGeneratorComparison (state)

/-- The effective generators are E₁, E₂ and the strict transform of their line. -/
abbrev X := SurfaceTarget.blowupTwo

/-- Matrices in the original ordered flat basis. -/
abbrev Mat := Matrix (Fin 5) (Fin 5) Coefficient

/-- Total curve class in Mori coordinates. -/
def beta : X.Curve := ![1, 1, 1]

/-- The two positive inverse-loop orders with a nontrivial interior. -/
def power (b : Bool) : ℕ := if b then 3 else 2

/-- Position of the full-class two-point form. -/
def endpoint (b : Bool) : Fin 15 := if b then 14 else 13

/-- Full class, inverse-loop power and cotangent exponent at the retained mark. -/
def key (i : Fin 15) : X.Curve × ℕ × ℕ := CalibrationTripleData.key i

/-- Ordered node and retained-input form. -/
def paired (i : Fin 15) : Mat := CalibrationTripleData.paired x y i

/-- Operator with raised node coordinate. -/
def operator (i : Fin 15) : Mat := CalibrationTripleData.operator x y i

theorem labels : CalibrationTripleData.labels = state X := by rfl

theorem key_power (i : Fin 15) : (key i).2.1 = (key i).2.2 + 1 := by
  revert i
  decide +kernel

theorem endpoint_key (b : Bool) :
    (key (endpoint b)).1 = beta ∧ (key (endpoint b)).2.1 = power b := by
  cases b <;> decide +kernel

/-- Only the second power at the disconnected degree needs a separate graph argument. -/
theorem provenance (i : Fin 15) : CalibrationTripleData.archived i = false ↔ i = 12 := by
  revert i
  decide +kernel

theorem mixed_key (i : Fin 15) (hi : i = 5 ∨ i = 12) :
    (key i).1 = ![1, 1, 0] := by
  rcases hi with rfl | rfl <;> decide +kernel

/-- Both displayed zero matrices will be compared to the empty connected sum. -/
theorem mixed_zero (i : Fin 15) (hi : i = 5 ∨ i = 12) :
    paired i = 0 ∧ operator i = 0 := by
  rcases hi with rfl | rfl <;> constructor <;> funext a b <;> fin_cases a <;> fin_cases b <;> rfl

/-- Ordered positive tail indices. At power three the first six terms have
power one on the left, the remaining six have power two on the left. -/
def cuts (b : Bool) : List (Fin 15 × Fin 15) :=
  if b then [(0,10), (1,11), (2,12), (3,7), (4,8), (5,9),
             (7,3), (8,4), (9,5), (10,0), (11,1), (12,2)]
  else [(0,3), (1,4), (2,5), (3,0), (4,1), (5,2)]

/-- The left leg uses the opposite loop parameter. -/
def weight (p : Fin 15 × Fin 15) : Mat :=
  ((-1 : Coefficient)^(key p.1).2.1) • ((paired p.1).transpose * operator p.2)

end AxiomaticGW.GKM.CalibrationTriple
