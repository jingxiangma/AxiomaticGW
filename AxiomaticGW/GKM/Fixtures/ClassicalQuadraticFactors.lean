/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EquivariantCoefficients

/-! # Classical graph factors through codimension two

The same fixed-point leg, flag and translation coefficients apply in every
genus. Their genus-dependent vertex normalization is applied separately.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open EquivariantCoefficients

/-- The three possible external inverse-loop coefficients through codimension two. -/
def leg (b : Coefficient) : ℕ → Coefficient
  | 0 => 1
  | 1 => -b
  | 2 => b ^ 2 / 2
  | _ => 0

/-- The edge itself has codimension one, leaving at most one incident ψ. -/
def flag (e b : Coefficient) : ℕ × ℕ → Coefficient
  | (0, 0) => e * b
  | (0, 1) | (1, 0) => -(e * b ^ 2 / 2)
  | _ => 0

/-- Kappa coefficients from the unordered two-mark translation, after the κ₂
piece from the double pushforward cancels the cubic one-mark translation. -/
def translation (b : Coefficient) : ℕ × ℕ → Coefficient
  | (0, 0) => 1
  | (1, 0) => b
  | (2, 0) => b ^ 2 / 2
  | _ => 0

end AxiomaticGW.GKM.GenusTwoClassicalQuadratic
