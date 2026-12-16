/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceWeights

/-! # The four one-marked divisor columns at twice the exceptional class

Use the order ψ, κ, raw loop, raw separating. In the moving frame the
degree of the insertion restriction must be distributed along with the
inverse metric and the linear loop or quadratic translation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedWeights

open EquivariantCoefficients
open HirzebruchTwoWindow (triple)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "Series" => NovikovSeries (SurfaceTarget.effective X) Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series

/-- Packet weights on a flat basis vector. Each triple retains all six
ordered allocations of the class, including the three placements of E + E. -/
def entry (P : Mat) (h : Fin 4 → Series) (R : ℕ → Mat)
    (T : ℕ → Fin 4 → Series) (j : Fin 4) : Fin 4 → Coefficient :=
  ![-(∑ i, ∑ k, triple (h i) (R 1 i k) (P k j)),
    ∑ i, triple (h i) (T 2 i) (P i j),
    (∑ i, triple (h i) (R 1 i i) (P i j)) / 2,
    ∑ i, ∑ k, triple (h i) (R 1 k i) (P i j)]

/-- Coefficient of the ordered loop after summing the two wall orientations. -/
def loopWeight (a : Fin 4 → Coefficient) : Coefficient :=
  x * y * (4 * (x + y) * a 0 + (x ^ 2 + 6 * x * y + y ^ 2) * a 2) /
    (12 * (x - y) ^ 4)

/-- The four weights before any tautological relations are imposed. -/
def weights (a : Fin 4 → Coefficient) : Fin 4 → Coefficient :=
  let b := loopWeight a
  ![10 * b, a 2 - 10 * b, b, 14 * b]

end AxiomaticGW.GKM.HirzebruchTwoMarkedWeights
