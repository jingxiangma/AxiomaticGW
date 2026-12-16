/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoFrame

/-! # Unmarked genus-two Picard equations in the ordered graph frame

Each ordered boundary counts its generic divisor twice. The separating
coefficient of the unmarked Picard row is therefore 21, half the marked
coefficient appearing in `HodgeGenusTwoPicard`. Both the vanishing of the
row and the geometric Hodge identification are explicit hypotheses.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open RelationCertificate
open StrataModule (basis)

/-- Divisor columns in the order used by the unmarked frame. -/
def picardColumns : Fin 3 → TautologicalStratum 2 (Fin 0) := ![kappa, irr, sep]

/-- The discriminant relation in logarithmic kappa and raw gluing conventions. -/
def picardRow : Coordinates 3 := ![-30, 3, 21]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

/-- The geometric first Hodge class, its Mumford expression and vanishing
of the unmarked genus-two divisor relation. -/
structure Picard (Z : StrataRealization C 2 (Fin 0)) where
  /-- The first Hodge class on the ambient unmarked space. -/
  hodge : C.H 2 (Fin 0)
  /-- Both ordered boundary classes have multiplicity two. -/
  mumford : algebraMap ℚ K 12 • hodge = Z.map (basis kappa) +
    algebraMap ℚ K (1 / 2) • (Z.map (basis irr) + Z.map (basis sep))
  /-- Geometric validity of the three-column equation. -/
  row : Z.map (interpret picardColumns picardRow) = 0

namespace Picard

attribute [local instance] strataRealizationModule

variable {Z : StrataRealization C 2 (Fin 0)} (B : Picard Z)

local notation "k" => Z.map (basis kappa)
local notation "a" => Z.map (basis irr)
local notation "b" => Z.map (basis sep)

include B in
private theorem row_eq : (-30 : ℚ) • k + (3 : ℚ) • a + (21 : ℚ) • b = 0 := by
  simpa only [interpret_apply, picardColumns, picardRow, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, add_zero, add_assoc,
    map_add, map_smul] using B.row

/-- The ordered irreducible boundary has class 28λ₁ − 4κ₁. -/
theorem irr_eq : a = algebraMap ℚ K 28 • B.hodge - algebraMap ℚ K 4 • k := by
  change a = (28 : ℚ) • B.hodge - (4 : ℚ) • k
  have h : (12 : ℚ) • B.hodge = k + (1 / 2 : ℚ) • (a + b) := B.mumford
  apply sub_eq_zero.mp
  calc
    _ = (-7 / 3 : ℚ) • ((12 : ℚ) • B.hodge - (k + (1 / 2 : ℚ) • (a + b))) -
        (1 / 18 : ℚ) • ((-30 : ℚ) • k + (3 : ℚ) • a + (21 : ℚ) • b) := by module
    _ = 0 := by rw [h, sub_self, B.row_eq, smul_zero, smul_zero, sub_zero]

/-- The ordered separating boundary has class 2κ₁ − 4λ₁. -/
theorem sep_eq : b = algebraMap ℚ K 2 • k - algebraMap ℚ K 4 • B.hodge := by
  change b = (2 : ℚ) • k - (4 : ℚ) • B.hodge
  have h : (12 : ℚ) • B.hodge = k + (1 / 2 : ℚ) • (a + b) := B.mumford
  apply sub_eq_zero.mp
  calc
    _ = (1 / 3 : ℚ) • ((12 : ℚ) • B.hodge - (k + (1 / 2 : ℚ) • (a + b))) +
        (1 / 18 : ℚ) • ((-30 : ℚ) • k + (3 : ℚ) • a + (21 : ℚ) • b) := by module
    _ = 0 := by rw [h, sub_self, B.row_eq, smul_zero, smul_zero, add_zero]

end Picard
end AxiomaticGW.GKM.GiventalGenusTwoBoundary
