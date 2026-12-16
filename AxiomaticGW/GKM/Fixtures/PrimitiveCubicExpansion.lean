/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBackground
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicResponse

/-! # Extracting the moving and pure loop terms at a primitive class

The input is a proposed cubic matrix in the moving coordinates, before
removing the classical Bernoulli series. We extract the coefficient of
the genus-two handle and the moving insertion over the square-zero ring.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicExpansion

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicConnection (variation ClassicalPart Equation)
open FirstOrderFixedPoints
open PrimitiveTaylorTranslation (offDiagonal)
open PrimitiveElliptic (moving linear)
open EllipticClassicalDiagonal (diagonal)

variable (X : SurfaceTarget) (d : Direction X)
local notation "R" => request X
local notation "F" => presentation X

/-- The marked state and one power of the handle element, relative to the
classical Euler factor already in the genus-two Hodge vertex. -/
def motion (a : Index X → Coefficient) (i : Index X) : Coefficient :=
  ((spectrum (R).euler (F).pairs (F).weights (flat a) i *
    inverseNorm (R).euler (F).pairs (F).weights i).snd d) / (R).euler i

theorem motion_eq (a : Index X → Coefficient) (i : Index X) :
    motion X d a i = moving X d a i + 2 * moving X d (Pi.single i 1) i * a i := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  simp only [motion, TrivSqZeroExt.snd_mul, spectrum, inverseNorm, TrivSqZeroExt.fst_mk,
    TrivSqZeroExt.snd_mk, op_smul_eq_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    flat, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, Pi.zero_apply, zero_add,
    show constPart (flat a : Index X → Scalars Coefficient (Direction X)) = a from rfl, moving]
  field_simp
  ring

/-- Entry of the pure positive factor at order `m + 1`. At order three the
two lower mixed terms come from the input column of the classical loop. -/
def pureEntry (Y : Mat X) (m : Fin 3) (i j : Index X) : Coefficient :=
  if m = 2 then variation X d Y i j -
    linear X d 0 i j * (diagonal X j ^ 2 / 2) - offDiagonal X d 2 i j * diagonal X j
  else offDiagonal X d (m.val + 1) i j

/-- Removing the two mixed terms does not change the diagonal. -/
theorem pure_diagonal (Y : Mat X) (i : Index X) :
    pureEntry X d Y 2 i i = variation X d Y i i := by
  simp only [pureEntry, if_true, PrimitiveElliptic.linear_diagonal, Pi.zero_apply,
    offDiagonal, zero_mul, sub_zero]

/-- Off the diagonal the matrix equation determines every pure entry through order three. -/
theorem pure_off (Y : Mat X) (hY : ClassicalPart X 3 Y) (hQ : Equation X (quadratic X) Y)
    (m : Fin 3) (i j : Index X) (hij : i ≠ j) :
    pureEntry X d Y m i j = offDiagonal X d (m.val + 1) i j := by
  by_cases h : m = 2
  · subst m
    rw [pureEntry, if_pos rfl, PrimitiveCubicDiagonal.off_diagonal X Y hY hQ d i j hij,
      PrimitiveCubicConnection.cubic_variation, PrimitiveCubicTransport.cubic]
    change _ = offDiagonal X d 3 i j
    ring
  rw [pureEntry, if_neg h]

end AxiomaticGW.GKM.PrimitiveCubicExpansion
