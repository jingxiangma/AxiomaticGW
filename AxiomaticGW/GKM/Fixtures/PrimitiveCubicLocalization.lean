/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWall

/-! # The first cotangent moment on a primitive genus-two wall

The support and wall-frame theorems give one unramified edge in a
primitive degree. The image of the unique marking distinguishes its
end. Of the three distributions of genus none can be omitted, even
though the sum vanishes separately at each marked endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicLocalization

open EquivariantCoefficients SemisimpleCalibration PrimitiveCubicWall
open PrimitiveCalibrationEdges (fan wall tangent Active)
open PrimitiveCubicVertex (normalized)
open BlowupQuantumIdempotents (Direction Index)

variable (X : SurfaceTarget) (d : Direction X) (t : Fin 3)

/-- Native edge and source factors prior to evaluation of the target insertion. -/
def raw? (b : Bool) (g : Fin 3) : Option Coefficient := do
  let e ← SurfaceLocalizationEdge.atEdge? (fan X) (wall X t) 1
  let l ← vertex? X t b g 0
  let r ← vertex? X t b g 1
  return e * (l * r)

/-- The three ratios in order of the genus at the marked vertex. -/
def ratio (g : Fin 3) : Coefficient := ![1 / 1152, 1 / 576, -1 / 384] g

theorem ratio_eq (w : Coefficient) (hw : w ≠ 0) (g : Fin 3) :
    normalized g true w * normalized g.rev false (-w) = ratio g := by
  fin_cases g <;> norm_num [normalized, Fin.rev, ratio, Matrix.cons_val_two] <;>
    field_simp
  ring

/-- The character contribution before the restriction of the marked insertion.
The product of the two vertex factors is independent of the marked end. -/
def locus (g : Fin 3) : Coefficient :=
  (presentation X).weights d t * tangent X t * ratio g

/-- No failed vertex or edge evaluation is discarded in the closed formula. -/
theorem checked (h : Active X d t) (b : Bool) (g : Fin 3) :
    raw? X t b g = some (locus X d t g) := by
  have hw : outgoingWeight X t b ≠ 0 := by
    cases b
    · exact PrimitiveCalibrationEdges.tangent_ne_zero X t
    · exact neg_ne_zero.mpr (PrimitiveCalibrationEdges.tangent_ne_zero X t)
  rw [raw?, PrimitiveCalibrationEdges.deformation X d t h, (vertices X t b g).1,
    (vertices X t b g).2]
  change some (_ * (normalized g true (outgoingWeight X t b) *
    normalized g.rev false (-outgoingWeight X t b))) = _
  rw [ratio_eq _ hw, locus]

/-- Each marking placement contributes zero after the genus distribution is summed. -/
theorem wall_sum : ∑ g, locus X d t g = 0 := by
  simp only [locus, ← Finset.mul_sum]
  norm_num [Fin.sum_univ_three, ratio, Matrix.cons_val_two]

/-- First descendant for arbitrary fixed-point restrictions, keeping the full curve class. -/
def value (a : Index X → Coefficient) : Coefficient :=
  ∑ t, if Active X d t then
    ∑ b, ∑ g, a (point X t b) * locus X d t g
  else 0

theorem vanishes (a : Index X → Coefficient) : value X d a = 0 := by
  simp only [value, ← Finset.mul_sum, wall_sum, mul_zero, Finset.sum_const_zero, ite_self]

end AxiomaticGW.GKM.PrimitiveCubicLocalization
