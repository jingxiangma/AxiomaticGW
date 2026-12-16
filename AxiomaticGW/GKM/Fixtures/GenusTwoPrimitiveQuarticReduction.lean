/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuartic
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHighReduction

/-! # Fixed-wall contraction for the primitive genus-two fourth descendant

The moving insertion and the inverse norm both occur in the topological term.
The rational tails carry the three remaining Hodge moments. At power zero they
also include both placements where the markings meet at one endpoint.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open BlowupQuantumIdempotents (Index Direction)
open FirstOrderFixedPoints PrimitiveCalibrationEdges PrimitiveCalibrationPowers

variable (X : SurfaceTarget) (d : Direction X)

/-- One cubic wall in the primitive variation of the genus-two topological trace. -/
def topWall (α el er bl br : Coefficient) : Coefficient :=
  α * ((br-bl)*(el^2+er^2) + 2*(br*er^2-bl*el^2))

/-- The diagonal change of the inverse norm occurs with opposite signs at the two ends. -/
theorem topological_walls (a : Index X → Coefficient) :
    topological X d a = ∑ t,
      let p := (presentation X).pairs t
      let e := (request X).euler
      topWall ((presentation X).weights d t) (e p.left) (e p.right) (a p.left) (a p.right) := by
  let e := (request X).euler
  let p := (presentation X).pairs
  let α := (presentation X).weights d
  let inc (t : Fin 3) (i : Index X) : Coefficient :=
    (if i = (p t).left then e i else 0) + (if i = (p t).right then e i else 0)
  change (∑ i, (e i * (∑ t, α t * (p t).diff a * inc t i) +
    2 * e i * (∑ t, α t * (p t).diff (Pi.single i 1) * inc t i) * a i)) = _
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hn : (p t).left ≠ (p t).right := (wall_endpoints X t).2.2
  have term (i : Index X) : e i * (α t * (p t).diff a * inc t i) +
      2 * e i * (α t * (p t).diff (Pi.single i 1) * inc t i) * a i =
      (if i = (p t).left then α t * (e i)^2 * (a (p t).right - 3*a i) else 0) +
      (if i = (p t).right then α t * (e i)^2 * (3*a i - a (p t).left) else 0) := by
    by_cases hl : i = (p t).left
    · subst i
      simp only [inc, Pair.diff, Pi.single_apply, if_true, if_neg hn, if_neg hn.symm,
        add_zero, zero_sub]
      ring
    · by_cases hr : i = (p t).right
      · subst i
        simp only [inc, Pair.diff, Pi.single_apply, if_true, if_neg hn, if_neg hn.symm,
          zero_add, sub_zero]
        ring
      · simp only [inc, if_neg hl, if_neg hr, add_zero, mul_zero, zero_mul]
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, topWall]
  change _ = α t * ((a (p t).right-a (p t).left)*((e (p t).left)^2+(e (p t).right)^2) +
    2*(a (p t).right*(e (p t).right)^2-a (p t).left*(e (p t).left)^2))
  ring

/-- Combined topological and rational-tail contributions of an active oriented wall. -/
def wallValue (α w el sl er sr bl br : Coefficient) : Coefficient :=
  topWall α el er bl br / 1152 + α *
    (-12*w*(br-bl)*(el*sl-er*sr) + 7*w^2*(br*sl^2-bl*sr^2) -
      2*w^3*(br*sl+bl*sr))/5760

/-- One rational function per active wall, with both torus characters retained. -/
theorem value_walls (j : Index X) : value X d j =
    ∑ t, if Active X d t then
      let p := (presentation X).pairs t
      let r := request X
      wallValue ((presentation X).weights d t) (tangent X t)
        (r.euler p.left) (r.tangentSum p.left) (r.euler p.right) (r.tangentSum p.right)
        (r.restrictions p.left j) (r.restrictions p.right j)
      else 0 := by
  rw [value_edges, topological_walls, Finset.sum_div]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
    (GenusTwoPrimitiveHigh.endpoint_weights X _).2.1,
    (GenusTwoPrimitiveHigh.endpoint_weights X _).2.2.1,
    (GenusTwoPrimitiveHigh.endpoint_weights X _).2.2.2, localization, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : Active X d t
  · simp only [if_pos h, placements, wallValue, pow_zero, pow_one, zero_pow (by decide : 2 ≠ 0),
      mul_zero, mul_one, sub_zero, Matrix.col_apply]
    ring
  · simp only [if_neg h, weight_inactive X d t h, topWall, zero_mul, zero_div, add_zero]

end AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
