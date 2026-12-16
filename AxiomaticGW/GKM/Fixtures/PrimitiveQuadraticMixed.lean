/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairEvaluation
public import AxiomaticGW.GKM.Fixtures.EllipticPairFan
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticLoop

/-! # Mixed primary rows distinguish the order of the Bernoulli factor

For distinct endpoints the elliptic output is the row and the opposite
input is the column. Removing the classical series on the right leaves
the primitive quadratic entry `R₂ - LD`. We compare its scalar cotangent
test with the integrated split rows of the Hodge fan. This calculation
does not enumerate the full Givental graph action.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveQuadraticMixed

open EquivariantCoefficients SemisimpleCalibration PrimitiveCalibrationEdges
open PrimitiveCalibrationPowers (localization placements)
open EllipticPairCover EllipticPairFan
open BlowupQuantumIdempotents (Index Direction)
open EllipticClassicalDiagonal (diagonal)
open PrimitiveQuadraticLoop (quadratic)
open PrimitiveElliptic (linear)

section
variable {K : Type*} [Field K]

/-- The mixed scalar from the inverse primitive leg and the linear Hodge
factor. The output and input Bernoulli coefficients are `b` and `c`. -/
def mixed (a b c L R₂ : K) : K := -a * (12 * b * L + (R₂ - L * c)) / 24

/-- Placing the classical series on the left changes the scalar by the
corresponding entry of the commutator times the signed insertion factor. -/
theorem reversed (a b c L Q : K) :
    mixed a b c L (b * L + Q) =
      mixed a b c L (L * c + Q) - a * (b - c) * L / 24 := by
  unfold mixed
  ring

/-- The two top-degree factors are the square of the flag and its product
with the Hodge line. Here `E` is the moving edge and `w` the outgoing flag. -/
theorem fan_scalar [CharZero K] (E a e χ w c : K) (he : e ≠ 0) (hw : w ≠ 0) :
    E * a * (e / w ^ 3 - χ / w ^ 2) / 24 =
      mixed a (-(χ / e) / 12) c (-(e * E) / w ^ 2)
        (-(e * E) / w ^ 2 * c + -(e * E) / w ^ 3) := by
  unfold mixed
  field_simp
  ring

end

private theorem split_integral (r : Bool × Bool) (hs : r.1 ≠ r.2)
    (w e χ E a : Coefficient) :
    let f : Factors := ⟨r, 0, 0, w, e, χ, E, a⟩
    rowIntegral (f, expansion f) = E * a * (e / w ^ 3 - χ / w ^ 2) / 24 := by
  let f : Factors := ⟨r, 0, 0, w, e, χ, E, a⟩
  have hp : profiles f = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)] := by
    rcases r with ⟨_ | _, _ | _⟩ <;> first | rfl | exact (hs rfl).elim
  have hv : scale f = E * a := by
    rcases r with ⟨_ | _, _ | _⟩ <;> first | exact (hs rfl).elim | exact mul_one _
  have hm (h k : ℕ) : EllipticPairStabilization.multiplicity r 0 0 h k =
      if h ≤ 1 ∧ k + h = 2 then 1 else 0 := by
    rcases r with ⟨_ | _, _ | _⟩ <;> try exact (hs rfl).elim
    all_goals
      simp only [EllipticPairStabilization.multiplicity, EllipticPairVolumes.moment,
        Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_add, add_zero, Nat.reduceEqDiff, false_and, ↓reduceIte]
  change rowIntegral (f, expansion f) = _
  simp +decide only [rowIntegral, expansion, hp, evaluate, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hv, hodge, show f.retained = r by rfl,
    show f.first = 0 by rfl, show f.second = 0 by rfl, show f.euler = e by rfl,
    show f.tangentSum = χ by rfl, show f.weight = w by rfl, hm, Nat.cast_zero, Nat.cast_one,
    ↓reduceIte, smul_eq_mul]
  ring

variable (X : SurfaceTarget) (d : Direction X)

/-- Every other wall misses at least one of the two chosen projectors. -/
private theorem misses : ∀ (z : Address) (t : Fin 3), t ≠ z.1 →
    let v := (presentation X).pairs t
    (v.left ≠ elliptic X z ∧ v.right ≠ elliptic X z) ∨
      (v.left ≠ opposite X z ∧ v.right ≠ opposite X z) := by
  cases X <;> decide +kernel

/-- The two distinct projectors isolate the moving edge in the independent
genus-zero calibration, with the same edge factor for either orientation. -/
theorem paired (z : Address) (ha : Active X d z.1) :
    fixedPaired X 0 d (elliptic X z) (opposite X z) =
      (presentation X).weights d z.1 * tangent X z.1 := by
  rw [← PrimitiveCalibrationPowers.primary, localization,
    Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _)]
  · obtain ⟨hl, hr, hn⟩ := wall_endpoints X z.1
    rw [if_pos ha]
    cases h : z.2.1 <;>
      simp only [elliptic, opposite, h, hl, hr, Bool.false_eq_true, ↓reduceIte, placements,
        Pi.single_eq_same, Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hn.symm,
        pow_zero, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  · intro t _ ht
    rcases misses X z t ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      simp only [placements, Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hr, mul_zero, zero_mul,
        zero_add, sub_zero, ite_self]

private theorem oriented (z : Address) (ha : Active X d z.1) :
    elliptic X z ≠ opposite X z ∧ gap X d (elliptic X z) (opposite X z) =
      (if z.2.1 then -tangent X z.1 else tangent X z.1) := by
  obtain ⟨hl, hr, hn⟩ := wall_endpoints X z.1
  cases h : z.2.1 <;>
    simp only [elliptic, opposite, h, hl, hr, Bool.false_eq_true, ↓reduceIte, ne_eq, hn, hn.symm,
      not_false_eq_true, true_and, tangent_gap X d z.1 ha]
  unfold gap
  ring

/-- Every primary split row on an active wall agrees with the mixed scalar
using the actual quadratic coefficient of the moving projector loop.
The restriction product keeps both original labels in their submitted order. -/
theorem split_row (j l : Index X) (z : Address) (ha : Active X d z.1)
    (hs : z.2.2.1 ≠ z.2.2.2) :
    let p := elliptic X z
    let q := opposite X z
    rowIntegral (row X d j l 0 0 z) = mixed (factors X d j l 0 0 z).insertion
      (diagonal X p) (diagonal X q) (linear X d 0 p q) ((quadratic X p q).snd d) := by
  let f := factors X d j l 0 0 z
  have hv := split_integral z.2.2 hs f.weight f.euler f.tangentSum f.edge f.insertion
  obtain ⟨hn, hw⟩ := oriented X d z ha
  have he := (EquivariantCalibrationReplay.accepted X).euler_ne_zero (elliptic X z)
  rw [(EquivariantCalibrationReplay.accepted X).euler_eq] at he
  dsimp only
  rw [show rowIntegral (row X d j l 0 0 z) = _ from hv,
    PrimitiveQuadraticLoop.quadratic_coefficient]
  simp only [linear, Matrix.add_apply, Matrix.diagonal_apply_ne _ hn, add_zero,
    PrimitiveLoopTranslation.offDiagonal, PrimitiveTaylorTranslation.offDiagonal, if_neg hn,
    CalibrationSpectrum.taylorCoefficient, fixedOperator, paired X d z ha, hw]
  exact fan_scalar f.edge f.insertion f.euler f.tangentSum f.weight _ he
    (weight_ne X d j l 0 0 z)

/-- At the regular substitution `(x,y) = (11,3)`, the plane wall from 1 to 2
has two nonzero mixed rows with H at 2 and pt at 1. Reversing the order
of multiplication spoils their cancellation. This tests rational formulas
and does not specialize the entire fraction field. -/
theorem plane_witness :
    let x : ℚ := 11
    let y : ℚ := 3
    let w := x - y
    let a := (-x) * (y ^ 2 - x * y)
    let E := -1 / (x * y * w ^ 3) * w
    let test := fun (e χ t e' χ' : ℚ) (left : Bool) ↦
      let L := -(e * E) / t ^ 2
      let b := -(χ / e) / 12
      let c := -(χ' / e') / 12
      mixed a b c L ((if left then b * L else L * c) + -(e * E) / t ^ 3)
    let f := test (-y * w) (x - 2 * y) w (x * w) (y - 2 * x)
    let g := test (x * w) (y - 2 * x) (-w) (-y * w) (x - 2 * y)
    f false = 1 / 1536 ∧ g false = -1 / 1536 ∧
      f true + g true = -7 / 1216512 ∧ f true + g true ≠ 0 := by
  decide +kernel

end AxiomaticGW.GKM.PrimitiveQuadraticMixed
