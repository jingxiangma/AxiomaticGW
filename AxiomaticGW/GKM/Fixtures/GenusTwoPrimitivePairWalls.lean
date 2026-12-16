/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticAllPowers
public import AxiomaticGW.GKM.Fixtures.GenusTwoPairHodgeMoments

/-! # Primitive genus-two descendants with two markings of total cotangent power five

The scalar of the topological theory differentiates both flat insertions and the inverse
projector norm. Each rational-tail term contracts one calibrated insertion with the other
marking on the constant map. Both contractions can be evaluated on the primitive toric walls.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitivePair
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration Matrix
open PrimitiveCalibrationEdges PrimitiveCalibrationPowers
open PrimitiveEllipticAllPowers (column contraction)
open BlowupQuantumIdempotents (Index Direction)
open FirstOrderFixedPoints

variable (X : SurfaceTarget) (d : Direction X)

/-- Primitive variation of the genus-two two-point topological correlator. -/
def topological (A B : Index X → Coefficient) : Coefficient :=
  let e := (request X).euler
  ∑ i, (e i * (PrimitiveElliptic.moving X d A i * B i + A i * PrimitiveElliptic.moving X d B i) +
    2 * e i * PrimitiveElliptic.moving X d (Pi.single i 1) i * A i * B i)

/-- Contribution of one fixed component of the constant maps. Both marking evaluations
land on that component and both tangent directions enter the Hodge integral. -/
def weight (p q : ℕ) (i : Index X) : Coefficient :=
  GenusTwoPairHodgeMoments.weight p q
    (EllipticClassicalDiagonal.tangent X i 0) (EllipticClassicalDiagonal.tangent X i 1)

/-- Raising the node against the inverse metric cancels both tangent denominators. -/
def eulerWeight (p q : ℕ) (e s : Coefficient) : Coefficient :=
  (GenusTwoPairHodgeMoments.coefficient p q : Coefficient) * match p + q with
    | 2 => -s | 3 => s^2 | 4 => -(e*s) | 5 => e^2 | _ => 0

/-- Multiplication by the Euler class removes the tangent denominators in each Hodge sector. -/
theorem euler_times_weight (p q : ℕ) (i : Index X) :
    (request X).euler i * weight X p q i =
      eulerWeight p q ((request X).euler i) ((request X).tangentSum i) := by
  rw [(EllipticClassicalDiagonal.tangent_frame X i).1,
    (EllipticClassicalDiagonal.tangent_frame X i).2]
  have hu := EllipticClassicalDiagonal.tangent_ne_zero X i 0
  have hv := EllipticClassicalDiagonal.tangent_ne_zero X i 1
  unfold weight GenusTwoPairHodgeMoments.weight GenusTwoPairHodgeMoments.tangentFactor eulerWeight
  generalize EllipticClassicalDiagonal.tangent X i 0 = u at hu ⊢
  generalize EllipticClassicalDiagonal.tangent X i 1 = v at hv ⊢
  generalize p + q = n
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 =>
    simp only
    field_simp [hu, hv] <;> ring

/-- Sum of the degree-zero two-marked Hodge contributions over the actual fixed points. -/
def classicalValue (p q : ℕ) (A B : Index X → Coefficient) : Coefficient :=
  ∑ i, A i * B i * weight X p q i

/-- The main topological coefficient and the five single-tail corrections, with the
marking order applied to both the calibrated states and the Hodge moments. -/
def value (a b : Index X) (r : Fin 6) : Coefficient :=
  let R := (request X).restrictions
  let p := r.val
  let q := 5 - r.val
  topological X d (R.col a) (R.col b) *
    (GenusTwoPairHodgeMoments.coefficient r.val (5 - r.val) : Coefficient) +
    ((∑ k ∈ Finset.range p, classicalValue X (p - (k + 1)) q (R *ᵥ column X d k a) (R.col b)) +
      ∑ k ∈ Finset.range q, classicalValue X p (q - (k + 1)) (R.col a) (R *ᵥ column X d k b))

private theorem topological_swap (A B : Index X → Coefficient) :
    topological X d A B = topological X d B A := by
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exchanging both insertions and both powers preserves the constant-map contribution. -/
theorem classicalValue_swap (p q : ℕ) (A B : Index X → Coefficient) :
    classicalValue X p q A B = classicalValue X q p B A := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight, GenusTwoPairHodgeMoments.weight_swap_marks p q, mul_comm (A i) (B i)]

/-- Exchanging both labelled insertions and their powers leaves all five corrections invariant. -/
theorem value_swap (a b : Index X) (r : Fin 6) :
    value X d b a ⟨5 - r.val, by omega⟩ = value X d a b r := by
  have h : 5 - (5 - r.val) = r.val := by omega
  let R := (request X).restrictions
  simp only [value, h]
  rw [topological_swap X d (R.col b) (R.col a),
    GenusTwoPairHodgeMoments.coefficient_swap (5 - r.val) r.val]
  congr 1
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _
  · apply classicalValue_swap
  · apply classicalValue_swap

/-- Variations of the two marked restrictions and of the two inverse projector norms
on a single oriented wall. -/
def topWall (α el er al ar bl br : Coefficient) : Coefficient :=
  α * ((ar-al) * (bl*el^2 + br*er^2) + (br-bl) * (al*el^2 + ar*er^2) +
    2 * (ar*br*er^2 - al*bl*el^2))

theorem topological_walls (A B : Index X → Coefficient) :
    topological X d A B = ∑ t,
      let edge := (presentation X).pairs t
      let e := (request X).euler
      topWall ((presentation X).weights d t) (e edge.left) (e edge.right)
        (A edge.left) (A edge.right) (B edge.left) (B edge.right) := by
  let e := (request X).euler
  let edge := (presentation X).pairs
  let α := (presentation X).weights d
  let inc (t : Fin 3) (i : Index X) : Coefficient :=
    (if i = (edge t).left then e i else 0) + (if i = (edge t).right then e i else 0)
  change (∑ i, (e i * ((∑ t, α t * (edge t).diff A * inc t i) * B i +
    A i * (∑ t, α t * (edge t).diff B * inc t i)) +
    2 * e i * (∑ t, α t * (edge t).diff (Pi.single i 1) * inc t i) * A i * B i)) = _
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  have hn : (edge t).left ≠ (edge t).right := (wall_endpoints X t).2.2
  let f (i : Index X) := e i * (α t * (edge t).diff A * inc t i * B i +
    A i * (α t * (edge t).diff B * inc t i)) +
    2 * e i * (α t * (edge t).diff (Pi.single i 1) * inc t i) * A i * B i
  change (∑ i, f i) = _
  have hf (i : Index X) : f i =
      (if i = (edge t).left then f (edge t).left else 0) +
      (if i = (edge t).right then f (edge t).right else 0) := by
    by_cases hl : i = (edge t).left
    · subst i; rw [if_pos rfl, if_neg hn, add_zero]
    by_cases hr : i = (edge t).right
    · subst i; rw [if_neg hn.symm, if_pos rfl, zero_add]
    simp only [f, inc, if_neg hl, if_neg hr, add_zero, mul_zero, zero_mul]
  calc
    ∑ i, f i = f (edge t).left + f (edge t).right := by
      calc
        _ = ∑ i, ((if i = (edge t).left then f (edge t).left else 0) +
            (if i = (edge t).right then f (edge t).right else 0)) :=
          Finset.sum_congr rfl (fun i _ ↦ hf i)
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
    _ = _ := by
      simp only [f, inc, hn, hn.symm, if_false, if_true, zero_add, add_zero, topWall, Pair.diff,
        Pi.single_apply]
      change _ = α t * _
      ring

/-- A calibrated column at the first marking contracts to the primitive two-point wall sum. -/
theorem left_contraction (p q k : ℕ) (a b : Index X) :
    classicalValue X p q ((request X).restrictions *ᵥ column X d k a)
      ((request X).restrictions.col b) =
      localization X d 0 k (fun i ↦ (request X).euler i *
        ((request X).restrictions i b * weight X p q i)) ((request X).restrictions.col a) := by
  simpa only [classicalValue, mul_assoc, Matrix.col_apply] using
    contraction X d k a (fun i ↦ (request X).restrictions i b * weight X p q i)

private theorem right_contraction (p q k : ℕ) (a b : Index X) :
    classicalValue X p q ((request X).restrictions.col a)
      ((request X).restrictions *ᵥ column X d k b) =
      localization X d 0 k (fun i ↦ (request X).euler i *
        ((request X).restrictions i a * weight X p q i)) ((request X).restrictions.col b) := by
  rw [← left_contraction X d p q k b a]
  unfold classicalValue
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm ((request X).restrictions.col a i)]

/-- The column contractions use the two marked rational localization formula, including
the colliding placements at cotangent power zero. -/
theorem value_edges (a b : Index X) (r : Fin 6) :
    value X d a b r =
      (∑ t, let edge := (presentation X).pairs t
        let e := (request X).euler
        let R := (request X).restrictions
        topWall ((presentation X).weights d t) (e edge.left) (e edge.right)
          (R edge.left a) (R edge.right a) (R edge.left b) (R edge.right b)) *
        (GenusTwoPairHodgeMoments.coefficient r.val (5 - r.val) : Coefficient) +
      ((∑ k ∈ Finset.range r.val, localization X d 0 k
        (fun i ↦ (request X).restrictions i b * eulerWeight (r.val - (k + 1)) (5 - r.val)
          ((request X).euler i) ((request X).tangentSum i)) ((request X).restrictions.col a)) +
        ∑ k ∈ Finset.range (5-r.val), localization X d 0 k
          (fun i ↦ (request X).restrictions i a * eulerWeight r.val (5 - r.val - (k + 1))
            ((request X).euler i) ((request X).tangentSum i))
            ((request X).restrictions.col b)) := by
  have raised (p q : ℕ) (i j : Index X) :
      (request X).euler i * ((request X).restrictions i j * weight X p q i) =
        (request X).restrictions i j *
          eulerWeight p q ((request X).euler i) ((request X).tangentSum i) := by
    rw [mul_left_comm, euler_times_weight]
  simp only [value, topological_walls, left_contraction, right_contraction, raised,
    Matrix.col_apply]

end AxiomaticGW.GKM.GenusTwoPrimitivePair
