/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicFlags
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLoop
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTransport

/-! # Cubic transport from the moving-frame matrix equation

The full basis change, eigenvalues and connection live over the square-zero
ring with one coordinate per curve generator. Extracting each direction of
the normalized anticanonical differential equation recovers the entrywise
resolvent recurrence. This calculation is algebraic. Applying it to a
geometric theory still requires that theory's differential equation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicConnection

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open SemisimpleCalibration (presentation gap)
open PrimitiveQuadraticLoop (Mat quadratic)
open PrimitiveCubicLoop (cubic)
open PrimitiveCubicTransport (commutator connection)
open ClassicalBernoulliLoop (entry)

variable (X : SurfaceTarget)
local notation "S" => Scalars Coefficient (Direction X)
local notation "K" => Matrix (Index X) (Index X) Coefficient
local notation "F" => presentation X
local notation "R" => request X

/-- Columns of the spectral transform on the classical fixed-point basis. -/
def P : Mat X :=
  LinearMap.toMatrix' (spectrumEquiv (R).euler (F).pairs (F).weights).toLinearMap

/-- The reverse transformation has the primitive projectors as columns. -/
def inverseP : Mat X :=
  LinearMap.toMatrix' (spectrumEquiv (R).euler (F).pairs (F).weights).symm.toLinearMap

theorem inverse : P X * inverseP X = 1 ∧ inverseP X * P X = 1 := by
  let L := spectrumEquiv (R).euler (F).pairs (F).weights
  constructor
  · rw [P, inverseP, ← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (show
      L.toLinearMap.comp L.symm.toLinearMap =
        LinearMap.id by
      apply LinearMap.ext
      exact L.apply_symm_apply) |>.trans LinearMap.toMatrix'_id
  · rw [P, inverseP, ← LinearMap.toMatrix'_comp]
    exact congrArg LinearMap.toMatrix' (show
      L.symm.toLinearMap.comp L.toLinearMap =
        LinearMap.id by
      apply LinearMap.ext
      exact L.symm_apply_apply) |>.trans LinearMap.toMatrix'_id

/-- Eigenvalues of the anticanonical class in the moving basis. -/
def U : Mat X := diagonal (spectrum (R).euler (F).pairs (F).weights (flat (request X).tangentSum))

/-- Anticanonical degree operator on every coefficient of the square-zero ring. -/
def delta (A : Mat X) : Mat X :=
  fun i j ↦ TrivSqZeroExt.inr fun d ↦ (energy X d : Coefficient) * (A i j).snd d

/-- Moving-frame connection, before removal of its diagonal. -/
def H : Mat X := delta X (P X) * inverseP X

/-- Normalized differential equation for successive loop coefficients. -/
def Equation (A B : Mat X) : Prop :=
  U X * B - B * U X = delta X A - H X * A + A * diagonal (diag (H X))

/-- Extract a full primitive direction without summing equal-energy curves. -/
def variation (d : Direction X) (A : Mat X) : K := fun i j ↦ (A i j).snd d

/-- The classical coefficient in the moving-frame equation is the diagonal
Taylor coefficient of the tangent Bernoulli loop. -/
def ClassicalPart (m : ℕ) (A : Mat X) : Prop :=
  ∀ i j, (A i j).fst = diagonal (fun t ↦ PowerSeries.coeff m (entry X t)) i j

private theorem P_variation (d : Direction X) (i j : Index X) :
    (P X i j).snd d = connection X d i j := by
  have hv : (Pi.single j 1 : Index X → S) = flat (Pi.single j 1) := by
    funext k
    rw [flat, Pi.single_apply, Pi.single_apply]
    split <;> rfl
  change (spectrum (R).euler (F).pairs (F).weights (Pi.single j 1) i).snd d = _
  rw [hv]
  exact congrFun (PrimitiveElliptic.spectrum_coefficient X d (Pi.single j 1)) i

private theorem inverse_constant (i j : Index X) :
    (inverseP X i j).fst = (1 : K) i j := by
  change (projector (R).euler (F).pairs (F).weights j i).fst = _
  rw [show (projector (R).euler (F).pairs (F).weights j i).fst = _ from
      congrFun (projector_constant (R).euler (F).pairs (F).weights j) i,
    Pi.single_apply, Matrix.one_apply]

private theorem H_constant (i j : Index X) : (H X i j).fst = 0 := by
  simp only [H, delta, Matrix.mul_apply, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_inr, zero_mul, Finset.sum_const_zero]

/-- The derivative of the primitive projector frame with its actual energy. -/
theorem H_variation (d : Direction X) (i j : Index X) :
    (H X i j).snd d = (energy X d : Coefficient) * connection X d i j := by
  simp only [H, delta, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_apply,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, zero_smul, zero_add, op_smul_eq_smul,
    Pi.smul_apply, smul_eq_mul, TrivSqZeroExt.snd_inr, P_variation, inverse_constant,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem HA (m : ℕ) (A : Mat X) (hA : ClassicalPart X m A)
    (d : Direction X) (i j : Index X) :
    ((H X * A) i j).snd d = (energy X d : Coefficient) *
      (connection X d i j * PowerSeries.coeff m (entry X j)) := by
  unfold ClassicalPart at hA
  simp only [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_apply, TrivSqZeroExt.snd_mul,
    H_constant, zero_smul, zero_add, op_smul_eq_smul, Pi.smul_apply, smul_eq_mul,
    H_variation, hA, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

private theorem rhs (m : ℕ) (A : Mat X) (hA : ClassicalPart X m A)
    (d : Direction X) (i j : Index X) :
    ((delta X A - H X * A + A * diagonal (diag (H X))) i j).snd d =
      (energy X d : Coefficient) *
        PrimitiveCubicTransport.derivative X d m (variation X d A) i j := by
  unfold ClassicalPart at hA
  simp only [Matrix.add_apply, Matrix.sub_apply, mul_diagonal, diag_apply, delta,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inr, Pi.add_apply,
    Pi.sub_apply, HA X m A hA, TrivSqZeroExt.snd_mul, hA, H_constant, op_smul_eq_smul,
    zero_smul, add_zero, Pi.smul_apply, H_variation, smul_eq_mul,
    PrimitiveCubicTransport.derivative, variation]
  ring

private theorem lhs (m : ℕ) (B : Mat X) (hB : ClassicalPart X m B)
    (d : Direction X) (i j : Index X) :
    ((U X * B - B * U X) i j).snd d =
      (energy X d : Coefficient) * (gap X d i j * variation X d B i j) := by
  unfold ClassicalPart at hB
  have hn : (energy X d : Coefficient) ≠ 0 := by exact_mod_cast (energy_pos X d).ne'
  rw [← mul_assoc, gap, mul_div_cancel₀ _ hn]
  simp only [U, Matrix.sub_apply, diagonal_mul, mul_diagonal, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.snd_mul, op_smul_eq_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hB, variation, spectrum, TrivSqZeroExt.fst_mk, flat, TrivSqZeroExt.fst_inl]
  by_cases hij : i = j
  · subst j
    ring
  rw [diagonal_apply_ne _ hij]
  ring

private theorem constant_eq (m : ℕ) (A B : Mat X) (hB : ClassicalPart X m B) (i j : Index X) :
    ((U X * B - B * U X) i j).fst =
    ((delta X A - H X * A + A * diagonal (diag (H X))) i j).fst := by
  unfold ClassicalPart at hB
  simp only [U, Matrix.sub_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, diag_apply]
  simp only [delta, Matrix.mul_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub,
    TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, H_constant,
    zero_mul, mul_zero, hB, Finset.sum_const_zero, sub_zero, add_zero]
  by_cases hij : i = j
  · subst j
    exact sub_eq_zero.mpr (mul_comm _ _)
  rw [diagonal_apply_ne _ hij, zero_mul, mul_zero, sub_zero]

/-- Coefficientwise reduction of the full moving-frame equation.
The classical diagonal commutes with both parts of the eigenvalue matrix. -/
theorem equation_iff (m : ℕ) (A B : Mat X) (hA : ClassicalPart X m A)
    (hB : ClassicalPart X (m + 1) B) :
    Equation X A B ↔ ∀ d i j,
      commutator X d m (variation X d A) (variation X d B) i j := by
  constructor
  · intro h d i j
    apply mul_left_cancel₀ (show (energy X d : Coefficient) ≠ 0 by
      exact_mod_cast (energy_pos X d).ne')
    rw [← lhs X _ B hB, ← rhs X _ A hA, h]
  intro h
  funext i j
  apply TrivSqZeroExt.ext (constant_eq X _ A B hB i j)
  funext d
  rw [lhs X _ B hB, rhs X _ A hA, h d i j]

private theorem quadratic_classical : ClassicalPart X 2 (quadratic X) := by
  intro i j
  simp only [PrimitiveQuadraticLoop.quadratic_constant, ClassicalBernoulliLoop.quadratic_entry]

/-- The concrete cubic matrix begins at the classical Bernoulli coefficient. -/
theorem cubic_classical : ClassicalPart X 3 (cubic X) := by
  intro i j
  simp only [PrimitiveCubicLoop.cubic_constant, GenusTwoClassicalCubic.cubic_entry]

/-- Every direction in the square-zero ring has the transported cubic coefficient. -/
theorem cubic_variation (d : Direction X) :
    variation X d (cubic X) = PrimitiveCubicTransport.cubic X d := by
  funext i j
  rw [variation, PrimitiveCubicLoop.cubic_coefficient, PrimitiveCubicTransport.cubic]
  ac_rfl

/-- The concrete cubic matrix solves the equation following the quadratic loop. -/
theorem cubic_equation : Equation X (quadratic X) (cubic X) := by
  rw [equation_iff X 2 _ _ (quadratic_classical X) (cubic_classical X)]
  intro d i j
  rw [cubic_variation]
  exact PrimitiveCubicTransport.cubic_commutator X d i j

/-- The diagonal of any next commutator is zero even if its next
coefficient has no prescribed classical part. -/
private theorem next_diagonal (Y W : Mat X) (hY : ClassicalPart X 3 Y)
    (hW : Equation X Y W) (d : Direction X) (i : Index X) :
    commutator X d 3 (variation X d Y) (variation X d W) i i := by
  have he : (U X * W - W * U X) i i = 0 := by
    rw [U, Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm, sub_self]
  apply mul_left_cancel₀ (show (energy X d : Coefficient) ≠ 0 by
    exact_mod_cast (energy_pos X d).ne')
  rw [← rhs X _ Y hY, ← hW, he, gap, sub_self, zero_div, zero_mul, mul_zero]
  rfl

/-- The prescribed classical part and two successive matrix equations
identify the complete cubic coefficient in every primitive direction. -/
theorem unique (Y : Mat X) (hY : ClassicalPart X 3 Y)
    (hQ : Equation X (quadratic X) Y) (W : Mat X) (hW : Equation X Y W) :
    Y = cubic X := by
  have h := (equation_iff X 2 _ _ (quadratic_classical X) hY).mp hQ
  funext i j
  apply TrivSqZeroExt.ext ((hY i j).trans (cubic_classical X i j).symm)
  funext d
  change variation X d Y i j = variation X d (cubic X) i j
  rw [cubic_variation, PrimitiveCubicTransport.unique X d _ (h d) _
    (next_diagonal X Y W hY hW d)]

/-- The candidate extends one order further with the fourth classical
Bernoulli coefficient, simultaneously in all primitive directions. -/
theorem extendible :
    ∃ W : Mat X, ClassicalPart X 4 W ∧ Equation X (cubic X) W := by
  have h (d : Direction X) := (PrimitiveCubicTransport.extends_iff X d _).mpr
    (PrimitiveCubicTransport.cubic_diagonal X d)
  choose B hB using h
  let W : Mat X := fun i j ↦
    ⟨diagonal (fun t ↦ PowerSeries.coeff 4 (entry X t)) i j, fun d ↦ B d i j⟩
  have hw : ClassicalPart X 4 W := fun _ _ ↦ rfl
  refine ⟨W, hw, (equation_iff X 3 _ _ (cubic_classical X) hw).mpr ?_⟩
  intro d i j
  rw [cubic_variation]
  exact hB d i j

/-- Existence and uniqueness for the algebraic cubic transport problem.
Geometric application requires the moving-frame differential equation. -/
theorem existsUnique :
    ∃! Y : Mat X, ClassicalPart X 3 Y ∧ Equation X (quadratic X) Y ∧
      ∃ W : Mat X, ClassicalPart X 4 W ∧ Equation X Y W := by
  refine ⟨cubic X, ⟨cubic_classical X, cubic_equation X, extendible X⟩, ?_⟩
  rintro Y ⟨hY, hQ, W, _, hW⟩
  exact unique X Y hY hQ W hW

end AxiomaticGW.GKM.PrimitiveCubicConnection
