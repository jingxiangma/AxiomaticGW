/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalAncestors
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWall
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticCalibration
public import AxiomaticGW.GKM.Fixtures.PrimitiveTaylorTranslation

/-! # Cancellation of the primitive background in the marked genus-two test

We evaluate an explicit scalar expression for the moving frame and the
off-diagonal infinitesimal loop. Its inputs are the native toric transition,
the classical cotangent weights and the two elliptic factors at a node.
Opposite orientations of each wall cancel. Identifying this expression
with the corresponding part of a composed graph action requires a
separate comparison.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicBackground

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open BlowupQuantumIdempotents (Index Direction)
open FirstOrderFixedPoints
open PrimitiveCalibrationEdges (Active wall_endpoints weight_inactive)
open PrimitiveElliptic (moving off_diagonal)
open PrimitiveTaylorTranslation (offDiagonal)
open GenusTwoClassicalAncestors (weight)
open EllipticClassicalDiagonal (diagonal tangent_frame tangent_ne_zero)

variable (X : SurfaceTarget) (d : Direction X) (a : Index X → Coefficient)

local notation "R" => request X
local notation "F" => presentation X

/-- The marked elliptic endpoint has one old cotangent factor. Each
endpoint contributes either `12 b` or one flag power in units of 1/24.
The signs are those of the divided difference of the pure loop. -/
def elliptic (i j : Index X) (m : Fin 3) : Coefficient :=
  ![144 * diagonal X i * diagonal X j, 12 * (diagonal X j - diagonal X i), -1] m / 576

/-- At pure loop order `m + 1`, the dilaton factor for the translation
is three and the inverse leg has negative sign. The last term accounts
for a separating edge, marked on the `i` side. -/
def test (i j : Index X) (m : Fin 3) : Coefficient :=
  (3 * a i - a j) * weight X i (m.val + 2) + a i * (R).euler j * elliptic X i j m

/-- The insertion moves by the infinitesimal change of basis. The
relative variation of the inverse metric is twice its diagonal entry
by `FirstOrderFixedPoints.inverseNorm`. The remaining sum uses all three
off-diagonal Taylor coefficients in the primitive curve direction. -/
def value : Coefficient :=
  ∑ i, ((moving X d a i + 2 * moving X d (Pi.single i 1) i * a i) * weight X i 1 +
    ∑ j, ∑ m : Fin 3, offDiagonal X d (m.val + 1) i j * test X a i j m)

private theorem euler_ne (i : Index X) : (R).euler i ≠ 0 := by
  simpa only [request_eq] using (F).euler_ne i

/-- Sum the changes of the individual projectors, including the variation of the handle. -/
theorem motion (i : Index X) :
    ∑ j, moving X d (Pi.single j 1) i * (a j + if i = j then 2 * a i else 0) =
      moving X d a i + 2 * moving X d (Pi.single i 1) i * a i := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  · simp only [moving, changeOfBasis, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Pair.diff, Pi.single_apply, mul_sub, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  · ring

/-- The oriented spectral gap turns the variation of a projector into each positive Taylor entry. -/
theorem taylor (i j : Index X) (m : ℕ) :
    offDiagonal X d (m + 1) i j =
      -moving X d (Pi.single j 1) i / gap X d i j ^ (m + 1) := by
  by_cases h : i = j
  · subst j
    simp only [offDiagonal, if_true, gap, sub_self, zero_div, zero_pow (Nat.succ_ne_zero _),
      div_zero]
  have h1 := off_diagonal X d i j h
  rw [PrimitiveLoopTranslation.offDiagonal, if_neg h] at h1
  rw [offDiagonal, if_neg h, CalibrationSpectrum.taylorCoefficient,
    show m + 1 + 1 = 2 + m by omega, pow_add, ← div_div, h1]
  rw [div_div, pow_succ, mul_comm (gap X d i j) (gap X d i j ^ m)]

/-- The diagonal of this kernel carries the inverse metric correction.
Taking its difference along the wall includes the two endpoint motions. -/
private def kernel (i j : Index X) : Coefficient :=
  (R).euler i * ((a j + if i = j then 2 * a i else 0) * weight X i 1 -
    ∑ m : Fin 3, test X a i j m / gap X d i j ^ (m.val + 1))

private theorem row (i : Index X) :
    (moving X d a i + 2 * moving X d (Pi.single i 1) i * a i) * weight X i 1 +
      (∑ j, ∑ m : Fin 3, offDiagonal X d (m.val + 1) i j * test X a i j m) =
    ∑ j, ((R).euler i)⁻¹ * moving X d (Pi.single j 1) i * kernel X d a i j := by
  rw [← motion, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernel, ← mul_assoc, mul_right_comm _ _ ((R).euler i), inv_mul_cancel₀ (euler_ne X i),
    one_mul, mul_sub, ← mul_assoc, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [taylor]
  ring

/-- For each active primitive wall the two signed gaps are genuine
tangent characters at the respective endpoints. -/
theorem wall_characters (t : Fin 3) (ht : Active X d t) :
    let q := (F).pairs t
    let g := gap X d q.left q.right
    (R).euler q.left = g * ((R).tangentSum q.left - g) ∧
    (R).euler q.right = (-g) * ((R).tangentSum q.right - (-g)) := by
  dsimp only
  rw [← PrimitiveCalibrationEdges.tangent_gap X d t ht]
  have euler_of_flag (i : Index X) (w : Coefficient)
      (h : w = PrimitiveCubicWall.weight X i 0 ∨ w = PrimitiveCubicWall.weight X i 1) :
      (R).euler i = w * ((R).tangentSum i - w) := by
    rw [(PrimitiveCubicWall.frame X i).1, (PrimitiveCubicWall.frame X i).2]
    rcases h with rfl | rfl <;> ring
  exact ⟨euler_of_flag _ _ (PrimitiveCubicWall.flags X t).1,
    euler_of_flag _ _ (PrimitiveCubicWall.flags X t).2⟩

private theorem classical (i : Index X) :
    weight X i 1 = -((R).tangentSum i / (R).euler i) / 2880 ∧
    weight X i 2 = 7 * (R).tangentSum i ^ 2 / (R).euler i / 5760 ∧
    weight X i 3 = -(R).tangentSum i / 480 ∧
    weight X i 4 = (R).euler i / 1152 := by
  rw [(tangent_frame X i).1, (tangent_frame X i).2]
  refine ⟨?_, ?_, rfl, rfl⟩ <;> rw [weight] <;>
    field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1] <;> ring

/-- The cotangent moments of the genus-two component, with the insertion
motion and relative variation of the inverse metric included. -/
theorem smooth (i : Index X) (g : Coefficient) (hg : g ≠ 0)
    (hi : (R).euler i = g * ((R).tangentSum i - g)) :
    (R).euler i * (weight X i 1 + weight X i 2 / g + weight X i 3 / g ^ 2 +
      weight X i 4 / g ^ 3) = 5 * g / 5760 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := classical X i
  rw [h₁, h₂, h₃, h₄]
  field_simp [euler_ne X i, hg]
  rw [hi]
  ring

/-- The two elliptic components contribute the product of the two linear
Hodge factors with opposite signs for the node cotangent powers. -/
theorem bridge (i j : Index X) (g : Coefficient) (hg : g ≠ 0)
    (hi : (R).euler i = g * ((R).tangentSum i - g))
    (hj : (R).euler j = (-g) * ((R).tangentSum j - (-g))) :
    (R).euler i * (R).euler j * (elliptic X i j 0 / g + elliptic X i j 1 / g ^ 2 +
      elliptic X i j 2 / g ^ 3) = -10 * g / 5760 := by
  norm_num [elliptic, diagonal, Matrix.cons_val_two]
  field_simp [euler_ne X i, euler_ne X j, hg]
  rw [hi, hj]
  ring

private theorem self (i : Index X) :
    kernel X d a i i = (R).euler i * (3 * a i * weight X i 1) := by
  have hz : gap X d i i = 0 := by rw [gap, sub_self, zero_div]
  simp only [kernel, if_true, hz, zero_pow (Nat.succ_ne_zero _), div_zero,
    Finset.sum_const_zero, sub_zero]
  ring

private theorem difference (i j : Index X) (hij : i ≠ j)
    (hi : (R).euler i = gap X d i j * ((R).tangentSum i - gap X d i j))
    (hj : (R).euler j = (-gap X d i j) * ((R).tangentSum j - (-gap X d i j))) :
    kernel X d a i j - kernel X d a i i = 5 * gap X d i j * (a j - a i) / 5760 := by
  have hg := gap_ne_zero X d i j hij
  rw [self, kernel, if_neg hij, add_zero, Fin.sum_univ_three]
  simp only [test, Fin.val_zero, Fin.val_one, Fin.val_two]
  linear_combination
    (a j - 3 * a i) * smooth X i _ hg hi - a i * bridge X i j _ hg hi hj

/-- The residual of each oriented endpoint is proportional to the
product of the signed tangent and the signed insertion difference.
The reverse orientation gives the same product with opposite multiplicity. -/
theorem vanishes : value X d a = 0 := by
  unfold value
  simp_rw [row X d a]
  unfold moving
  rw [PrimitiveFourPoint.endpoint_contraction _ (euler_ne X) _ _ d (kernel X d a)]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : Active X d t
  · obtain ⟨hi, hj⟩ := wall_characters X d t ht
    have hij := (wall_endpoints X t).2.2
    have hr (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
    rw [difference X d a _ _ hij hi hj, ← neg_sub (kernel X d a _ _),
      difference X d a _ _ hij.symm (by rw [hr]; exact hj) (by rw [hr, neg_neg]; exact hi),
      hr ((F).pairs t).left]
    ring
  rw [weight_inactive X d t ht, zero_mul]

end AxiomaticGW.GKM.PrimitiveCubicBackground
