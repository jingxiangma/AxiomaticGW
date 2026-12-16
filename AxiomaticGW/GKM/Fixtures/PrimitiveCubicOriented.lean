/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicExpansion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Oriented walls in the primitive cubic action

The moving insertion, inverse metric and three off-diagonal loop terms combine
at each end of a native wall. The contraction holds for class-valued inputs
before choosing an integration functional.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicOriented

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCalibrationEdges (Active tangent tangent_gap wall_endpoints weight_inactive)
open PrimitiveCubicExpansion (motion motion_eq pureEntry pure_off)
open PrimitiveCubicConnection (cubic_classical cubic_equation)
open PrimitiveCubicLoop (cubic)
open PrimitiveElliptic (moving)

variable {M : Type*} [AddCommGroup M] [Module Coefficient M]
    (X : SurfaceTarget) (d : Direction X) (a : Index X → Coefficient)
    (v : Index X → M) (ins : Index X → Index X → Fin 3 → M)

local notation "R" => request X
local notation "F" => presentation X

/-- Contribution at the first endpoint, with outgoing character `w`. -/
def side (i j : Index X) (w : Coefficient) : M :=
  (R).euler i • ((a j - 3 * a i) • v i -
    ∑ m : Fin 3, ((w ^ (m.val + 1))⁻¹) • ins i j m)

private theorem euler_ne (i : Index X) : (R).euler i ≠ 0 := by
  simpa only [request_eq] using (F).euler_ne i

private theorem endpoints (f : Index X → Index X → M) :
    ∑ i, ∑ j, (((R).euler i)⁻¹ * moving X d (Pi.single j 1) i) • f i j =
      ∑ t, let q := (F).pairs t
        (F).weights d t •
          ((f q.left q.right - f q.left q.left) + (f q.right q.right - f q.right q.left)) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff Coefficient _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  simp only [map_sum, map_add, map_sub, map_smul, smul_eq_mul]
  exact PrimitiveFourPoint.endpoint_contraction _ (euler_ne X) _ _ d (fun i j ↦ ℓ (f i j))

private def kernel (i j : Index X) : M :=
  (R).euler i • ((a j + if i = j then 2 * a i else 0) • v i -
    ∑ m : Fin 3, ((gap X d i j ^ (m.val + 1))⁻¹) • ins i j m)

private theorem row (i : Index X) :
    motion X d a i • v i +
      (∑ j, if i = j then 0 else ∑ m : Fin 3, pureEntry X d (cubic X) m i j • ins i j m) =
    ∑ j, (((R).euler i)⁻¹ * moving X d (Pi.single j 1) i) • kernel X d a v ins i j := by
  rw [motion_eq, ← PrimitiveCubicBackground.motion, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernel, ← mul_smul, mul_right_comm _ _ ((R).euler i), inv_mul_cancel₀ (euler_ne X i),
    one_mul, smul_sub, ← mul_smul]
  by_cases hij : i = j
  · subst j
    simp only [if_true, gap, sub_self, zero_div, zero_pow (Nat.succ_ne_zero _), inv_zero,
      zero_smul, Finset.sum_const_zero, smul_zero, sub_zero, add_zero]
  rw [sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib, add_right_inj, if_neg hij]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pure_off X d _ (cubic_classical X) (cubic_equation X) _ i j hij,
    PrimitiveCubicBackground.taylor, div_eq_mul_inv, neg_mul, neg_smul, mul_smul]

private theorem difference (i j : Index X) (hij : i ≠ j) :
    kernel X d a v ins i j - kernel X d a v ins i i =
      side X a v ins i j (gap X d i j) := by
  have hg : gap X d i i = 0 := by rw [gap, sub_self, zero_div]
  simp only [kernel, side, if_neg hij, if_true, add_zero, hg, zero_pow (Nat.succ_ne_zero _),
    inv_zero, zero_smul, Finset.sum_const_zero, sub_zero]
  rw [← smul_sub, sub_right_comm, ← sub_smul, show a i + 2 * a i = 3 * a i by ring]

/-- Contract all ordered projector pairs to the two ends of each native wall.
The reverse direction has opposite character and opposite incidence sign. -/
theorem contraction :
    (∑ i, (motion X d a i • v i +
      ∑ j, if i = j then 0 else ∑ m : Fin 3, pureEntry X d (cubic X) m i j • ins i j m)) =
      ∑ t, (F).weights d t •
        (side X a v ins ((F).pairs t).left ((F).pairs t).right (tangent X t) -
          side X a v ins ((F).pairs t).right ((F).pairs t).left (-tangent X t)) := by
  simp_rw [row X d a v ins]
  rw [endpoints X d (kernel X d a v ins)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : Active X d t
  · have hij := (wall_endpoints X t).2.2
    have hr (i j : Index X) : gap X d j i = -gap X d i j := by unfold gap; ring
    rw [tangent_gap X d t ht, ← hr ((F).pairs t).left, sub_eq_add_neg (side ..),
      ← difference X d a v ins _ _ hij, ← difference X d a v ins _ _ hij.symm, neg_sub]
  rw [weight_inactive X d t ht, zero_smul, zero_smul]

end AxiomaticGW.GKM.PrimitiveCubicOriented
