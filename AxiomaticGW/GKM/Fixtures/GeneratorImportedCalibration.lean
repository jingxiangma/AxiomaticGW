/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails

/-! # Lowered two-point tests for an imported, ungraded class family

The localization producer reports two-point values with two lower
indices. The accepted Euler pairing identifies such a table with a
unique operator in the requested surface basis. This check can discharge
the calibration hypotheses of the generator comparisons independently
of a grading or virtual dimension formula.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open Matrix EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric column)

variable (X : SurfaceTarget) (d : Direction X) {C : StableCurveCohomology Coefficient}
    (F : FixedPointClassInput (accepted X) X.effective C)

/-- Lowering the packet operator at inverse-loop order `k+1` gives the
localization table with powers `(0,k)`, in the original marking order. -/
theorem calibration_lower (k : ℕ) (i j : Index X) :
    F.inBasis.pairing.form (Pi.single i 1)
        (calibration X (k+1) (generator X d) (Pi.single j 1)) =
      toric X d k i j := by
  have row : F.inBasis.pairing.form (Pi.single i 1) =
      (LinearMap.proj i).comp (tables X).metric.mulVecLin := by
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro r
    simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      mulVecLin_apply, mulVec_single_one, col_apply] using F.metric_inBasis i r
  rw [row, calibration_column, column, LinearMap.comp_apply, LinearMap.proj_apply,
    mulVecLin_apply, mulVec_mulVec, (accepted X).metric_mul_inverse, one_mulVec, col_apply]

/-- A finite set of scalar two-point comparisons is equivalent to the
operator comparison through the requested power. The curve remains fixed. -/
theorem calibration_iff_toric (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (m : ℕ) :
    (∀ k, 0 < k → k ≤ m → cal k (generator X d) = calibration X k (generator X d)) ↔
      ∀ k < m, ∀ i j : Index X, F.inBasis.pairing.form (Pi.single i 1)
        (cal (k+1) (generator X d) (Pi.single j 1)) = toric X d k i j := by
  constructor
  · intro h k hk i j
    rw [h _ (Nat.succ_pos _) hk, calibration_lower X d F]
  · intro h k hp hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    apply F.inBasis.pairing.toDual.injective
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro i
    rw [Pi.basisFun_apply, Pi.basisFun_apply, F.inBasis.pairing.toDual_apply,
      F.inBasis.pairing.toDual_apply, F.inBasis.pairing.isSymm.eq _ (Pi.single i 1),
      F.inBasis.pairing.isSymm.eq _ (Pi.single i 1), h k hk, calibration_lower X d F]

/-- Through order three one can use the archived native two-point matrices
directly. Only entries below the requested bound are compared. -/
theorem calibration_of_native (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (m : ℕ) (hm : m ≤ 3)
    (hloc : ∀ k : Fin 3, k.val < m → ∀ i j : Index X, F.inBasis.pairing.form (Pi.single i 1)
      (cal (k.val+1) (generator X d) (Pi.single j 1)) = paired X k d i j) :
    ∀ k, 0 < k → k ≤ m → cal k (generator X d) = calibration X k (generator X d) := by
  apply (calibration_iff_toric X d F cal m).mpr
  intro k hk i j
  let t : Fin 3 := ⟨k, hk.trans_le hm⟩
  change _ = toric X d t.val i j
  rw [PrimitiveEllipticAllPowers.toric_native]
  exact hloc t hk i j

end AxiomaticGW.GKM.GeneratorProjection
