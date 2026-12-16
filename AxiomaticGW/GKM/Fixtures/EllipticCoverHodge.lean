/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverContribution
public import AxiomaticGW.GKM.Fixtures.SurfaceHodgeCohFT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Elliptic cover vertices in the surface Hodge CohFT

Evaluate the actual degree-zero CohFT at the fixed-point projector, attach
the smoothing factor, then stabilize. The comparison uses a Hodge line
identification at a single marking, independently of the packet realization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverHodge

open EquivariantCoefficients EquivariantCalibrationReplay
open EllipticCoverContribution EllipticCoverStabilization
open HodgeCohFT SurfaceHodgeCohFT EllipticClassicalDiagonal
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)
open StableBridgeLocalization (flag)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (p : Index X)

/-- On an elliptic vertex the trace and handle Euler factors cancel. -/
theorem projector {S : Type} [Fintype S] [Nonempty S] (hs : StableArity 1 S) :
    (SurfaceHodgeCohFT.theory X H).omega 1 S hs (fun _ ↦ Pi.single p 1) =
      (tangentTwist H (tangentUnit X p)).value 1 S hs := by
  rw [SurfaceHodgeCohFT.theory, HodgeCohFT.theory, DiagonalCohFT.theory_omega,
    Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
  · simp only [Pi.single_eq_same, Finset.prod_const_one, pow_one, one_mul, Units.inv_mul,
      one_smul]
  · intro q _ hq
    obtain ⟨s⟩ := ‹Nonempty S›
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (Pi.single_eq_of_ne hq _),
      zero_mul, zero_mul, zero_smul]

/-- Stable-curve evaluation with the original moving edge and state restriction.
A flag at a marked tip becomes the new name for the retained marking. -/
def vertex (f : Factors) (hw : f.weight ≠ 0) : C.H 1 (Fin 1) :=
  let w := Units.mk0 f.weight hw
  (scale f * f.euler) •
    (if f.retained then
      U.push 1 (Fin 1) stableArity
        ((SurfaceHodgeCohFT.theory X H).omega 1 _ stableArity.option (fun _ ↦ Pi.single p 1) *
          (P.psi 1 _ stableArity.option (some 0) ^ f.power * flag P stableArity.option none w))
    else
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stableArity (fun _ ↦ Pi.single p 1) *
        flag P stableArity 0 w)

/-- Relate the surface Hodge evaluation to the same entry whose full expansion
is checked in the native packet. No virtual localization equality is assumed. -/
theorem vertex_eq (f : Factors) (hw : f.weight ≠ 0)
    (he : (request X).euler p = f.euler) (ht : (request X).tangentSum p = f.tangentSum)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0) :
    vertex X U P H p f hw = contribution U P f := by
  have htang : f.tangentSum / f.euler =
      (tangentUnit X p 0 : Coefficient)⁻¹ + (tangentUnit X p 1 : Coefficient)⁻¹ := by
    rw [← he, ← ht, (tangent_frame X p).1, (tangent_frame X p).2]
    simp only [tangentUnit, Units.val_mk0]
    field_simp [tangent_ne_zero]
    ring
  simp only [vertex, contribution, htang, projector, ← marked_twist P H hL,
    ← unmarked_twist U P H hL, Units.val_mk0]

end AxiomaticGW.GKM.EllipticCoverHodge
