/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleMomentsDivisors
public import AxiomaticGW.GKM.GiventalEllipticTailGeometryData

/-! # The elliptic component shared by the tail and genus-two separating cuts

The genus-one geometry already supplies the three operations needed at the
unique flag. Relabel the elliptic cotangent relation from its numbered form
to recover the normalization of the ordered nonseparating pushforward.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoSeparating

open GiventalEllipticTwoFrame (handleStable)
open GiventalNodeFactorization (loop)
open GenusOnePsi (stableArity)
open TautologicalStratum
open StrataModule (basis)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {X : StrataRealization C 1 (Fin 2)} {Y : StrataRealization C 0 (Fin 4)}
    (A : GiventalEllipticTwoGeometricSewing.Geometry X Y)
    (H : GiventalEllipticTailGeometry.Operations A)
    (L : GiventalGenusTwoHandleMoments.Geometry A.forget A.sep A.irr A.psi)

local notation "t" => handleStable
local notation "ξ" => PsiClasses.psi A.psi 1 (Option (Fin 0)) handleStable none

include H L in
/-- The three divisor evaluations for the elliptic component follow from
the primitive operations used on the twice-marked elliptic curve. -/
theorem elliptic_realization :
    A.ellipticComponent.map (basis (kappaGenerator 1 _ t 1)) = ξ ∧
    A.ellipticComponent.map (basis (oneVertex 1 _ t 0 (Pi.single none 1))) = ξ ∧
    A.ellipticComponent.map (basis (loop (StableArity.double_option_iff.mpr t)).stratum) =
      (24 : ℕ) • ξ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [A.ellipticComponent.map_kappaGenerator H.handleNew A.forget A.psi t 1 H.handle_kappa
      H.handle_new_psi H.handle_new_one, PNat.one_coe, GiventalGenusTwoHandleMoments.one_kappa L]
  · have h := A.ellipticComponent.map_addLegPsi_single A.psi t H.handle_psi
      (fundamental 1 _ t) none 1
    rw [A.elliptic_component_one, one_mul, pow_one] at h
    simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using h
  · change A.ellipticComponent.map (basis
      (fundamental 0 _ (StableArity.double_option_iff.mpr t)).nonseparating) = _
    have h := DFunLike.congr_fun (A.irr.push_rename 0 _ _ stableArity t (finSuccEquiv 0)) 1
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at h
    have e := A.psi.rename_psi 1 _ _ stableArity t (finSuccEquiv 0) 0
    rw [L.psi, map_smul, ← h, finSuccEquiv_zero] at e
    rw [H.handle_irr, H.handle_cut_one, ← e, ← Nat.cast_smul_eq_nsmul K,
      Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ K) 24, smul_smul, ← map_mul,
      show (24 : ℚ) * (1 / 24) = 1 by norm_num, map_one (algebraMap ℚ K), one_smul]

end AxiomaticGW.GKM.GiventalGenusTwoSeparating
