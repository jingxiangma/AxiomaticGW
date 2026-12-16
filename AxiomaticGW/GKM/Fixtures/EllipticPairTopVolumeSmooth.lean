/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairDivisorGeometry
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing
public import AxiomaticGW.Tautological.CorollaForgetfulRealization

/-! # Integrating smooth codimension-two strata of the twice-marked elliptic curve

Two occurrences of κ₁ use the corolla forgetful operation, which includes
the collision term κ₂. The cohomological square is then computed from
the pullback of the one-marked elliptic line and the new cotangent.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopVolumes

open EquivariantCoefficients TautologicalStratum GiventalEllipticTwoFrame
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : Geometry G.forget G.sep G.irr G.psi)

/-- Extra operations beyond the divisor sewing data. The two new auxiliary
realizations supply the source of κ₁ on the three-marked curve and on the
elliptic component of the separating boundary, respectively. -/
structure Operations where
  /-- Realization after adding a second auxiliary marking to the original two. -/
  second : StrataRealization C 1 (Option (Option (Fin 2)))
  /-- Realization after adding a marking to the elliptic component at the node. -/
  handleNew : StrataRealization C 1 (Option (Option (Fin 0)))
  corolla : Z.CorollaForgetfulCompatible G.ellipticNew G.forget stable
  second_kappa : G.ellipticNew.KappaForgetfulCompatible second G.forget stable.option 1
  second_psi : second.LegPsiCompatible G.psi stable.option.option
  second_one : second.map (StrataModule.basis (fundamental 1 _ stable.option.option)) = 1
  handle_kappa : G.ellipticComponent.KappaForgetfulCompatible handleNew G.forget handleStable 1
  handle_psi : G.ellipticComponent.LegPsiCompatible G.psi handleStable
  handle_new_psi : handleNew.LegPsiCompatible G.psi handleStable.option
  handle_new_one : handleNew.map (StrataModule.basis (fundamental 1 _ handleStable.option)) = 1
  normalization : V.RelabelCompatible G.normalization WDVV.stableArity
    (StableArity.double_option_iff.mpr stable) labels

variable (R : Operations G)

include L in
/-- The marked-leg integrals use the existing elliptic cotangent table. -/
theorem smooth_psi (d : Fin 2 → ℕ) (hd : moment d 0 = 1) :
    G.integration.integrate 1 _ stable
      (Z.map (StrataModule.basis (oneVertex 1 _ stable 0 d))) = 1 / 24 := by
  have h := Z.map_addLegPsi G.psi stable G.elliptic_psi (fundamental 1 _ stable) d
  rw [G.elliptic_one, one_mul] at h
  simp only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at h
  have hv := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L stable d 0 (by decide)
  rw [pow_zero, mul_one, hd, Nat.cast_one] at hv
  rw [h, hv]

include L in
/-- Either old label gives the same κ₁ψ integral. -/
theorem smooth_mixed (i : Fin 2) :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (oneVertex 1 _ stable (Finsupp.single 1 1) (Pi.single i 1)))) = 2 / 24 := by
  have h := Z.map_addLegPsi_single G.psi stable G.elliptic_psi (kappaGenerator 1 _ stable 1) i 1
  rw [Z.map_kappaGenerator G.ellipticNew G.forget G.psi stable 1 G.elliptic_kappa
    G.elliptic_new_psi G.elliptic_new_one, pow_one] at h
  simp only [kappaGenerator, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at h
  rw [h]
  exact EllipticPairDivisorGeometry.kappa_mul_psi G.forget G.sep G.irr G.psi L i

include L R in
/-- The κ₂ volume is the third power of the forgotten cotangent on the
three-marked elliptic curve. -/
theorem smooth_kappa_two :
    G.integration.integrate 1 _ stable
      (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 2))) = 1 / 24 := by
  rw [Z.map_kappaGenerator G.ellipticNew G.forget G.psi stable 2 (R.corolla.kappaGenerator 2)
    G.elliptic_new_psi G.elliptic_new_one, PsiClasses.kappa, G.forget.integrate_push]
  have hv := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L stable.option
    (Pi.single none 3) 0 (by decide)
  rw [G.psi.monomial_single, pow_zero, mul_one, show moment
    (Pi.single none 3 : Option (Fin 2) → ℕ) 0 = 1 by decide, Nat.cast_one] at hv
  exact hv

include L in
private theorem kappa_square :
    G.integration.integrate 1 _ stable (G.psi.kappa G.forget 1 _ stable 1 ^ 2) = 3 / 24 := by
  let e : Option (Fin 1) ≃ Fin 2 := Fintype.equivOfCardEq (by decide)
  have hk := G.square.forget_kappa G.irr G.psi G.psiForget G.tail G.sectionLaw 1 _ stableArity 1
  rw [L.laws.kappa, L.hp, EllipticPairVolumes.forget G.sep G.irr G.baseChange, pow_one] at hk
  have h := congrArg (C.rename 1 _ _ stableArity.option stable e) hk
  rw [map_sub, G.psi.kappa_rename, G.psi.rename_psi, EllipticPairVolumes.rename] at h
  have hL := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L stable
    (Pi.single (e none) 1) 1 (by decide)
  have hψ := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L stable
    (Pi.single (e none) 2) 0 (by decide)
  simp only [G.psi.monomial_single, pow_one, pow_zero, mul_one, moment,
    Finset.sum_pi_single', Finset.mem_univ, Fintype.card_fin, Nat.reduceLeDiff, Nat.reduceEqDiff,
    true_and, false_and, Nat.reduceAdd, add_zero, ↓reduceIte, Nat.cast_one] at hL hψ
  rw [sub_eq_iff_eq_add.mp h.symm, add_sq, EllipticPairVolumes.square_zero G.sep G.irr
    G.baseChange, zero_add, mul_assoc, mul_comm (ellipticBoundary G.irr stable),
    two_mul, map_add, map_add, hL, hψ]
  ring

include L R in
/-- The raw double-κ₁ corolla maps to the square by the two-term
forgetful formula, including its collision correction. -/
theorem smooth_kappa_square :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (oneVertex 1 _ stable (Finsupp.single 1 2) 0))) = 3 / 24 := by
  have h := Z.map_two_kappa_corolla G.ellipticNew R.second G.forget G.sep G.irr G.psi
    G.psiForget G.square G.tail G.sectionLaw stable 1 1 R.corolla R.second_kappa
    G.elliptic_new_psi R.second_psi G.elliptic_new_one R.second_one
  rw [← Finsupp.single_add, ← pow_two] at h
  exact (congrArg (G.integration.integrate 1 _ stable) h).trans (kappa_square G L)

end AxiomaticGW.GKM.EllipticPairTopVolumes
