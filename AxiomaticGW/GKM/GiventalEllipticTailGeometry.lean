/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTailGeometryData
import AxiomaticGW.GKM.GiventalRationalTailKappa

/-! # Pullback to the separating boundary of the twice-marked elliptic curve

The rational factor is trivalent. Its positive kappa and cotangent classes
vanish, leaving only the elliptic flag in the normal class. The irreducible
divisor pulls back from the one-marked curve under forgetting, so the section
law computes its restriction with both branches still ordered.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailGeometry

open GiventalEllipticTwoFrame TautologicalStratum PsiBoundaryExpansion
open GiventalNodeFactorization (loop)
open scoped TensorProduct

local notation "three" => StableArity.zero_option_fin_two
local notation "combined" => handleStable.separating three
local notation "joinLabels" => (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V) (R : Operations G)

include G

/-- The fundamental stratum restricts to the unit on the normalization. -/
theorem fundamental_pull :
    pull C (Z.map (StrataModule.basis (fundamental 1 _ stable))) = 1 := by
  rw [G.elliptic_one, map_one]

include R in
/-- The positive kappa class comes entirely from the elliptic component. -/
theorem kappa_pull :
    pull C (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) =
      G.ellipticComponent.map (StrataModule.basis (kappaGenerator 1 _ handleStable 1)) ⊗ₜ[K]
        (1 : C.H 0 (Option (Fin 2))) := by
  rw [Z.map_kappaGenerator G.ellipticNew G.forget G.psi stable 1 G.elliptic_kappa
    G.elliptic_new_psi G.elliptic_new_one,
    G.ellipticComponent.map_kappaGenerator R.handleNew G.forget G.psi handleStable 1
      R.handle_kappa R.handle_new_psi R.handle_new_one]
  rw [show ((1 : ℕ+) : ℕ) = 1 by rfl,
    ← G.psi.kappa_rename G.forget 1 _ _ combined stable joinLabels 1]
  simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  rw [GiventalRationalTailKappa.pullback_right G.forget G.psi G.square G.psiForget G.tail
    G.sectionLaw handleStable three 1 (by decide),
    C.eq_zero_of_dimension_lt 0 _ three 1 _ (G.psi.kappa_degree G.forget 0 _ three 1)
      (by decide), TensorProduct.tmul_zero, add_zero]

private theorem rational_psi (i : Option (Fin 2)) : G.psi.psi 0 _ three i = 0 :=
  C.eq_zero_of_dimension_lt 0 _ three 1 _ (G.psi.psi_degree 0 _ three i) (by decide)

/-- Both marked legs restrict to the trivalent rational component. -/
theorem psi_pull (i : Fin 2) : pull C (Z.map (StrataModule.basis (psi i))) = 0 := by
  have eq := Z.map_addLegPsi_single G.psi stable G.elliptic_psi (fundamental 1 _ stable) i 1
  rw [G.elliptic_one, one_mul, pow_one] at eq
  have hp : Z.map (StrataModule.basis (psi i)) = G.psi.psi 1 _ stable i := by
    simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using eq
  have hr := G.psi.rename_psi 1 _ _ combined stable joinLabels (.inr i)
  rw [show joinLabels (.inr i) = i by fin_cases i <;> rfl] at hr
  rw [hp, ← hr]
  simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  rw [G.psi.separating_psi_right 1 0 _ _ handleStable three i, rational_psi G,
    TensorProduct.tmul_zero]

include R in
/-- Self-intersection inserts the negative cotangent of the elliptic flag. -/
theorem tail_pull :
    pull C (Z.map (StrataModule.basis tail)) =
      -(G.ellipticComponent.map
        (StrataModule.basis (oneVertex 1 _ handleStable 0 (Pi.single none 1))) ⊗ₜ[K]
          (1 : C.H 0 (Option (Fin 2)))) := by
  have he := G.ellipticComponent.map_addLegPsi_single G.psi handleStable R.handle_psi
    (fundamental 1 _ handleStable) none 1
  rw [G.elliptic_component_one, one_mul, pow_one] at he
  simp only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at he
  rw [he, tail, G.elliptic_relabel]
  change pull C (C.rename 1 _ _ combined stable joinLabels (G.ellipticSplit.map
    (StrataModule.basis ((fundamental 1 _ handleStable).separating
      (fundamental 0 _ three))))) = _
  rw [G.elliptic_sep, G.elliptic_component_one, G.rational_component_one]
  simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  rw [GiventalRationalTailNormal.self_pullback_right G.sep G.psi G.baseChange G.psiForget
    G.tail G.sectionLaw handleStable three, rational_psi G, TensorProduct.tmul_zero, add_zero]

private theorem irr_rename {S T : Type} [Fintype S] [Fintype T] (s : StableArity 1 S)
    (t : StableArity 1 T) (e : S ≃ T) :
    C.rename 1 _ _ s t e (G.irr.push 0 S s 1) = G.irr.push 0 T t 1 := by
  have h := DFunLike.congr_fun (G.irr.push_rename 0 S T s t e) 1
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] using h.symm

private theorem loop_section :
    C.separating 1 0 (Fin 0) (Fin 2) handleStable three
      (G.irr.push 0 _ combined 1) =
      G.irr.push 0 _ handleStable 1 ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2))) := by
  let h₁ : StableArity 1 (Fin 1) := by norm_num [StableArity]
  let i := (0 : Fin 1)
  let M := {j : Fin 1 // j ≠ i}
  let h := tailMainStable h₁ i
  have hs := G.sectionLaw 1 _ h₁ i (G.irr.push 0 _ h₁ 1)
  rw [G.baseChange.nonseparating, map_one, map_one, irr_rename G] at hs
  simp only [tailRestriction, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hs
  rw [← irr_rename G (h.separating tailStable) h₁.option (tailLabels i),
    AlgEquiv.symm_apply_apply] at hs
  let left : M ≃ Fin 0 := Fintype.equivFinOfCardEq (by decide +kernel)
  let right : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq (by decide +kernel)
  have hnat := DFunLike.congr_fun (C.separating_natural 1 0 M Bool (Fin 0) (Fin 2)
    h tailStable handleStable three left right) (G.irr.push 0 _ (h.separating tailStable) 1)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at hnat
  rw [hs, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, irr_rename G,
    irr_rename G, map_one (C.rename 0 _ _ tailStable three right.optionCongr).toAlgHom] at hnat
  exact hnat.symm

include R in
/-- The ordered irreducible divisor restricts to the elliptic component
with no additional symmetry factor. -/
theorem irreducible_pull :
    pull C (Z.map (StrataModule.basis irreducible)) =
      G.ellipticComponent.map (StrataModule.basis
        (loop (StableArity.double_option_iff.mpr handleStable)).stratum) ⊗ₜ[K]
          (1 : C.H 0 (Option (Fin 2))) := by
  change pull C (Z.map (StrataModule.basis
    (fundamental 0 _ (StableArity.double_option_iff.mpr stable)).nonseparating)) =
    G.ellipticComponent.map (StrataModule.basis
      (fundamental 0 _ (StableArity.double_option_iff.mpr handleStable)).nonseparating) ⊗ₜ[K] _
  rw [G.elliptic_irr, G.normalization_one, R.handle_irr, R.handle_cut_one,
    ← irr_rename G combined stable joinLabels]
  simp only [pull, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  exact loop_section G

end AxiomaticGW.GKM.GiventalEllipticTailGeometry
