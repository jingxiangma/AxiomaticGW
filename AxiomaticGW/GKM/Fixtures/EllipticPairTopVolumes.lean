/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopVolumeSmooth

/-! # Raw codimension-two integrals on the twice-marked elliptic curve

Cutting the ordered loop gives a four-point divisor. Cutting the separating
edge gives the product of the two component integrals, so every decoration
on its trivalent rational component vanishes by dimension. Graph symmetry
factors belong to the action coefficients and are absent from this table.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopVolumes

open EquivariantCoefficients TautologicalStratum
open EllipticPairTopFrame (columns)
open GiventalEllipticTwoFrame (stable handleStable labels)
open EllipticPairVolumes (Geometry moment)
open StableArity (zero_option_fin_two)

local notation "cut" => StableArity.double_option_iff.mpr stable
local notation "four" => WDVV.stableArity
local notation "joinLabels" => (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)

variable {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : Geometry G.forget G.sep G.irr G.psi) (R : Operations G)

include L in
private theorem rational :
    G.integration.integrate 0 _ zero_option_fin_two 1 = 1 := by
  let e : Option (Fin 2) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
  rw [← G.integration.integrate_rename 0 _ _ zero_option_fin_two PsiBoundaryExpansion.tailStable e,
    map_one, L.vol]

include L in
private theorem four_point :
    G.integration.integrate 0 _ four (G.psi.kappa G.forget 0 _ four 1) = 1 := by
  rw [FourPointDivisors.kappa_eq_boundary G.square G.irr G.psi G.psiForget G.tail G.sectionLaw 0,
    WDVV.boundaryClass, G.integration.integrate_rename, G.sep.integrate_push 0 0,
    G.integration.tensorIntegral_tmul, rational G L, one_mul]

include L R in
private theorem loop (x : TautologicalStratum 0 (Fin 4))
    (hx : V.map (StrataModule.basis x) = G.psi.kappa G.forget 0 _ four 1) :
    G.integration.integrate 1 _ stable
      (Z.map (StrataModule.basis ((x.relabel labels).nonseparating))) = 1 := by
  rw [G.elliptic_irr, G.irr.integrate_push 0, R.normalization, G.integration.integrate_rename,
    hx, four_point G L]

include L R in
private theorem loop_psi (i : Option (Option (Fin 2))) :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (oneVertex 0 _ cut 0 (Pi.single i 1)).nonseparating)) = 1 := by
  have e : Pi.single i 1 = (Pi.single (labels.symm i) 1 : Fin 4 → ℕ) ∘ labels.symm := by
    funext j
    simp only [Function.comp_apply, Pi.single_apply, labels.symm.injective.eq_iff]
  rw [e]
  exact loop G L R _ (G.divisors.2.2.1 (labels.symm i))

private theorem split (a : TautologicalStratum 1 (Option (Fin 0)))
    (b : TautologicalStratum 0 (Option (Fin 2))) :
    G.integration.integrate 1 _ stable
      (Z.map (StrataModule.basis ((a.separating b).relabel joinLabels))) =
    G.integration.integrate 1 _ handleStable (G.ellipticComponent.map (StrataModule.basis a)) *
      G.integration.integrate 0 _ zero_option_fin_two
        (G.rationalComponent.map (StrataModule.basis b)) := by
  rw [G.elliptic_relabel, G.integration.integrate_rename, G.elliptic_sep,
    G.sep.integrate_push 1 0, G.integration.tensorIntegral_tmul]

include L R in
private theorem handle_kappa :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (((kappaGenerator 1 _ handleStable 1).separating
        (fundamental 0 _ zero_option_fin_two)).relabel joinLabels))) = 1 / 24 := by
  rw [split, G.rational_component_one, rational G L, mul_one,
    G.ellipticComponent.map_kappaGenerator R.handleNew G.forget G.psi handleStable 1
      R.handle_kappa R.handle_new_psi R.handle_new_one, PsiClasses.kappa, G.forget.integrate_push]
  have h := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L handleStable.option
    (Pi.single none 2) 0 (by decide)
  rw [G.psi.monomial_single, pow_zero, mul_one, show moment
    (Pi.single none 2 : Option (Option (Fin 0)) → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  exact h

include L R in
private theorem handle_psi :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (((oneVertex 1 _ handleStable 0 (Pi.single none 1)).separating
        (fundamental 0 _ zero_option_fin_two)).relabel joinLabels))) = 1 / 24 := by
  have he := G.ellipticComponent.map_addLegPsi G.psi handleStable R.handle_psi
    (fundamental 1 _ handleStable) (Pi.single none 1)
  rw [G.elliptic_component_one, one_mul] at he
  simp only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at he
  rw [split, G.rational_component_one, rational G L, mul_one, he]
  have h := EllipticPairVolumes.integral G.forget G.sep G.irr G.psi L handleStable
    (Pi.single none 1) 0 (by decide)
  rw [pow_zero, mul_one, show moment
    (Pi.single none 1 : Option (Fin 0) → ℕ) 0 = 1 by decide, Nat.cast_one] at h
  exact h

private theorem tail_zero (b : TautologicalStratum 0 (Option (Fin 2))) (hb : b.codimension = 1) :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (((fundamental 1 _ handleStable).separating b).relabel joinLabels))) = 0 := by
  rw [split, C.eq_zero_of_dimension_lt 0 _ zero_option_fin_two _ _
    (G.rationalComponent.map_basis_degree b) (by rw [hb]; decide), map_zero, mul_zero]

private theorem tail_psi (i : Option (Fin 2)) :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis
      (((fundamental 1 _ handleStable).separating
        (oneVertex 0 _ zero_option_fin_two 0 (Pi.single i 1))).relabel joinLabels))) = 0 := by
  apply tail_zero
  simp only [oneVertex_codimension, Finsupp.sum_zero_index, zero_add, Finset.sum_pi_single',
    Finset.mem_univ, ↓reduceIte]

/-- Volumes of the nineteen raw columns in the geometric frame order. -/
def volume : Fin 19 → Coefficient :=
  ![1 / 24, 3 / 24, 2 / 24, 2 / 24, 1 / 24, 1 / 24, 1 / 24,
    1, 1, 1, 1, 1 / 24, 1 / 24, 0, 0, 0, 0, 1, 1]

include L R in
/-- All labelled top strata integrate to the displayed table before
division by the automorphism count of the decorated graph. -/
theorem integral (i : Fin 19) :
    G.integration.integrate 1 _ stable (Z.map (StrataModule.basis (columns i))) = volume i := by
  fin_cases i
  · exact smooth_kappa_two G L R
  · exact smooth_kappa_square G L R
  · exact smooth_mixed G L 0
  · exact smooth_mixed G L 1
  · exact smooth_psi G L (Pi.single 0 2) (by decide)
  · exact smooth_psi G L (Pi.single 1 2) (by decide)
  · exact smooth_psi G L (fun _ ↦ 1) (by decide)
  · exact loop G L R _ G.divisors.2.1
  · exact loop_psi G L R (some (some 0))
  · exact loop_psi G L R (some (some 1))
  · exact loop_psi G L R none
  · exact handle_kappa G L R
  · exact handle_psi G L R
  · exact tail_zero G _ (kappaGenerator_codimension 0 _ zero_option_fin_two 1)
  · exact tail_psi G none
  · exact tail_psi G (some 0)
  · exact tail_psi G (some 1)
  · exact loop G L R _ (G.divisors.2.2.2 0)
  · exact loop G L R _ (G.divisors.2.2.2 1)

end AxiomaticGW.GKM.EllipticPairTopVolumes
