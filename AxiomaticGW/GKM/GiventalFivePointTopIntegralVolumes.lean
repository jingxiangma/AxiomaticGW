/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopMass
public import AxiomaticGW.GKM.GiventalFivePointVolumes
public import AxiomaticGW.GKM.GiventalFivePointGeometryData
import AxiomaticGW.GKM.GiventalEllipticHandleEvaluation

/-! # Nodal volumes on the five-pointed rational curve

Cutting the specified tail gives the four-point degree and the trivalent
volume. The two-node trees cut again into two trivalent components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopIntegral

open TautologicalStratum GiventalFivePointTopFrame
open GiventalFivePointLabels (Marks main total inner)
open GiventalRationalTailNested (middleStable)
open GiventalEllipticHandleEvaluation (rational_psi)
open GiventalFivePointVolumes (Geometry)
open StableArity (zero_option_fin_two)

local notation "three" => zero_option_fin_two

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {V : StrataRealization C 0 Marks} {W : StrataRealization C 0 (Option (Fin 3))}
    {T : StrataRealization C 0 (Option (Fin 2))} {Z : StrataRealization C 0 (Fin 5)}
    (G : GiventalFivePointGeometry.Geometry V W T)
    (vol : G.integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible Z total stable e)

/-- Forgetful geometry underlying both the nodal and smooth volumes. -/
def geometry : Geometry G.forget G.sep G.irr G.psi :=
  ⟨G.psiForget, G.tail, G.sectionLaw, G.square, vol⟩

include vol in
private theorem trivalent {S : Type} [Fintype S] (s : StableArity 0 S) (hs : Fintype.card S = 3) :
    G.integration.integrate 0 S s 1 = 1 := by
  let e : S ≃ Option Bool := Fintype.equivOfCardEq (by rw [hs]; decide)
  rw [← G.integration.integrate_rename 0 _ _ s PsiBoundaryExpansion.tailStable e, map_one, vol]

include rename in
private theorem split (e : Marks ≃ Fin 5) (a : TautologicalStratum 0 (Option (Fin 3)))
    (b : TautologicalStratum 0 (Option (Fin 2))) :
    G.integration.integrate 0 _ stable (Z.map (StrataModule.basis ((a.separating b).relabel e))) =
      G.integration.integrate 0 _ main (W.map (StrataModule.basis a)) *
        G.integration.integrate 0 _ three (T.map (StrataModule.basis b)) := by
  rw [rename, G.integration.integrate_rename, G.join, G.sep.integrate_push 0 0,
    G.integration.tensorIntegral_tmul]

include vol in
private theorem main_degree (d : Option (Option (Fin 3))) :
    G.integration.integrate 0 _ main (W.map (StrataModule.basis (decoration main d))) = 1 := by
  cases d with
  | none =>
    rw [decoration, W.map_kappaGenerator (G.family 0 _) G.forget G.psi main 1 G.main_kappa
      G.main_new_leg G.main_new_one, PsiClasses.kappa, G.forget.integrate_push]
    exact GiventalFivePointVolumes.psi_square G.forget G.sep G.irr G.psi (geometry G vol)
      main.option (by decide) none
  | some i =>
    rw [decoration, rational_psi G.psi main W i G.main_leg G.main_one,
      ← pow_one (G.psi.psi 0 _ main i), ← G.psi.monomial_single,
      GiventalFivePointVolumes.monomial G.forget G.sep G.irr G.psi (geometry G vol)]
    rw [show GiventalEllipticDivisorShapes.labelledPsiValue (Pi.single i 1) = 1 by
      revert i
      decide +kernel, map_one]

include vol rename in
/-- Every degree-one decoration on the four-point factor has volume one. -/
theorem onMain_integral (p : Pair) (d : Option (Option (Fin 3))) :
    G.integration.integrate 0 _ stable (Z.map (StrataModule.basis (onMain p d))) = 1 := by
  rw [onMain, split G rename, main_degree G vol, G.rational_one, trivalent G vol three (by decide),
    one_mul]

include rename in
/-- Positive-degree decorations on the trivalent factor vanish. -/
theorem onTail_integral (p : Pair) (d : Option (Option (Fin 2))) :
    G.integration.integrate 0 _ stable (Z.map (StrataModule.basis (onTail p d))) = 0 := by
  have hd : (decoration three d).codimension = 1 := by
    cases d with
    | none => exact kappaGenerator_codimension 0 _ three 1
    | some i =>
      simp only [decoration, oneVertex_codimension, Finsupp.sum_zero_index, zero_add,
        Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
  rw [onTail, split G rename, C.eq_zero_of_dimension_lt 0 _ three _ _
    (T.map_basis_degree (decoration three d)) (by rw [hd]; decide), map_zero, mul_zero]

include vol in
private theorem inner_degree :
    G.integration.integrate 0 _ main (W.map (StrataModule.basis (inner 0))) = 1 := by
  have h := GluingExpression.map_stratum_eq_classValue G.family G.sep G.irr _ (G.inner 0)
  rw [G.left] at h
  rw [inner, ← GluingExpression.stratum_relabel, h, GluingExpression.classValue,
    G.integration.integrate_rename, GiventalNodeFactorization.bridge,
    GluingExpression.classValue, GluingExpression.classValue, GluingExpression.classValue,
    G.sep.integrate_push 0 0, G.integration.tensorIntegral_tmul, trivalent G vol three (by decide),
    trivalent G vol (middleStable (Fin 1)) (by decide), one_mul]

include vol rename in
/-- Three normalized trivalent factors give unit volume for every labelled tree. -/
theorem tree_integral (k : Fin 5) (i : Fin 3) :
    G.integration.integrate 0 _ stable (Z.map (StrataModule.basis (tree k i))) = 1 := by
  rw [tree, split G rename, inner_degree G vol, G.rational_one, trivalent G vol three (by decide),
    one_mul]

end AxiomaticGW.GKM.GiventalFivePointTopIntegral
