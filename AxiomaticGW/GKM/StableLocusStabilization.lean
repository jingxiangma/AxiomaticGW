/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.GluingForgetful
public import AxiomaticGW.Tautological.ForgetfulIntegrals
public import AxiomaticGW.CohFT.ForgetfulNonseparatingKappa
public import AxiomaticGW.CohFT.ForgetfulSeparatingKappa
public import AxiomaticGW.Tautological.ForgetfulKappa
public import AxiomaticGW.Tautological.LowGenus
public import AxiomaticGW.Tautological.LegPsiRealization

/-! # Removing auxiliary markings from a localization locus

An unmarked moving end leaves a temporary smooth marking on the contracted
component. Realize the expanded stable graph, transport its old-first labels
to the ordered universal curves and properly forget the added markings. This
also contracts a component that ceases to be stable during a later forgetting.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.StableLocusStabilization

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    {g n : ℕ} {S : Type} [Fintype S]

/-- Forget the last-added label first, using the proper universal curve map at each step. -/
def forgetAux (h : StableArity g S) : (k : ℕ) → C.H g (ExtraMarkings k S) →ₗ[R] C.H g S
  | 0 => LinearMap.id
  | k + 1 => (forgetAux h k).comp (U.push g (ExtraMarkings k S) (h.extraMarkings k))

/-- Multiplication by an arbitrary downstairs class commutes with the whole proper tower. -/
theorem projection (h : StableArity g S) (k : ℕ) (a : C.H g S) (x : C.H g (ExtraMarkings k S)) :
    forgetAux U h k (C.forgetExtra g S h k a * x) = a * forgetAux U h k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change forgetAux U h k (U.push _ _ _ (C.forget _ _ _ (C.forgetExtra g S h k a) * x)) = _
    rw [U.projection_formula, ih]
    rfl

/-- Proper integration along the tower, including classes on subsequently unstable vertices. -/
theorem integrate_forgetAux (h : StableArity g S) (k : ℕ) (x : C.H g (ExtraMarkings k S)) :
    I.integrate g S h (forgetAux U h k x) = I.integrate g _ (h.extraMarkings k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (ih (U.push _ _ _ x)).trans (U.integrate_push g _ (h.extraMarkings k) x)

/-- Reindex a numbered expanded native locus to the nested optional labels. The final `k`
labels are the auxiliary ones. This map acts on its complete realized class. -/
def push (h : StableArity g (Fin n)) (k : ℕ) : C.H g (Fin (n + k)) →ₗ[R] C.H g (Fin n) :=
  let e := ExtraMarkings.finEquiv k n
  (forgetAux U h k).comp
    (C.rename g _ _ ((StableArity.equiv e).mp (h.extraMarkings k))
      (h.extraMarkings k) e.symm).toLinearMap

/-- A finite localization expansion pushes forward with the original coefficients. -/
theorem push_sum (h : StableArity g (Fin n)) (k : ℕ) {ι : Type} [Fintype ι]
    (a : ι → R) (x : ι → C.H g (Fin (n + k))) :
    push U h k (∑ i, a i • x i) = ∑ i, a i • push U h k (x i) := by
  simp only [map_sum, map_smul]

open PointTarget

/-- A single rational contracted component has no gluing factors. The old and auxiliary
powers contribute together to its multinomial integral before any labels are forgotten. -/
theorem integrate_corolla (h : StableArity 0 (Fin n)) (A : StrataRealization C 0 (Fin n))
    (P : PsiClasses C) (G : GenusZeroPsiFormula P I) (hp : A.LegPsiCompatible P h)
    (hf : A.map (StrataModule.basis (.fundamental _ _ h)) = 1) (d : Fin n → ℕ) :
    I.integrate 0 (Fin n) h (A.map (StrataModule.basis (.oneVertex 0 _ h 0 d))) =
      algebraMap ℚ R (genusZeroPsiValue n d) := by
  have hrow := A.map_addLegPsi P h hp (.fundamental _ _ h) d
  rw [hf, one_mul, TautologicalStratum.fundamental, TautologicalStratum.addLegPsi_oneVertex,
    show (fun _ : Fin n ↦ (0 : ℕ)) + d = d from zero_add d] at hrow
  rw [hrow, ← G.formula n h, intersectionNumber_of_stable P I 0 (Fin n) h]

/-- Transport the pullback of a test on the requested arity to the numbered expanded locus. -/
def pull (h : StableArity g (Fin n)) (k : ℕ) : C.H g (Fin n) →ₐ[R] C.H g (Fin (n + k)) :=
  let e := ExtraMarkings.finEquiv k n
  (C.rename g _ _ (h.extraMarkings k) ((StableArity.equiv e).mp
    (h.extraMarkings k)) e).toAlgHom.comp (C.forgetExtra g _ h k)

theorem integrate_push_one (h : StableArity g (Fin n)) (k : ℕ) (x : C.H g (Fin (n + k))) :
    I.integrate g _ h (push U h k x) = I.integrate g _ ((StableArity.equiv
      (ExtraMarkings.finEquiv k n)).mp (h.extraMarkings k)) x := by
  rw [push, LinearMap.comp_apply, integrate_forgetAux, AlgEquiv.toLinearMap_apply,
    I.integrate_rename]

/-- Every downstairs pairing uses the actual pulled-back test on the expanded graph. -/
theorem integrate_push (h : StableArity g (Fin n)) (k : ℕ) (a : C.H g (Fin n))
    (x : C.H g (Fin (n + k))) :
    I.integrate g _ h (a * push U h k x) = I.integrate g _ ((StableArity.equiv
      (ExtraMarkings.finEquiv k n)).mp (h.extraMarkings k)) (pull h k a * x) := by
  let e := ExtraMarkings.finEquiv k n
  let f := C.rename g _ _ (h.extraMarkings k) ((StableArity.equiv e).mp (h.extraMarkings k)) e
  rw [push, LinearMap.comp_apply, ← projection, integrate_forgetAux]
  change I.integrate g _ _ (C.forgetExtra g _ h k a * _) = I.integrate g _ _ (f _ * x)
  rw [← I.integrate_rename g _ _ (h.extraMarkings k)
    ((StableArity.equiv e).mp (h.extraMarkings k)) e, map_mul]
  congr 2
  rw [AlgEquiv.toLinearMap_apply, ← AlgEquiv.trans_apply, ← C.rename_trans,
    Equiv.symm_trans_self, C.rename_refl]
  rfl

/-- An expanded homogeneous class loses exactly one degree per auxiliary marking. -/
theorem forgetAux_degree (h : StableArity g S) (k d : ℕ) (x : C.H g (ExtraMarkings k S))
    (hx : x ∈ (C.H g _).degree (d + k)) : forgetAux U h k x ∈ (C.H g S).degree d := by
  induction k with
  | zero => exact hx
  | succ k ih => exact ih _ (U.push_degree g _ (h.extraMarkings k) _ x hx)

theorem push_degree (h : StableArity g (Fin n)) (k d : ℕ) (x : C.H g (Fin (n + k)))
    (hx : x ∈ (C.H g _).degree (d + k)) : push U h k x ∈ (C.H g _).degree d := by
  apply forgetAux_degree
  exact C.rename_degree g _ _ _ _ _ _ x hx

/-- Terms below the number of forgotten markings vanish, including the degree-zero term
of an unmarked moving end with no compensating cotangent. -/
theorem forgetAux_vanish (h : StableArity g S) (k d : ℕ) (hd : d < k)
    (x : C.H g (ExtraMarkings k S)) (hx : x ∈ (C.H g _).degree d) : forgetAux U h k x = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    cases d with
    | zero =>
      change forgetAux U h k (U.push g _ (h.extraMarkings k) x) = 0
      rw [U.push_eq_zero_of_degree_zero _ _ _ _ hx, map_zero]
    | succ d => exact ih d (by omega) _ (U.push_degree g _ (h.extraMarkings k) _ x hx)

theorem push_vanish (h : StableArity g (Fin n)) (k d : ℕ) (hd : d < k)
    (x : C.H g (Fin (n + k))) (hx : x ∈ (C.H g _).degree d) : push U h k x = 0 := by
  apply forgetAux_vanish U h k d hd
  exact C.rename_degree g _ _ _ _ _ _ x hx

open PsiBoundaryExpansion
open scoped TensorProduct

variable (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (H : TailForgetCompatible C) (vol : I.integrate 0 (Option Bool) tailStable 1 = 1)

include H vol

/-- A trivalent vertex carrying the auxiliary marking, a surviving marking and one node
contracts to that surviving marking, with every insertion on the other components retained. -/
theorem contract_tip_test [DecidableEq S] (h : StableArity g S) (i : S) (x a : C.H g S) :
    I.integrate g S h (a * U.push g S h (tailPush F h i x)) = I.integrate g S h (a * x) := by
  rw [← U.projection_formula, U.integrate_push, forget_mul_tailPush F H, integrate_tailPush,
    vol, mul_one]

/-- The trivalent bridge inserted at an ordered branch of a nonseparating node.
Forgetting its auxiliary leg merges the two consecutive nodes, including when the
resulting edge is a loop. Both original normalization branch labels are retained. -/
theorem contract_handle_test [DecidableEq S] (J : ForgetfulNonseparatingComposition U N)
    (h : StableArity (g + 1) S) (i : Option (Option S)) (x : C.H g (Option (Option S)))
    (a : C.H (g + 1) S) :
    let sn := StableArity.double_option_iff.mpr h
    let z := tailPush F sn i x
    I.integrate (g + 1) S h (a * U.push (g + 1) S h (N.push g (Option S) h.option
      (C.rename g _ _ sn.option (StableArity.double_option_iff.mpr h.option)
        (forgetNonseparatingEquiv S).symm z))) =
      I.integrate (g + 1) S h (a * N.push g S h x) := by
  dsimp only
  rw [J.push_comp, N.integrate_mul_push, N.integrate_mul_push, contract_tip_test U F H vol]

/-- The two edges incident to a collapsing trivalent bridge may separate the curve.
In that case, forgetting merges them into the separating edge of the two original
components. Raw gluing and the product integrals retain arbitrary decorations on either side. -/
theorem contract_separating_test {g' : ℕ} {T : Type} [Fintype T] [DecidableEq S]
    (J : ForgetfulSeparatingComposition U F)
    (h : StableArity g (Option S)) (k : StableArity g' (Option T))
    (x : C.H g (Option S)) (y : C.H g' (Option T)) (a : C.H (g + g') (S ⊕ T)) :
    let z := tailPush F h none x
    I.integrate (g + g') _ (h.separating k) (a * U.push (g + g') _ (h.separating k)
      (C.rename (g + g') _ _ (h.option.separating k) (h.separating k).option
        (optionSumEquivLeft S T).symm (F.push g g' (Option S) T h.option k
          (C.rename g _ _ h.option h.option (swapDoubleOption S) z ⊗ₜ[R] y)))) =
      I.integrate (g + g') _ (h.separating k) (a * F.push g g' S T h k (x ⊗ₜ[R] y)) := by
  dsimp only
  rw [J.push_left g g' S T h k, F.integrate_mul_push, F.integrate_mul_push]
  generalize C.separating g g' S T h k a = w
  induction w using TensorProduct.induction_on with
  | zero => rw [zero_mul, zero_mul]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      I.tensorIntegral_tmul, I.tensorIntegral_tmul, contract_tip_test U F H vol]
  | add w v hw hv => rw [add_mul, add_mul, map_add, map_add, hw, hv]

end AxiomaticGW.GKM.StableLocusStabilization
