/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairEvaluation
public import AxiomaticGW.GKM.Fixtures.EllipticPairFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairProjector

/-! # Stabilizing the surface Hodge CohFT at two original markings

The same cotangent pole at the elliptic flag gives three different
stabilization maps. The empty opposite end requires a proper pushforward.
A single marking there becomes the name of the flag. A stable opposite
component contributes a separating Gysin map with the original label order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairCover EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)
open HodgeCohFT (HodgeChernPolynomial)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (p : Index X) (f : Factors) (hw : f.weight ≠ 0)

/-- The actual elliptic projector, multiplied by its normalized Euler factor,
the old descendants and the inverse smoothing denominator. -/
def source {S : Type} [Fintype S] (s : StableArity 1 S) (d : S → ℕ) (i : S) : C.H 1 S :=
  scale f • (((request X).euler p • (SurfaceHodgeCohFT.theory X H).omega 1 S s
    (fun _ ↦ Pi.single p 1)) * (P.monomial 1 S s d *
      StableBridgeLocalization.flag P s i (Units.mk0 f.weight hw)))

/-- Attach the marked three-pointed rational tail by the raw separating map. -/
def attach (a b : ℕ) : C.H 1 (Option (Fin 0)) →ₗ[Coefficient] C.H 1 (Fin 2) :=
  (C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
    (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)).toLinearMap.comp
    ((F.push 1 0 (Fin 0) (Fin 2) handleStable zero_option_fin_two).comp
      ((TensorProduct.mk Coefficient _ _).flip (rationalTail P a b)))

/-- Stabilization of the source class. The flag in either split case
takes exactly the slot of the distal label. -/
def vertex : C.H 1 (Fin 2) :=
  match f.retained with
  | (true, true) => U.push 1 _ stable (source X P H p f hw stable.option
      (fun i ↦ i.elim 0 ![f.first, f.second]) none)
  | (true, false) => source X P H p f hw stable ![f.first, 0] 1
  | (false, true) => source X P H p f hw stable ![0, f.second] 0
  | (false, false) => attach F P f.first f.second
      (source X P H p f hw handleStable (fun _ ↦ 0) none)

variable (L : Geometry U F N P)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 = P.psi 1 _ GenusOnePsi.stableArity 0)
    (he : (request X).euler p = f.euler) (ht : (request X).tangentSum p = f.tangentSum)

include L hL he ht in
private theorem through {S : Type} [Fintype S] [Nonempty S] (s : StableArity 1 S)
    (d : S → ℕ) (i : S) (J : C.H 1 S →ₗ[Coefficient] C.H 1 (Fin 2))
    (hn : arity f = StableArity.dimension 1 S) (ho : old f = ∑ j, d j)
    (hr : rationalDegree f = 0)
    (hm : ∀ h k, monomial U F N P f.retained f.first f.second h k =
      J (P.monomial 1 S s d * P.psi 1 S s i ^ k * ellipticBoundary N s ^ h)) :
    rowClass U F N P (f, expansion f) = J (source X P H p f hw s d i) := by
  have eq := funext fun h ↦ funext (hm h)
  change evaluate (monomial U F N P f.retained f.first f.second) _ = _
  rw [eq, ← map_evaluate, evaluate_expansion f P s d i _ (boundary_degree N s) hn ho hr hw,
    source, EllipticPairProjector.numerator X L H hL p s, he, ht]

include L hL he ht in
/-- All four distributions agree with the surface Hodge theory at class level,
including distributions whose integral or restriction vanishes. -/
theorem row_eq :
    rowClass U F N P (f, expansion f) = vertex X U F P H p f hw := by
  rw [vertex]
  match h : f.retained with
  | (true, true) =>
    refine through X U F N P H p f hw L hL he ht stable.option
      (fun i ↦ i.elim 0 ![f.first, f.second]) none (U.push 1 _ stable)
      (by rw [arity, h]; decide) ?_ (by rw [rationalDegree, h]; rfl) ?_
    · simp only [old, h, ↓reduceIte, Fintype.sum_option, Option.elim_none, Option.elim_some,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    · intro u k
      simp only [h, monomial, realize, PsiClasses.monomial, Fintype.prod_option,
        Option.elim_none, Option.elim_some, pow_zero, one_mul]
      rw [mul_comm (_ ^ k)]
  | (true, false) =>
    refine through X U F N P H p f hw L hL he ht stable ![f.first, 0] 1 LinearMap.id
      (by rw [arity, h]; decide) ?_ (by rw [rationalDegree, h]; rfl) ?_
    · simp only [old, h, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro u k
      simp only [h, monomial, realize, PsiClasses.monomial, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, LinearMap.id_apply]
  | (false, true) =>
    refine through X U F N P H p f hw L hL he ht stable ![0, f.second] 0 LinearMap.id
      (by rw [arity, h]; decide) ?_ (by rw [rationalDegree, h]; rfl) ?_
    · simp only [old, h, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro u k
      simp only [h, monomial, realize, PsiClasses.monomial, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, one_mul, LinearMap.id_apply]
      rw [mul_comm (_ ^ k)]
  | (false, false) =>
    by_cases hab : f.first = 0 ∧ f.second = 0
    · refine through X U F N P H p f hw L hL he ht handleStable (fun _ ↦ 0) none
        (attach F P f.first f.second) (by rw [arity, h]; decide) ?_ ?_ ?_
      · simp only [old, h, Bool.false_eq_true, ↓reduceIte, add_zero, Finset.sum_const_zero]
      · simp only [rationalDegree, h, ↓reduceIte, hab.1, hab.2, add_zero]
      · intro u k
        simp only [h, monomial, realize, PsiClasses.monomial, Fintype.prod_option,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
        rfl
    · have hr : rationalDegree f ≠ 0 := by
        simp only [rationalDegree, h, ↓reduceIte]
        omega
      simp only [rowClass, expansion, profiles, if_neg hr, List.map_nil, evaluate, List.sum_nil,
        attach, LinearMap.comp_apply, LinearMap.zero_apply, rationalTail_eq, if_neg hab, map_zero]

open EllipticPairFan

variable (d : Direction X) (j l : Index X) (a b : ℕ)

/-- The complete stabilized fan sum using the geometric Hodge theory at every elliptic vertex. -/
def classValue : C.H 1 (Fin 2) :=
  ((addresses X d).map fun z ↦ vertex X U F P H (elliptic X z) (factors X d j l a b z)
    (weight_ne X d j l a b z)).sum

include L hL in
/-- The ordered upstairs expansion recovers the unintegrated Hodge sum,
with no assumption equating a localization number to a cohomology class. -/
theorem class_eq :
    ((addresses X d).map (fun z ↦ rowClass U F N P (row X d j l a b z))).sum =
      classValue X U F P H d j l a b := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  exact row_eq X U F N P H (elliptic X z) _ (weight_ne X d j l a b z) L hL rfl rfl

end AxiomaticGW.GKM.EllipticPairHodge
