/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalActionTensor
public import AxiomaticGW.GKM.GiventalFourPointCoefficients
public import AxiomaticGW.GKM.GiventalFourPointFrame
public import AxiomaticGW.Tautological.FourPointDivisors
public import AxiomaticGW.Tautological.KappaRealization

/-! # The full four-point class of a finite Novikov packet

The graph enumerator yields just the fundamental term, the translated vertex,
four cotangent legs and the three labelled separating divisors. The geometric
forgetful and gluing laws identify all eight divisor classes, before integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFourPointUnit
open TautologicalStratum GiventalGraphAction GiventalNovikovGraphAction
open GiventalNovikovJet GiventalNovikovEdge

local notation "fund" => fundamental 0 (Fin 4) WDVV.stableArity
local notation "kappa" => kappaGenerator 0 (Fin 4) WDVV.stableArity 1
local notation "psi" => (fun s : Fin 4 ↦ oneVertex 0 (Fin 4) WDVV.stableArity 0 (Pi.single s 1))

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
variable {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι] {N : ℕ}

/-- Evaluation of the entire graph action on the four-point space. The three
realization equalities below are supplied by primitive geometry in `divisors`. -/
theorem graphClass_eq (J : Factors N A ι W) (hn : 1 ≤ N) (out : A →+ K)
    (Z : StrataRealization C 0 (Fin 4)) (a : Fin 4 → W) (η : C.H 0 (Fin 4))
    (hfund : Z.map (StrataModule.basis fund) = 1)
    (hk : Z.map (StrataModule.basis kappa) = η)
    (hp : ∀ s, Z.map (StrataModule.basis (psi s)) = η)
    (hb : ∀ t, Z.map (StrataModule.basis (WDVV.columns t)) = η) :
    J.graphClass out 0 Z a =
      out (J.stratumCoefficient fund a) • (1 : C.H 0 (Fin 4)) +
        out (J.stratumCoefficient kappa a + (∑ s, J.stratumCoefficient (psi s) a) +
          ∑ t, J.stratumCoefficient (WDVV.columns t) a) • η := by
  have hd : StableArity.dimension 0 (Fin 4) = 1 := by decide
  rw [J.class_at_dimension out WDVV.stableArity (hd.trans_le hn), hd]
  have hdec : Classical.decEq (Fin 4) = (inferInstance : DecidableEq (Fin 4)) :=
    Subsingleton.elim _ _
  rw [hdec, GiventalFourPointFrame.sum_frame]
  simp only [hfund, hk, hp, hb, ← Finset.sum_smul, map_add, map_sum, add_smul]
  abel

variable {I : StableCurveIntegration C} {F : ForgetfulPushforward C I}
  {G : SeparatingPushforward C I}

/-- Starting with ordinary realization of marked cotangents, a forgotten mark and
the three WDVV gluings, every divisor in the complete four-point sum realizes to κ₁. -/
theorem divisors
    (Q : ForgetfulSquareCompatibility F G) (M : NonseparatingPushforward C I)
    (P : PsiClasses C) (Kψ : PsiForgetFormula P) (hψ : PsiBoundaryExpansion.TailCompatible Kψ G M)
    (H : PsiBoundaryExpansion.TailForgetCompatible C) (Z : StrataRealization C 0 (Fin 4))
    (B : StrataRealization C 0 (Option (Fin 4))) (A₃ : StrataRealization C 0 (Option (Fin 2)))
    (U : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis fund) = 1) (hp : Z.LegPsiCompatible P WDVV.stableArity)
    (hk : Z.KappaForgetfulCompatible B F WDVV.stableArity 1)
    (hnew : B.LegPsiCompatible P WDVV.stableArity.option)
    (hB : B.map (StrataModule.basis (fundamental _ _ WDVV.stableArity.option)) = 1)
    (hA : A₃.map (StrataModule.basis (fundamental _ _ StableArity.zero_option_fin_two)) = 1)
    (hsep : A₃.SeparatingCompatible A₃ U G
      StableArity.zero_option_fin_two StableArity.zero_option_fin_two)
    (hlabel : ∀ t, U.RelabelCompatible Z (StableArity.separating StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two) WDVV.stableArity (WDVV.labels t)) :
    let η := P.kappa F 0 (Fin 4) WDVV.stableArity 1
    Z.map (StrataModule.basis kappa) = η ∧ (∀ s, Z.map (StrataModule.basis (psi s)) = η) ∧
      ∀ t, Z.map (StrataModule.basis (WDVV.columns t)) = η := by
  refine ⟨Z.map_kappaGenerator B F P _ 1 hk hnew hB, ?_, ?_⟩
  · intro s
    rw [FourPointDivisors.kappa_eq_psi Q M P Kψ hψ H s]
    have h := Z.map_addLegPsi_single P WDVV.stableArity hp fund s 1
    rw [hz, one_mul, pow_one] at h
    simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using h
  · intro t
    rw [FourPointDivisors.kappa_eq_boundary Q M P Kψ hψ H t]
    exact WDVV.map_column A₃ U Z G hsep hA hlabel t

variable {B J : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Fintype J] [DecidableEq J]
    {D : EffectiveCurveMonoid B} {E : ℕ} {g h : J → NovikovSeries D K}
    {R : ℕ → Matrix J J (NovikovSeries D K)} {T : ℕ → J → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Forgetting the unit at label zero gives the entire four-point class as the pullback
of the three-point class, coefficient by coefficient. The divisor realization input is
proved from the forgetful and gluing geometry by `divisors`. -/
theorem flat_unit (c : Certified D E N g h R T) (hn : 1 ≤ N) (β : B) (hβ : β ∈ D.bounded E)
    (a : Fin 4 → J → NovikovSeries D K) (ha : a 0 = 1)
    (Z : StrataRealization C 0 (Fin 4)) (Z₃ : StrataRealization C 0 (Fin 3))
    (hz : Z.map (StrataModule.basis fund) = 1)
    (h₃ : Z₃.map (StrataModule.basis (fundamental 0 _ StableArity.zero_fin_three)) = 1)
    (hdiv : ∃ η : C.H 0 (Fin 4), Z.map (StrataModule.basis kappa) = η ∧
      (∀ s, Z.map (StrataModule.basis (psi s)) = η) ∧
      ∀ t, Z.map (StrataModule.basis (WDVV.columns t)) = η) :
    GiventalNovikovGraphAction.graphClass c β hβ 0 Z a =
      C.rename 0 _ (Fin 4) StableArity.zero_fin_three.option WDVV.stableArity
        (finSuccEquiv 3).symm (C.forget 0 (Fin 3) StableArity.zero_fin_three
          (GiventalNovikovGraphAction.graphClass c β hβ 0 Z₃ (fun s ↦ a s.succ))) := by
  obtain ⟨η, hk, hp, hb⟩ := hdiv
  let out := (coeffAtLinear (K := K) (D := D) (E := E) ⟨β, hβ⟩).toAddMonoidHom
  change (factors c).graphClass out 0 Z a = _
  rw [graphClass_eq (factors c) hn out Z a η hz hk hp hb,
    GiventalFourPointCoefficients.divisors_unit c hn a ha, map_zero, zero_smul, add_zero,
    GiventalNovikovGraphAction.threePoint, h₃, map_smul, map_one, map_smul, map_one]
  apply congrArg (· • (1 : C.H 0 (Fin 4)))
  have hv (i : J) : (factors c).vertex i 0 0 = project D E (g i) := by
    simp only [GiventalNovikovGraphAction.factors, pow_zero, mul_one,
      GiventalGraphAction.translation_zero]
  rw [(factors c).fundamental_coefficient]
  change coeffAt ⟨β, hβ⟩ _ = _
  simp only [hv, GiventalNovikovGraphAction.leg_zero, ← map_prod, ← map_mul, ← map_sum,
    coeffAt_project, Fin.prod_univ_succ (fun s : Fin 4 ↦ _), ha, Pi.one_apply, one_mul]

end AxiomaticGW.GKM.GiventalFourPointUnit
