/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.SurfacePacketUnit
public import AxiomaticGW.GKM.SurfacePacketDivisorUnit
public import AxiomaticGW.GKM.GiventalDimensionOneSewing

/-! # Flat surface tensors at a unit marking

The unit occupies the extra `none` marking. On the three-pointed rational
curve the complete class recovers the original pairing at curve zero and
vanishes in every other retained class. This uses constancy of the surface
metric and unit while allowing both the projectors and their norms to move.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients Matrix TautologicalStratum GiventalNovikovGraphAction
open GiventalNovikovJet GiventalNovikovEdge GiventalDivisorUnit
open StableArity (zero_option_fin_two)

variable {B ι S S' : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype S'] {D : EffectiveCurveMonoid B}
    {E n l : ℕ} {g h u : ι → NovikovSeries D Coefficient}
    {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient}
    (frame : Certified D E g P Q η u)
    (J : GiventalNovikovJet.Certified D E n g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (v : ι → Coefficient) (hu : u = fun i ↦ NovikovSeries.C D (v i))
    (β : B) (hb : β ∈ D.bounded E)

/-- Simultaneously renaming the inputs and the output gives the tensor on
the new labels at the same curve class. -/
theorem flatTensor_relabel (Z : StrataRealization C l S) (Z' : StrataRealization C l S')
    (s : StableArity l S) (s' : StableArity l S') (e : S ≃ S')
    (hZ : Z.RelabelCompatible Z' s s' e) :
    (C.rename l S S' s s' e).toLinearMap.compMultilinearMap
      ((frame.flatTensor J β hb l Z).domDomCongr e) = frame.flatTensor J β hb l Z' := by
  apply MultilinearMap.ext
  intro a
  rw [LinearMap.compMultilinearMap_apply, AlgEquiv.toLinearMap_apply,
    MultilinearMap.domDomCongr_apply, flatTensor_apply, flatTensor_apply]
  exact frame.surfaceClass_relabel J β hb Z Z' s s' e hZ (fun t i ↦ NovikovSeries.C D (a t i))

include hu in
private theorem flatTensor_unit_apply (Z : StrataRealization C l (Option S))
    (a : S → ι → Coefficient) :
    frame.flatTensor J β hb l Z (Option.elim' v a) =
      frame.surfaceClass J β hb l Z (Option.elim' u (fun s i ↦ NovikovSeries.C D (a s i))) := by
  rw [flatTensor_apply]
  apply congrArg (frame.surfaceClass J β hb l Z)
  subst u
  funext t
  cases t <;> rfl

include frame hη in
private theorem projected_pair (a b : ι → Coefficient) :
    (∑ i, project D E (g i) *
      (project D E ((P *ᵥ (fun j ↦ NovikovSeries.C D (a j))) i) *
       project D E ((P *ᵥ (fun j ↦ NovikovSeries.C D (b j))) i))) =
      project D E (NovikovSeries.C D (π.form a b)) := by
  have repr (x : ι → Coefficient) : ⇑((Pi.basisFun Coefficient ι).repr x) = x :=
    funext (Pi.basisFun_repr _ _ _)
  rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec (Pi.basisFun Coefficient ι),
    repr, repr, RingHom.map_dotProduct, RingHom.map_dotProduct]
  simp only [Function.comp_def, RingHom.map_mulVec]
  rw [← hη, ← frame.metric_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, mul_left_comm]

section Normalization
include hη hu

/-- The normalized vertex is evaluated over the rational algebra of retained coefficients. -/
local instance surfaceFlatUnitRat : Algebra ℚ (Coefficients D Coefficient E) :=
  rationalAlgebra D Coefficient E

private theorem flatTensor_metric (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → ι → Coefficient) :
    frame.flatTensor J β hb 0 V (fun | none => v | some i => a i) =
      NovikovSeries.C D (π.form (a 0) (a 1)) β • (1 : C.H 0 (Option (Fin 2))) := by
  trans frame.flatTensor J β hb 0 V (Option.elim' v a)
  · apply congrArg (frame.flatTensor J β hb 0 V)
    funext t
    cases t <;> rfl
  rw [flatTensor_unit_apply frame J v hu]
  rw [frame.surfaceClass_with_unit, graphClass,
    GiventalDimensionOneSewing.vertex_class J _ zero_option_fin_two
      (by norm_num [StableArity.dimension]) V hv]
  apply congrArg (· • (1 : C.H 0 (Option (Fin 2))))
  refine Eq.trans ?_ (coeffAt_project ⟨β, hb⟩ (NovikovSeries.C D (π.form (a 0) (a 1))))
  apply congrArg (coeffAt ⟨β, hb⟩)
  change (FixedPointAlgebra.algebra J.inverseMetricUnit).correlator 0 _ _ = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_zero, mul_one, Fintype.prod_option, Option.elim_none, Pi.one_apply, map_one,
    one_mul, Option.elim_some, Fin.prod_univ_two]
  exact projected_pair frame π hη (a 0) (a 1)

/-- The curve-zero three-point unit class is the scalar image of the perfect pairing. -/
theorem flatTensor_normalization_zero (h₀ : 0 ∈ D.bounded E)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → ι → Coefficient) :
    frame.flatTensor J 0 h₀ 0 V (fun | none => v | some i => a i) =
      algebraMap Coefficient (C.H 0 (Option (Fin 2))) (π.form (a 0) (a 1)) := by
  refine Eq.trans (flatTensor_metric frame J π hη v hu 0 h₀ V hv a) ?_
  rw [NovikovSeries.coeff_C_zero, Algebra.algebraMap_eq_smul_one]

/-- Every retained nonzero curve coefficient of the three-point unit class vanishes. -/
theorem flatTensor_normalization_nonzero (hne : β ≠ 0)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → ι → Coefficient) :
    frame.flatTensor J β hb 0 V (fun | none => v | some i => a i) = 0 := by
  refine Eq.trans (flatTensor_metric frame J π hη v hu β hb V hv a) ?_
  have hzero : NovikovSeries.C D (π.form (a 0) (a 1)) β = 0 := NovikovSeries.coeff_C_ne D hne _
  rw [hzero, zero_smul]

end Normalization

section Forgetful

variable {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (geom : FirstOrderUnitRealization U F N ψ Z l)

include hu geom

/-- For the first-order action the unit is the forgetful pullback as a full
class at every stable arity. This comparison does not require a flat metric. -/
theorem flatTensor_unit_insert (J₁ : GiventalNovikovJet.Certified D E 1 g h R T)
    (s : StableArity l S) (a : S → ι → Coefficient) :
    frame.flatTensor J₁ β hb l (Z l (Option S)) (fun | none => v | some t => a t) =
      C.forget l S s (frame.flatTensor J₁ β hb l (Z l S) a) := by
  trans frame.flatTensor J₁ β hb l (Z l (Option S)) (Option.elim' v a)
  · apply congrArg (frame.flatTensor J₁ β hb l (Z l (Option S)))
    funext t
    cases t <;> rfl
  rw [flatTensor_unit_apply frame J₁ v hu, flatTensor_apply,
    frame.surface_first_order_unit β hb U F N ψ Z geom]

/-- In particular, adding the unit to any three-pointed rational curve
gives the four-point forgetful pullback at every positive jet order. -/
theorem flatTensor_unit_insert_of_dimension_le_one (hn : 1 ≤ n) (s : StableArity l S)
    (hd : StableArity.dimension l (Option S) ≤ 1) (a : S → ι → Coefficient) :
    frame.flatTensor J β hb l (Z l (Option S)) (fun | none => v | some t => a t) =
      C.forget l S s (frame.flatTensor J β hb l (Z l S) a) := by
  trans frame.flatTensor J β hb l (Z l (Option S)) (Option.elim' v a)
  · apply congrArg (frame.flatTensor J β hb l (Z l (Option S)))
    funext t
    cases t <;> rfl
  rw [flatTensor_unit_apply frame J v hu, flatTensor_apply]
  have test := frame.surface_unit_mul_divisor J β hb U F N ψ Z geom hn s
    (fun t i ↦ NovikovSeries.C D (a t i)) 1 SetLike.GradedOne.one_mem hd
  rw [mul_one, mul_one] at test
  exact test.symm

end Forgetful

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
