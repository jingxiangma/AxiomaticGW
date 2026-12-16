/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveToricFrame
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuartic
public import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Determining the primitive genus-two scalar from the toric three-point tensor

The three surfaces have different effective bases. Retaining one square-zero
coordinate per primitive generator separates their genus-two coefficients.
The constant term of the three-point tensor still carries both torus characters.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuartic

open EquivariantCoefficients EquivariantCalibrationReplay FirstOrderFixedPoints
open SemisimpleCalibration (presentation request_eq)
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (tensor generator)
open Matrix

variable (X : SurfaceTarget)

/-- The classical localized triple together with the native tensor in each primitive class. -/
def three (i j k : Index X) : PrimitiveScalars X :=
  let b := (request X).restrictions
  ⟨pairing (request X).euler (b.col i * b.col j) (b.col k), fun d ↦ tensor x y X d i j k⟩

theorem model_three (i j k : Index X) :
    (model X).omega 0 (Fin 3) StableArity.zero_fin_three
      ![toricBasis X i, toricBasis X j, toricBasis X k] = three X i j k := by
  rw [toricBasis_apply, toricBasis_apply, toricBasis_apply, model]
  apply TrivSqZeroExt.ext
  · rw [FirstOrderTFT.threePoint]
    rfl
  · funext d
    rw [FirstOrderTFT.threePoint_coefficient]
    simpa only [request_eq, three, TrivSqZeroExt.snd_mk] using (presentation X).cubic_basis d i j k

variable {Cε : StableCurveCohomology (PrimitiveScalars X)}
    (Ωε : CohFT (PrimitiveScalars X) (Index X → PrimitiveScalars X) Cε)
    (Zε : ConnectedDegreeZero Cε)

/-- Agreement of an imported CohFT with the finite native toric data in the flat basis. -/
structure MatchesNative : Prop where
  metric : ∀ i j, Ωε.pairing.form (toricBasis X i) (toricBasis X j) =
    algebraMap Coefficient (PrimitiveScalars X) ((tables X).metric i j)
  triple : ∀ i j k, Ωε.scalarOmega Zε 0 (Fin 3) StableArity.zero_fin_three
    ![toricBasis X i, toricBasis X j, toricBasis X k] = three X i j k

/-- The explicit fixed-point model realizes all the finite metric and triple comparisons. -/
theorem model_matches : MatchesNative X (model X)
    (constantStableCurveCohomology.connectedDegreeZero (PrimitiveScalars X)) := by
  refine ⟨model_pair X, ?_⟩
  intro i j k
  change (↑((DirectSum.decompose (constantDegree (PrimitiveScalars X))
    ((model X).omega 0 (Fin 3) StableArity.zero_fin_three
      ![toricBasis X i, toricBasis X j, toricBasis X k])) 0) : PrimitiveScalars X) = three X i j k
  rw [DirectSum.decompose_of_mem_same (constantDegree (PrimitiveScalars X))
    (by simp only [constantDegree, ↓reduceIte, Submodule.mem_top])]
  exact model_three X i j k

/-- Metric entries and all toric basis triples determine the scalar projection
of an actual first-order CohFT at every genus, arity and insertion. -/
theorem scalar_of_native (H : MatchesNative X Ωε Zε)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    Ωε.scalarOmega Zε g S h = (model X).omega g S h := by
  apply FirstOrderTFT.scalarOmega_eq (request X).euler (presentation X).pairs
    (presentation X).weights (euler_ne X) Ωε Zε
  · have hf : Ωε.pairing.form = (model X).pairing.form := by
      apply (toricBasis X).ext
      intro i
      apply (toricBasis X).ext
      intro j
      exact (H.metric i j).trans (model_pair X i j).symm
    exact (SymmetricPerfectPairing.mk.injEq _ _ _ _ _ _).mpr hf
  · apply Module.Basis.ext_multilinear (fun _ ↦ toricBasis X)
    intro v
    have hv : (fun s ↦ toricBasis X (v s)) =
        ![toricBasis X (v 0), toricBasis X (v 1), toricBasis X (v 2)] := by
      funext s
      fin_cases s <;> rfl
    rw [hv, H.triple]
    exact (model_three X _ _ _).symm

/-- The primitive genus-two main-vertex coefficient at the indicated insertion.
Only genus-zero triples and the metric are compared with the model. -/
theorem topological_of_native (H : MatchesNative X Ωε Zε)
    (d : Direction X) (a : Index X → Coefficient) :
    (Ωε.scalarOmega Zε 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (fun _ ↦ flat a)).snd d = topological X d a := by
  rw [scalar_of_native X Ωε Zε H]
  exact FirstOrderTFT.genusTwo_oneMark (request X).euler (presentation X).pairs
    (presentation X).weights (euler_ne X) a d _

/-- The top ancestor of a class-valued CohFT uses its actual integration.
Base change of the one-point cotangent integral fixes its normalization. -/
theorem ancestor_of_native (H : MatchesNative X Ωε Zε)
    (Iε : StableCurveIntegration Cε) (Pε : PsiClasses Cε) (d : Direction X)
    (a : Index X → Coefficient)
    (hpsi : Iε.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (Pε.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4)) =
      TrivSqZeroExt.inl (1 / 1152 : Coefficient)) :
    (Iε.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (Ωε.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ flat a) *
        Pε.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4))).snd d =
      topological X d a / 1152 := by
  rw [Iε.integrate_mul_top_monomial Zε _ Pε _ _ (by decide +kernel), hpsi]
  have h := topological_of_native X Ωε Zε H d a
  change (Ωε.scalarOmega Zε 2 (Fin 1) _ (fun _ ↦ flat a) *
      TrivSqZeroExt.inl (1 / 1152 : Coefficient)).snd d = _
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero,
    Pi.smul_apply, smul_eq_mul, h, div_eq_mul_inv, one_mul, mul_comm, add_zero]

/-- The first-order truncation records each primitive class on all stable primary
insertions in the flat toric basis. This compatibility relates two class theories
before any descendant is evaluated. -/
def ExtractsPrimitive {C : StableCurveCohomology Coefficient}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (Z : ConnectedDegreeZero C) : Prop :=
  ∀ (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : Direction X)
    (a : S → Index X → Coefficient),
    Z.scalar g S h (Ω.omega g S h (generator X d) a) =
      (Ωε.scalarOmega Zε g S h (fun s ↦ flat ((request X).restrictions *ᵥ a s))).snd d

/-- From a compatible truncation, the main-vertex input to the descendant
comparison follows from the genus-zero native tensor. -/
theorem scalar_from_truncation {C : StableCurveCohomology Coefficient}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {Z : ConnectedDegreeZero C} (H : MatchesNative X Ωε Zε)
    (htrunc : ExtractsPrimitive X Ωε Zε Ω Z) (d : Direction X) (j : Index X) :
    Z.scalar 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (Ω.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
        (fun _ ↦ Pi.single j 1)) = topological X d ((request X).restrictions.col j) := by
  rw [htrunc, Matrix.mulVec_single_one]
  exact topological_of_native X Ωε Zε H d _

open PrimitiveEllipticAllPowers (toric)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- Descendant comparison from finite toric data and a primitive truncation.
The geometric inputs fix the cotangent normalization and the rational tails. -/
theorem geometric_of_native (d : Direction X) (K : RationalTailIntersection G T P)
    (Z : ConnectedDegreeZero C) (j : Index X) (H : MatchesNative X Ωε Zε)
    (htrunc : ExtractsPrimitive X Ωε Zε Ω Z)
    (hpsi : I.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
        (P.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4)) = 1 / 1152)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (hloc : ∀ k ∈ Finset.range 3, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j)
    (hzero : ∀ (s : Fin 4) a,
      Ω.ancestorInvariant P I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) 0
          (fun _ ↦ s.val) (fun _ ↦ a) =
        GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) s.val) :
    M.invariant I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
      (fun _ ↦ 4) (fun _ ↦ Pi.single j 1) = value X d j :=
  geometric X d K Z j (scalar_from_truncation X Ωε Zε H htrunc d j) hpsi hmetric hloc hzero

end AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
