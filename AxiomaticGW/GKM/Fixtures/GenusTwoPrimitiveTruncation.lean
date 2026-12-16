/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuarticTFT
public import AxiomaticGW.GW.PrimitiveTopologicalPart

/-! # Primitive genus-two scalar extraction from curve-resolved GW theory

Each native primitive class has exactly the two separating splittings that give
the square-zero product. The metric and the classical and primitive three-point
tensors therefore suffice for the GW scalar at the positive main vertex. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveQuartic

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (Z : ConnectedDegreeZero C)

/-- Finite localization inputs for the curve-resolved GW theory itself. The
three-point entries record class zero and every primitive curve separately. -/
structure MatchesCurveResolved : Prop where
  metric : ∀ i j, Ω.pairing.form (Pi.single i 1) (Pi.single j 1) = (tables X).metric i j
  triple : ∀ a : Fin 3 → Index X,
    Ω.primitiveScalar Z (Pi.basisFun Coefficient (Index X)) (generator X)
      0 (Fin 3) StableArity.zero_fin_three a = three X (a 0) (a 1) (a 2)

/-- The native inverse metric and the three-point tensor determine every
correlator of a square-zero scalar sewing system. This statement also applies
to equivariant data over the localized field without a state-space grading. -/
theorem correlator_eq_model_of_three
    (F : BasisSewing
      ((algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (tables X).inverseMetric))
    (hthree : ∀ v : Fin 3 → Index X, F.correlator 0 (Fin 3) StableArity.zero_fin_three v =
      three X (v 0) (v 1) (v 2))
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → Index X) :
    F.correlator g S h a = (model X).omega g S h (toricBasis X ∘ a) := by
  let κ := (algebraMap Coefficient (PrimitiveScalars X)).mapMatrix (m := Index X)
  let T := (model X).toTopologicalCohFT
  have ht : T.pairing.form.toMatrix (toricBasis X) * κ (tables X).inverseMetric = 1 := by
    have hm : T.pairing.form.toMatrix (toricBasis X) = κ (tables X).metric := by
      apply Matrix.ext
      intro i j
      rw [LinearMap.BilinForm.toMatrix_apply]
      exact model_pair X i j
    rw [hm, ← map_mul, (accepted X).metric_mul_inverse, map_one]
  let U := T.basisSewing (toricBasis X) (κ (tables X).inverseMetric) ht
  apply BasisSewing.eq_of_three F U _ g S h a
  intro v
  change F.correlator 0 (Fin 3) _ v = (model X).omega 0 (Fin 3) _ (toricBasis X ∘ v)
  have hv : toricBasis X ∘ v = ![toricBasis X (v 0), toricBasis X (v 1), toricBasis X (v 2)] := by
    funext i
    fin_cases i <;> rfl
  rw [hthree, hv, model_three]

/-- On every stable family of toric basis markings, degree-zero and primitive
GW scalars are exactly the corresponding coefficients of the explicit model. -/
theorem primitiveScalar_eq_model (H : MatchesCurveResolved X Ω Z)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → Index X) :
    Ω.primitiveScalar Z (Pi.basisFun Coefficient (Index X)) (generator X) g S h a =
      (model X).omega g S h (toricBasis X ∘ a) := by
  let b := Pi.basisFun Coefficient (Index X)
  let w := (tables X).inverseMetric
  have hw : Ω.pairing.form.toMatrix b * w = 1 := by
    have hm : Ω.pairing.form.toMatrix b = (tables X).metric := by
      ext i j
      simpa only [LinearMap.BilinForm.toMatrix_apply, b, Pi.basisFun_apply] using H.metric i j
    rw [hm]
    exact (accepted X).metric_mul_inverse
  have hn (d : Direction X) : generator X d ≠ 0 := by
    intro he
    have hdiag := congrFun he d
    simp only [generator, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hdiag
  have hs (d : Direction X) : X.effective.splittings (generator X d) =
      {(0, generator X d), (generator X d, 0)} := by
    rw [← X.splittings_eq]
    exact OrdinarySmallQuantumGenerators.ordered_splittings X d
  let F := Ω.primitiveSewing Z b w hw (generator X) hn hs
  exact correlator_eq_model_of_three X F H.triple g S h a

/-- Base-ring multilinearity extends the primitive square-zero comparison to
arbitrary toric states in every stable genus and arity. -/
theorem model_extracts_primitive (H : MatchesCurveResolved X Ω Z) :
    ExtractsPrimitive X (model X) (constantStableCurveCohomology.connectedDegreeZero
      (PrimitiveScalars X)) Ω Z := by
  intro g S _ h d a
  let L : (Index X → Coefficient) →ₗ[Coefficient] (Index X → PrimitiveScalars X) :=
    (LinearMap.piMap fun _ : Index X ↦ Algebra.linearMap Coefficient (PrimitiveScalars X)).comp
      (request X).restrictions.mulVecLin
  have hL (v : Index X → Coefficient) :
      L v = FirstOrderFixedPoints.flat ((request X).restrictions *ᵥ v) := rfl
  let π : PrimitiveScalars X →ₗ[Coefficient] Coefficient :=
    (LinearMap.proj d).comp (TrivSqZeroExt.sndHom Coefficient (Direction X → Coefficient))
  let T := (model X).toTopologicalCohFT
  have he : Ω.scalarOmega Z g S h (generator X d) =
      π.compMultilinearMap
        (((T.omega g S h).restrictScalars Coefficient).compLinearMap (fun _ ↦ L)) := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro v
    have hb := congrArg (fun f : PrimitiveScalars X ↦ f.snd d)
      (primitiveScalar_eq_model X Ω Z H g S h v)
    change Ω.scalarOmega Z g S h (generator X d) (fun s ↦ Pi.basisFun Coefficient (Index X) (v s)) =
      ((model X).omega g S h (fun s ↦ L (Pi.basisFun Coefficient (Index X) (v s)))).snd d
    simpa only [hL, Pi.basisFun_apply, Matrix.mulVec_single_one, GromovWittenTheory.primitiveScalar,
      GromovWittenTheory.basisScalar, TrivSqZeroExt.snd_mk, Function.comp_def, toricBasis_apply]
      using hb
  have hc := congrArg (fun f ↦ f a) he
  change Z.scalar g S h (Ω.omega g S h (generator X d) a) = ((model X).omega g S h
      (fun s ↦ FirstOrderFixedPoints.flat ((request X).restrictions *ᵥ a s))).snd d at hc
  change _ = (↑((DirectSum.decompose (constantDegree (PrimitiveScalars X))
    ((model X).omega g S h _)) 0) : PrimitiveScalars X).snd d
  rw [DirectSum.decompose_of_mem_same (constantDegree (PrimitiveScalars X))
    (by simp only [constantDegree, ↓reduceIte, Submodule.mem_top])]
  exact hc

/-- The positive main-vertex scalar for the actual curve-resolved GW class
follows from its finite native metric and three-point tensors. -/
theorem scalar_from_curve_resolved (H : MatchesCurveResolved X Ω Z) (d : Direction X)
    (j : Index X) :
    Z.scalar 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (Ω.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
        (fun _ ↦ Pi.single j 1)) = topological X d ((request X).restrictions.col j) :=
  scalar_from_truncation X (model X) (constantStableCurveCohomology.connectedDegreeZero
    (PrimitiveScalars X)) (model_matches X) (model_extracts_primitive X Ω Z H) d j

/-- Applying the measured metric on basis vectors determines every calibration
pairing with one toric basis insertion. -/
theorem MatchesCurveResolved.pair_apply (H : MatchesCurveResolved X Ω Z) (i : Index X)
    (a : Index X → Coefficient) :
    Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i := by
  have he : Ω.pairing.form (Pi.single i 1) =
      (LinearMap.proj i).comp (tables X).metric.mulVecLin := by
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro j
    simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using H.metric i j
  exact congrArg (fun f ↦ f a) he

open PrimitiveEllipticAllPowers (toric)

variable {I : StableCurveIntegration C} {P : PsiClasses C} {M : StableMapDescendants Ω}
    {U : UnstableDescendantConventions M I} {G : StableMapIntersection U}
    {T : StableMapStabilization G}

/-- The fourth descendant for a curve-resolved theory with the measured
genus-zero data and the indicated rational-tail and curve-integration inputs. -/
theorem geometric_from_curve_resolved (d : Direction X) (K : RationalTailIntersection G T P)
    (H : MatchesCurveResolved X Ω Z) (j : Index X)
    (hpsi : I.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
        (P.monomial 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (fun _ ↦ 4)) = 1 / 1152)
    (hloc : ∀ k ∈ Finset.range 3, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single j 1] = toric X d k i j)
    (hzero : ∀ (s : Fin 4) a,
      Ω.ancestorInvariant P I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) 0
          (fun _ ↦ s.val) (fun _ ↦ a) =
        GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) s.val) :
    M.invariant I 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) (generator X d)
      (fun _ ↦ 4) (fun _ ↦ Pi.single j 1) = value X d j :=
  geometric X d K Z j (scalar_from_curve_resolved X Ω Z H d j) hpsi
    (H.pair_apply X Ω Z) hloc hzero

end AxiomaticGW.GKM.GenusTwoPrimitiveQuartic
