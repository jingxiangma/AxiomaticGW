/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTranslatedVertexPrecision
public import AxiomaticGW.GKM.GiventalNovikovGraphAction
public import AxiomaticGW.GKM.GiventalTranslationPolynomial

/-! # Evaluating the finite translation polynomial on a geometric vertex

Each coefficient weights an actual simultaneous forgetful pushforward.
Evaluation sends the formal kappa variables to the kappa classes on the
original vertex, while retaining the old marked cotangent monomial. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslatedVertexEvaluation
open ForgottenCotangentProducts GiventalTranslatedVertexSewing GiventalTranslationPolynomial

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
  {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
  (N : NonseparatingPushforward C I) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
  (Q : ForgetfulSquareCompatibility U F) (hK : PsiBoundaryExpansion.TailCompatible Kψ F N)
  (H : PsiBoundaryExpansion.TailForgetCompatible C)

omit [Algebra ℚ K] in
private theorem eval_polynomial {A : Type*} [CommRing A] (φ : K →+* A) (k : ℕ → A)
    (lists : List (List ℕ)) :
    MvPolynomial.eval₂Hom φ k (polynomial (MvPolynomial.X : ℕ → MvPolynomial ℕ K) lists) =
      polynomial k lists := by
  simp only [polynomial, map_list_sum, List.map_map, Function.comp_def, value, map_list_prod,
    MvPolynomial.eval₂Hom_X']
  rfl

include F N Kψ Q hK H in
/-- The layer of exactly `m` forgotten markings equals its polynomial evaluated
on the vertex. The external cotangent monomial is present in every pushforward. -/
theorem vertex_layer (d m : ℕ) (t : ℕ → K) {g : ℕ} {S : Type} [Fintype S]
    (s : StableArity g S) (p : S → ℕ) :
    vertex U P d m t g S s p =
      P.monomial g S s p * MvPolynomial.eval₂Hom (algebraMap K (C.H g S))
        (P.kappa U g S s) (layer d m (fun j ↦ MvPolynomial.C (t j)) MvPolynomial.X) := by
  simp only [vertex, weighted, layer, push_eq U F N P Kψ Q hK H, Algebra.smul_def,
    MvPolynomial.algebraMap_apply, map_mul, map_sum, map_prod, MvPolynomial.eval₂Hom_C,
    eval_polynomial]
  rw [mul_left_comm (P.monomial g S s p)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

include F N Kψ Q hK H in
/-- All translation layers up to the stable dimension evaluate to the full geometric
vertex, with the independent old-mark cotangent monomial and actual kappa classes. -/
theorem full_vertex (t : ℕ → K) {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S)
    (p : S → ℕ) :
    GiventalTranslatedVertexPrecision.fullVertex U P t g S s p =
      P.monomial g S s p * MvPolynomial.eval₂Hom (algebraMap K (C.H g S))
        (P.kappa U g S s) (vertexPolynomial (StableArity.dimension g S) t) := by
  let d := StableArity.dimension g S
  unfold GiventalTranslatedVertexPrecision.fullVertex vertexPolynomial
  rw [map_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro m _
  exact vertex_layer U F N P Kψ Q hK H d m.val t s p

section Packet
open GiventalNovikovJet GiventalNovikovEdge

variable {B A ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing A] [Algebra ℚ A]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E M : ℕ}
    {metric inverseMetric : ι → NovikovSeries D A} {R : ℕ → Matrix ι ι (NovikovSeries D A)}
    {T : ℕ → ι → NovikovSeries D A}

local instance : Algebra ℚ (Coefficients D A E) := rationalAlgebra D A E

/-- The polynomial attached to an idempotent-coloured vertex of the submitted
packet includes the metric normalization and the genus power in the graph action. -/
def packetPolynomial (metric inverseMetric : ι → NovikovSeries D A) (T : ℕ → ι → NovikovSeries D A)
    (E d g : ℕ) (i : ι) : MvPolynomial ℕ (Coefficients D A E) :=
  MvPolynomial.C (project D E (metric i) * project D E (inverseMetric i) ^ g) *
    vertexPolynomial d (fun j ↦ project D E (T j i))

/-- Every supported kappa monomial in the packet polynomial has exactly the
colour, metric and genus-weighted coefficient used by the graph engine. -/
theorem packet_coefficient (c : Certified D E M metric inverseMetric R T) (g d : ℕ) (i : ι)
    (κ : ℕ+ →₀ ℕ) (hd : GiventalGraphAction.kappaDegree κ ≤ d) :
    MvPolynomial.coeff (κ.toMultiset.map (·.val)).toFinsupp
      (packetPolynomial metric inverseMetric T E d g i) =
        (GiventalNovikovGraphAction.factors c).vertex i g κ := by
  rw [packetPolynomial, MvPolynomial.coeff_C_mul,
    coeff_vertexPolynomial_of_le (fun n j ↦ project D E (T n j)) i κ d hd]
  rfl

variable {C' : StableCurveCohomology (Coefficients D A E)} {I' : StableCurveIntegration C'}
    (U' : ForgetfulPushforward C' I') (F' : SeparatingPushforward C' I')
    (N' : NonseparatingPushforward C' I') (P' : PsiClasses C') (K' : PsiForgetFormula P')
    (Q' : ForgetfulSquareCompatibility U' F') (hK' : PsiBoundaryExpansion.TailCompatible K' F' N')
    (H' : PsiBoundaryExpansion.TailForgetCompatible C')

omit [DecidableEq B] [Fintype ι] [DecidableEq ι] in
include F' N' K' Q' hK' H' in
/-- Evaluation of the same packet polynomial gives its full geometric coloured
vertex with all old marked cotangent powers. Curve classes multiply in the
finite-energy coefficient ring before extraction. -/
theorem packet_evaluation (metric inverseMetric : ι → NovikovSeries D A)
    (T : ℕ → ι → NovikovSeries D A)
    (i : ι) {g : ℕ} {S : Type} [Fintype S] (s : StableArity g S) (p : S → ℕ) :
    P'.monomial g S s p * MvPolynomial.eval₂Hom
      (algebraMap (Coefficients D A E) (C'.H g S)) (P'.kappa U' g S s)
      (packetPolynomial metric inverseMetric T E (StableArity.dimension g S) g i) =
      (project D E (metric i) * project D E (inverseMetric i) ^ g) •
        GiventalTranslatedVertexPrecision.fullVertex U' P' (fun j ↦ project D E (T j i))
          g S s p := by
  rw [packetPolynomial, map_mul, MvPolynomial.eval₂Hom_C, Algebra.smul_def,
    full_vertex U' F' N' P' K' Q' hK' H']
  ring

end Packet

end AxiomaticGW.GKM.GiventalTranslatedVertexEvaluation
