/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction

/-! # The classical one-point input to the primitive cubic action

One identification of the curve-zero graph supplies the attached primary and
the cotangent moments of every fixed projector. The rational curve geometry
is shared with the two-marked vertex. The surface theory needs no grading.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicSingleSource

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (HodgeClasses stable hodgeFactor)
open GenusTwoClassicalComparison (graph PacketRelations graph_eq_tangent mapFactors weightedFactors)
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicAction (vertex restrictions_projector)
open EllipticClassicalDiagonal (tangent)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)

/-- The rational Hodge and tautological inputs, with one linear family of
class identifications at curve zero in the original surface basis. -/
structure Geometry where
  /-- Stable-curve classes over the rationals. -/
  curves : StableCurveCohomology ℚ
  /-- Rational cotangent lines. -/
  psi : PsiClasses curves
  /-- Proper integration of rational classes. -/
  integration : StableCurveIntegration curves
  /-- The two genus-two Hodge classes. -/
  hodge : HodgeClasses curves
  /-- The curve geometry used by both genus-two source vertices. -/
  rational : GenusTwoClassicalPairGeometry.CurveGeometry psi integration hodge
  /-- Realization of the two refinements of the elliptic boundary. -/
  refinements : GenusTwoHodgeNormalization.bothRefinements.Compatible
    rational.strata rational.separating rational.loop
  /-- The rows used to realize the cubic Hodge product on the boundary. -/
  boundary : ∀ j, GenusTwoClassicalCubicRows.boundaryWitness.weights j ≠ 0 →
    (rational.strata 2 (Fin 1)).map (RelationCertificate.interpret
      GenusTwoClassicalCubicRows.columns (GenusTwoClassicalCubicRows.rows j)) = 0
  /-- The cubic and quartic graph witnesses vanish in rational cohomology. -/
  hZ : PacketRelations (rational.strata 2 (Fin 1)).map
  /-- The fundamental stratum represents the unit. -/
  fundamental : (rational.strata 2 (Fin 1)).map (StrataModule.basis
    (TautologicalStratum.fundamental 2 (Fin 1) (stable 1))) = 1
  /-- The one-point coefficient extension preserves ψ and the trace. -/
  L : GenusTwoCotangentBaseChange.Comparison psi integration P I
  /-- Only the zero curve is identified with the one-point tangent graph. -/
  degreeZero : ∀ a, F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a) =
    L.lift (graph (rational.strata 2 (Fin 1)).map X ((request X).restrictions *ᵥ a))

namespace Geometry

variable {X F P I} (R : Geometry X F P I)

/-- Rational realization of the one-marked graph used for the cubic action. -/
abbrev Z : StrataRealization R.curves 2 (Fin 1) := R.rational.strata 2 (Fin 1)

include R in
/-- Every one-point zero-curve moment is determined on arbitrary flat states. -/
theorem moment (a : Index X → Coefficient) (k : ℕ) :
    I.integrate 2 _ (stable 1) (P.psi 2 _ (stable 1) 0 ^ k *
      F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a)) =
        GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) k := by
  have hp : P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ k) = P.psi 2 _ (stable 1) 0 ^ k := by
    rw [PsiClasses.monomial, Fin.prod_univ_one]
  rw [R.degreeZero, mul_comm, ← hp, R.L.pairing_eq]
  exact GenusTwoClassicalAncestors.integrate_graph R.psi R.rational.natural
    R.rational.picard R.rational.normalization R.rational.second R.refinements R.boundary
    R.hZ R.fundamental R.rational.dvv R.rational.elliptic R.rational.volume X _ k

include R in
/-- The single-vertex moments for the inverse leg, in the fixed projector basis. -/
theorem single (i : Index X) (k : Fin 4) :
    I.integrate 2 _ (stable 1) (P.psi 2 _ (stable 1) 0 ^ (k.val + 1) *
      vertex X F i (stable 1)) = PrimitiveCubicSmooth.single X i (k.val + 1) := by
  rw [vertex, R.moment, restrictions_projector]
  simp only [GenusTwoClassicalAncestors.value, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (PrimitiveCubicSmooth.single_eq X i ⟨k.val + 1, by omega⟩).symm

private theorem projector_sum {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {CQ : StableCurveCohomology ℚ} (D : HodgeClasses CQ) (χ : ι → Fin 2 → K)
    (φ : K →+* Coefficient) (i : ι) :
    (∑ j, mapFactors φ (weightedFactors D ((Pi.single i 1 : ι → K) j) (χ j 0) (χ j 1))) =
      mapFactors φ (hodgeFactor D 1 (χ i 1) * hodgeFactor D 1 (χ i 0)) := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, weightedFactors, ← Algebra.TensorProduct.one_def,
      one_mul, mul_comm]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, weightedFactors, TensorProduct.zero_tmul,
      zero_mul, zero_mul, map_zero]
  exact fun hi ↦ False.elim (hi (Finset.mem_univ i))

/-- The one-point class at a projector equals the two normalized tangent Hodge
factors in the same order as the two-point fixed-point formula. The identity
field map transports the factors to the coefficient module of the graph. -/
theorem vertex_eq (i : Index X) :
    vertex X F i (stable 1) = R.L.lift (mapFactors (RingHom.id Coefficient)
      (hodgeFactor R.hodge 1 (tangent X i 1) * hodgeFactor R.hodge 1 (tangent X i 0))) := by
  rw [vertex, R.degreeZero, restrictions_projector,
    graph_eq_tangent X R.rational.picard R.rational.normalization R.rational.second
      R.rational.natural R.refinements R.boundary R.hZ R.fundamental]
  exact congrArg R.L.lift (projector_sum R.hodge (tangent X) (RingHom.id Coefficient) i)

end Geometry
end AxiomaticGW.GKM.PrimitiveCubicSingleSource
