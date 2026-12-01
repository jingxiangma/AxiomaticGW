/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalHodgeFactors
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadratic
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuartic

/-! # The full one-marked genus-two classical toric graph comparison

The fixed-point TFT and the four positive graph degrees use their original
degree-specific frames. All five components are compared with the 45 ordered
native Hodge entries before summing fixed points. Curve degrees above four
vanish in every graded realization.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalComparison
open EquivariantCoefficients EquivariantCalibrationReplay TensorProduct
open AdmcyclesHodgeStrataNormalization (rawComponent)
open EllipticClassicalDiagonal (diagonal tangent tangent_frame tangent_ne_zero)
open GenusTwoClassicalDivisor (coefficients)
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass RelationCertificate
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- Only original PPZ rows with nonzero coefficients in the respective graph
comparison witnesses are required. -/
structure PacketRelations : Prop where
  cubic : ∀ j, GenusTwoClassicalCubicRows.cubicWitness.weights j ≠ 0 →
    ev (interpret GenusTwoClassicalCubicRows.columns (GenusTwoClassicalCubicRows.rows j)) = 0
  quartic : ∀ j, GenusTwoClassicalQuarticRows.hodgeWitness.weights j ≠ 0 ∨
      GenusTwoClassicalQuarticRows.mixedWitness.weights j ≠ 0 →
    ev (interpret GenusTwoClassicalQuarticRows.columns (GenusTwoClassicalQuarticRows.rows j)) = 0

variable (X : SurfaceTarget) (i : Index X) (a : Index X → Coefficient)

/-- The bare TFT and each of the four original marked graph polynomials. -/
def component : Fin 5 → Coefficient ⊗[ℚ] V :=
  ![GenusTwoClassicalDivisor.vertex X 2 i (a i) ⊗ₜ[ℚ] ev (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)),
    GenusTwoClassicalDivisor.graph X ev (diagonal X) a i,
    GenusTwoClassicalQuadratic.graph X i ev a,
    GenusTwoClassicalCubic.graph X i ev a,
    GenusTwoClassicalQuartic.graph X i ev a]

/-- Nine ordered Chern entries for each curve codimension in the native archive. -/
def sourceComponent (d : Fin 5) : Coefficient ⊗[ℚ] V :=
  ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ] ev (rawComponent r s d)

private theorem euler_entry : coefficients X i 0 0 = (request X).euler i := by
  cases X
  · exact (HodgeDegreeZeroFullCoefficientReplay.Plane.coefficients_zero_zero i).trans
      (HodgeDegreeZeroCoefficientReplay.Plane.coefficient00_eq_requestEuler i)
  · exact (HodgeDegreeZeroFullCoefficientReplay.OneBlowup.coefficients_zero_zero i).trans
      (HodgeDegreeZeroCoefficientReplay.OneBlowup.coefficient00_eq_requestEuler i)
  · exact (HodgeDegreeZeroFullCoefficientReplay.TwoBlowups.coefficients_zero_zero i).trans
      (HodgeDegreeZeroCoefficientReplay.TwoBlowups.coefficient00_eq_requestEuler i)

private theorem tft_vertex :
    GenusTwoClassicalDivisor.vertex X 2 i (a i) = a i * (request X).euler i := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  unfold GenusTwoClassicalDivisor.vertex
  field_simp

/-- Every curve degree agrees separately, for an arbitrary primary state. -/
theorem component_eq_source (E : PacketRelations ev) (d : Fin 5) :
    component ev X i a d = sourceComponent ev X i a d := by
  fin_cases d
  · change GenusTwoClassicalDivisor.vertex X 2 i (a i) ⊗ₜ[ℚ] _ = sourceComponent ev X i a 0
    simp only [sourceComponent, AdmcyclesHodgeStrataNormalization.rawComponent_degree_zero,
      tft_vertex, Fin.sum_univ_three]
    have h₁ : (1 : Fin 3) ≠ 0 := by decide
    have h₂ : (2 : Fin 3) ≠ 0 := by decide
    simp [h₁, h₂, euler_entry]
  · exact GenusTwoClassicalDivisor.graph_eq_archive X ev a i
  · exact GenusTwoClassicalQuadratic.graph_eq_archive X i ev a
  · exact GenusTwoClassicalCubic.graph_eq_archive X i ev a E.cubic
  · exact GenusTwoClassicalQuartic.graph_eq_archive X i ev a E.quartic

/-- The total one-marked graph after adding fixed points and curve codimensions. -/
def graph (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ i, ∑ d, component ev X i a d

/-- All nine ordered tangent coefficients at each projector, with every graded raw
strata component retained. -/
def archive (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ i, ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ] ev (∑ d, rawComponent r s d)

theorem graph_eq_archive (E : PacketRelations ev) (a : Index X → Coefficient) :
    graph ev X a = archive ev X a := by
  simp only [graph, archive, component_eq_source ev X _ _ E, sourceComponent, map_sum,
    TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]

/-- Both original relation families embedded in the same free strata module. -/
def originalRelations : Submodule ℚ (StrataModule 2 (Fin 1)) :=
  relationSpan GenusTwoClassicalCubicRows.columns GenusTwoClassicalCubicRows.rows ⊔
    relationSpan GenusTwoClassicalQuarticRows.columns GenusTwoClassicalQuarticRows.rows

/-- The concrete quotient satisfies each row on the two witness supports. -/
theorem quotient_relations : PacketRelations (StrataModule.quotientMk originalRelations) := by
  constructor
  · intro j _
    apply StrataModule.quotientMk_eq_zero
    apply (show relationSpan GenusTwoClassicalCubicRows.columns _ ≤ originalRelations
      from le_sup_left)
    exact Submodule.subset_span ⟨j, rfl⟩
  · intro j _
    apply StrataModule.quotientMk_eq_zero
    apply (show relationSpan GenusTwoClassicalQuarticRows.columns _ ≤ originalRelations
      from le_sup_right)
    exact Submodule.subset_span ⟨j, rfl⟩

/-- The full graph comparison in the concrete quotient, without any cohomological inputs. -/
theorem quotient (a : Index X → Coefficient) :
    let π := StrataModule.quotientMk originalRelations
    graph π X a = archive π X a := graph_eq_archive _ X quotient_relations a

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The finite graph with an arbitrary primary insertion equals the sum over fixed points
of the products of their two normalized tangent Hodge factors. The geometric inputs
identify the unit and the first two Hodge classes and realize the original rows.
The coefficient transport is the identity on both torus characters. -/
theorem graph_eq_tangent (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : GenusTwoHodgeNormalization.Normalization D N)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A) (H : D.Natural)
    (hb : GenusTwoHodgeNormalization.bothRefinements.Compatible A F N)
    (hr : ∀ j, GenusTwoClassicalCubicRows.boundaryWitness.weights j ≠ 0 →
      (A 2 (Fin 1)).map
        (interpret GenusTwoClassicalCubicRows.columns (GenusTwoClassicalCubicRows.rows j)) = 0)
    (R : PacketRelations (A 2 (Fin 1)).map)
    (hu : (A 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)) = 1)
    (a : Index X → Coefficient) :
    graph (A 2 (Fin 1)).map X a = ∑ j, mapFactors (RingHom.id Coefficient)
      (weightedFactors D (a j) (tangent X j 0) (tangent X j 1)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [weightedFactors_eq D H (GenusTwoHodgeNormalizedPacket.square B E S) _ _ _
    (tangent_ne_zero X j 0) (tangent_ne_zero X j 1)]
  simp only [map_add, mapFactors_tmul, RingHom.id_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  change GenusTwoClassicalDivisor.vertex X 2 j (a j) ⊗ₜ[ℚ] _ +
    (GenusTwoClassicalDivisor.graph X _ (diagonal X) a j +
      GenusTwoClassicalQuadratic.graph X j _ a + GenusTwoClassicalCubic.graph X j _ a +
      GenusTwoClassicalQuartic.graph X j _ a) = _
  rw [tft_vertex, hu, GenusTwoClassicalDivisor.graph_diagonal, ← B.first,
    GenusTwoClassicalQuadratic.realized X j S a,
    GenusTwoClassicalCubic.graph_tangent X j _ a R.cubic,
    GenusTwoClassicalCubic.realized_hodge B E hb hr,
    GenusTwoClassicalQuartic.graph_zero X j _ a R.quartic,
    (tangent_frame X j).1, (tangent_frame X j).2, ← mul_assoc (a j)]
  abel

end
end AxiomaticGW.GKM.GenusTwoClassicalComparison
