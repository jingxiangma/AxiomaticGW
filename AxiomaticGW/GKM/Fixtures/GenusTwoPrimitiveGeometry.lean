/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveHigh

/-! # Geometric inputs for the high primitive genus-two descendants

The rational tautological realization and its character-field extension are
compared before integration. Only the degree-zero surface class is identified
with the graph. The required five scalar main-vertex evaluations then follow
from the original graph certificates and rational Hodge moments.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveHigh
open EquivariantCoefficients EquivariantCalibrationReplay TensorProduct
open GenusTwoLocalizationClass (stable HodgeClasses)
open GenusTwoClassicalComparison (PacketRelations graph)
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric)
open Matrix

variable {CQ : StableCurveCohomology ℚ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} {F : SeparatingPushforward CQ IQ} {N : NonseparatingPushforward CQ IQ}
    {A : ∀ g S, [Fintype S] → StrataRealization CQ g S}
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C} {X : SurfaceTarget}
    {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}

/-- Extending the actual realized graph and integrating its cotangent powers
supplies every zero-class input to the positive-degree descendant theorem. -/
theorem classical_from_graph (PQ : PsiClasses CQ) (H : D.Natural)
    (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : GenusTwoHodgeNormalization.Normalization D N)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (hb : GenusTwoHodgeNormalization.bothRefinements.Compatible A F N)
    (hr : ∀ j, GenusTwoClassicalCubicRows.boundaryWitness.weights j ≠ 0 →
      (A 2 (Fin 1)).map (RelationCertificate.interpret GenusTwoClassicalCubicRows.columns
        (GenusTwoClassicalCubicRows.rows j)) = 0)
    (R : PacketRelations (A 2 (Fin 1)).map)
    (hu : (A 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)) = 1)
    (dvv : PointTarget.DVVRecursion PQ IQ) (ell : GenusTwoHodgeGeometricVertex.EllipticPsi PQ F N A)
    (vol : IQ.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (lift : Coefficient ⊗[ℚ] (CQ.H 2 (Fin 1)) → C.H 2 (Fin 1))
    (hclass : ∀ a, Ω.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a) =
      lift (graph (A 2 (Fin 1)).map X ((request X).restrictions *ᵥ a)))
    (hbase : ∀ (s : Fin 5) z, I.integrate 2 (Fin 1) (stable 1)
        (lift z * P.monomial 2 (Fin 1) (stable 1) (fun _ ↦ s.val)) =
          GenusTwoClassicalAncestors.pairing PQ IQ s.val z)
    (s : Fin 5) (a : Index X → Coefficient) :
    Ω.ancestorInvariant P I 2 (Fin 1) (stable 1) 0 (fun _ ↦ s.val) (fun _ ↦ a) =
      GenusTwoClassicalAncestors.value X ((request X).restrictions *ᵥ a) s.val := by
  rw [Ω.ancestorInvariant_apply, hclass, hbase]
  exact GenusTwoClassicalAncestors.integrate_graph PQ H B E S hb hr R hu dvv ell vol X _ s.val

end AxiomaticGW.GKM.GenusTwoPrimitiveHigh
