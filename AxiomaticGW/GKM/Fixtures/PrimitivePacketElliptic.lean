/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPacketClassical
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticAncestor
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails
public import AxiomaticGW.GKM.PacketPrimitiveMarking

/-! # Elliptic descendants of the native primitive surface packet

The moving graph determines the cotangent ancestor. The contracted tail uses
the raised native two-point operator in the same basis. After identifying the
four elementary strata and realizing the two held admcycles relations, their
sum gives the equivariant elliptic descendant in the full requested class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity columns)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}

/-- Surface-independent geometric inputs for integrating the four elliptic strata. -/
structure EllipticRealization (Z : StrataRealization C 1 (Fin 1)) (P : PsiClasses C)
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) : Prop where
  fundamental : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stableArity)) = 1
  kappa : Z.map (StrataModule.basis (columns 0)) = P.kappa F 1 (Fin 1) stableArity 1
  cotangent : Z.map (StrataModule.basis (columns 1)) = P.psi 1 (Fin 1) stableArity 0
  loop : Z.map (StrataModule.basis (columns 2)) = N.push 0 (Fin 1) stableArity 1
  rows : ∀ i, Z.map (RelationCertificate.interpret columns (GenusOnePsi.rows i)) = 0
  volume : I.integrate 0 (Option (Option (Fin 1))) (StableArity.double_option_iff.mpr stableArity)
    1 = 1

attribute [local instance] strataRealizationModule

/-- The usual realization of marked cotangents, forgotten marks and ordered loops
gives the four elementary strata used by the packet. -/
theorem EllipticRealization.of_operations
    (A : ∀ g S, [Fintype S] → StrataRealization C g S) (P : PsiClasses C)
    (F : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (hbase : (A 1 (Fin 1)).LegPsiCompatible P stableArity)
    (hf : (A 1 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 _ stableArity)) = 1)
    (hnew : (A 1 (Option (Fin 1))).LegPsiCompatible P stableArity.option)
    (hv : (A 1 (Option (Fin 1))).map (StrataModule.basis
      (TautologicalStratum.fundamental 1 _ stableArity.option)) = 1)
    (hk : (A 1 (Fin 1)).KappaForgetfulCompatible (A 1 (Option (Fin 1))) F stableArity 1)
    (hl : GenusOnePsi.loopExpression.Compatible A S N)
    (hrows : ∀ i, (A 1 (Fin 1)).map (RelationCertificate.interpret columns
      (GenusOnePsi.rows i)) = 0)
    (hvol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    EllipticRealization (A 1 (Fin 1)) P F N := by
  refine ⟨hf, ?_, ?_, ?_, hrows, hvol⟩
  · rw [GenusOnePsi.kappa_column, (A 1 (Fin 1)).map_kappaGenerator _ F P _ 1 hk hnew hv]
    rfl
  · rw [GenusOnePsi.psi_column, (A 1 (Fin 1)).map_addLegPsi_one P _ hbase, hf, one_mul]
  · rw [GenusOnePsi.loop_column, GenusOnePsi.loopExpression.map_stratum_eq_classValue A S N hl]
    rfl

/-- The complete one-cotangent packet computation in the primitive window, including
its zero-curve main component and its native two-point attaching state. -/
theorem elliptic_descendant_one (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    (hb : curve X d ∈ X.effective.bounded (bound X)) (Z : StrataRealization C 1 (Fin 1))
    (P : PsiClasses C) (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z P F N) :
    PacketDescendant.descendant (frame X) (certified X) stableArity Z P I
      (PrimitivePacketTails.calibration X) (by decide) (curve X d) hb 1 (fun _ ↦ Pi.single j 1) =
      PrimitiveElliptic.descendant X (direction X d) j := by
  have hk := GenusOnePsi.evaluated_kappa_eq_psi Z.map H.rows
  rw [H.kappa, H.cotangent] at hk
  have hp := GenusOnePsi.evaluated_relation GenusOnePsiReplay.presentation
    GenusOnePsiReplay.accepted Z.map H.rows
  rw [H.cotangent, ← GenusOnePsi.loop_column, H.loop] at hp
  change P.psi 1 (Fin 1) stableArity 0 = (algebraMap ℚ Coefficient (1 / 24)) • _ at hp
  simp only [map_div₀, map_one, map_ofNat] at hp
  have h0 : 0 ∈ X.effective.bounded (bound X) := by
    rw [bounded_frame]
    exact Finset.mem_insert_self ..
  rw [PacketDescendant.primitive_one _ _ _ _ _ _ _ _ _ hb h0
      (PrimitiveElliptic.tail_splittings (direction X d)),
    elliptic_ancestor_one X d j Z P H.fundamental hb I N hp H.volume]
  change _ + PacketDescendant.ancestor _ _ _ _ _ _ 0 h0 0
    (fun _ ↦ PrimitivePacketTails.calibration X (0 + 1) (curve X d) (Pi.single j 1)) = _
  have hc : PrimitiveEllipticAllPowers.column X (direction X d) 0 j =
      (SemisimpleCalibration.raised X 0 (direction X d)).col j :=
    PrimitiveEllipticAllPowers.column_native X (direction X d) 0 j
  rw [PrimitivePacketTails.calibration_column, hc,
    PacketDescendant.ancestor, Pi.zero_def (ι := Fin 1) (M := fun _ ↦ ℕ),
    PsiClasses.monomial_zero, mul_one,
    EllipticPacketClassical.surfaceClass_zero_eq_classValue X F N P _ Z
      H.fundamental H.kappa H.cotangent H.loop]
  simp only [NovikovSeries.coeff_C_zero]
  rw [(EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp H.volume).1]
  rfl

end AxiomaticGW.GKM.PrimitiveNovikovWindow
