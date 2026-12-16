#!/usr/bin/env python3
"""Replay a reconstructed second-order surface calibration and optional elliptic pair offline."""

import argparse
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import require
import gkm_blowup_primitive_binding as binding
import gkm_elliptic_pair_replay as pair
import gkm_novikov_action as exchange
from gkm_packet_descendant import select, verify_stage
import gkm_primitive_quadratic as quadratic
from gkm_semisimple_action import decode, sha


IMPORTS = """import AxiomaticGW.GKM.CurveClassWindowCongr
import AxiomaticGW.GKM.Fixtures.PrimitiveCohFTWindow
import AxiomaticGW.GKM.Fixtures.PrimitiveSmallSplits
import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticCoefficients
import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticDescendantClass
import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTransport
"""

AUDITS = (*binding.AUDITED, "native_loop_two", "native_resolvent", "native_classical", "native_pair",
          "native_pair_operations", "native_pair_class", "native_pair_class_integral",
          "native_flat_tensor", "native_unit_normalization",
          "native_unit_le_two", "native_window", "native_separating",
          "native_elliptic_tail", "native_five_point", "native_separating_le_two", "native_handle")


CONSEQUENCES = """
open scoped Matrix
open _root_.AxiomaticGW.GKM.PrimitiveNovikovWindow (curve curve_mem direction count)
open _root_.AxiomaticGW.GKM.BlowupQuantumIdempotents (Index)
open _root_.AxiomaticGW.GKM.EllipticPairStabilization (stable)

/-- The submitted entries satisfy the normalized resolvent recurrence in every
retained primitive direction, with the classical term at the input column. -/
theorem native_resolvent (d : Fin (count X)) (i j : Index X) (h : i ≠ j) :
    SemisimpleCalibration.gap X (direction X d) i j *
      (R 2 i j (curve X d) - R 1 i j (curve X d) * EllipticClassicalDiagonal.diagonal X j) =
    R 1 i j (curve X d) := by
  rw [native_loop_two i j _ (curve_mem X d), native_loop_one i j _ (curve_mem X d),
    PrimitiveNovikovWindow.quadraticSeries, PrimitiveNovikovWindow.seriesLoop,
    PrimitiveBlowupPacket.representative_curve, PrimitiveBlowupPacket.representative_curve,
    PrimitiveElliptic.linear_coefficient, Pi.zero_apply]
  exact PrimitiveQuadraticTransport.recurrence X (direction X d) i j h

/-- The imported surface action at zero curve is the full Bernoulli graph
at every stable arity of dimension at most two. -/
theorem native_classical (g : ℕ) (st : StableArity g S) (hd : StableArity.dimension g S ≤ 2)
    (Z : StrataRealization C g S) (a : S → Index X → Series) :
    surfaceClassExpression 0 member0 g st hd Z a =
      GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X (StableArity.dimension g S)) g Z
        (fun s ↦ (EquivariantCalibrationReplay.request X).restrictions *ᵥ fun j ↦ a s j 0) := by
  rw [native_surfaceClass]
  exact PrimitiveNovikovWindow.surfaceClass_zero_eq_bernoulli_two X st hd Z a

/-- The submitted class tensor on flat states is the native tensor for every
stable dimension covered by this packet, before any test or integration. -/
theorem native_flat_tensor (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    (g : ℕ) (st : StableArity g S) (hd : StableArity.dimension g S ≤ 2)
    (Z : StrataRealization C g S) :
    frameCertified.flatTensor certified b hb g Z = PrimitiveNovikovWindow.quadraticTensor X b hb g Z := by
  apply MultilinearMap.ext
  intro a
  rw [PrimitiveNovikovWindow.quadraticTensor, GiventalNovikovFrame.Certified.flatTensor_apply,
    GiventalNovikovFrame.Certified.flatTensor_apply]
  exact native_surfaceClass b hb g st hd Z _

open _root_.AxiomaticGW.GKM.GiventalNovikovJet (split_bounded)
open _root_.AxiomaticGW.StableArity (zero_option_fin_two)

/-- Insert the specified unit on the three-point curve. The submitted
pairing is concentrated at the zero curve. -/
theorem native_unit_normalization (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (TautologicalStratum.fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → Index X → Coefficient) :
    frameCertified.flatTensor certified b hb 0 V
        (fun | none => Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1 | some i => a i) =
      if b = 0 then algebraMap Coefficient (C.H 0 (Option (Fin 2)))
        ((EquivariantCalibrationReplay.accepted X).flatPairing.form (a 0) (a 1)) else 0 := by
  rw [native_flat_tensor b hb 0 zero_option_fin_two (by decide) V]
  by_cases h : b = 0
  · rw [if_pos h]
    subst b
    exact (PrimitiveNovikovWindow.frame X).flatTensor_normalization_zero
      (PrimitiveNovikovWindow.certified_two X) (EquivariantCalibrationReplay.accepted X).flatPairing
      (PrimitiveNovikovWindow.surfaceMetric_flat X) _ (PrimitiveNovikovWindow.surfaceUnit_flat X)
      hb V hv a
  · rw [if_neg h]
    exact (PrimitiveNovikovWindow.frame X).flatTensor_normalization_nonzero
      (PrimitiveNovikovWindow.certified_two X) (EquivariantCalibrationReplay.accepted X).flatPairing
      (PrimitiveNovikovWindow.surfaceMetric_flat X) _ (PrimitiveNovikovWindow.surfaceUnit_flat X)
      b hb h V hv a

/-- Adding the unit in the submitted basis gives the forgetful pullback
of the tensor at the same curve, before testing against any descendant. -/
theorem native_unit_le_two (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    {g : ℕ} {Z : ∀ j V, [Fintype V] → StrataRealization C j V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (s : StableArity g S) (hd : StableArity.dimension g (Option S) ≤ 2)
    (a : S → Index X → Coefficient) :
    frameCertified.flatTensor certified b hb g (Z g (Option S))
        (fun | none => Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1 | some i => a i) =
      C.forget g S s (frameCertified.flatTensor certified b hb g (Z g S) a) := by
  have small := (StableArity.dimension_option s).symm.trans_le hd
  rw [native_flat_tensor b hb g s.option hd (Z g (Option S)),
      native_flat_tensor b hb g s (by omega) (Z g S)]
  exact PrimitiveNovikovWindow.quadraticTensor_unit_of_dimension_le_two X b hb G H s hd a

/-- All six coefficientwise CohFT laws use the same submitted tensor,
metric and unit on the stated energy and dimension window. -/
theorem native_window {Z : ∀ j V, [Fintype V] → StrataRealization C j V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (K : PrimitiveNovikovWindow.HandleGeometry G) :
    CurveClassWindow.Laws (D := D) (E := PrimitiveNovikovWindow.bound X) (C := C) 2
      (EquivariantCalibrationReplay.accepted X).flatPairing
      (Pi.single (EquivariantCalibrationReplay.request X).unitIndex 1)
      (fun g S _ _ b hb ↦ frameCertified.flatTensor certified b hb g (Z g S)) := by
  apply (PrimitiveNovikovWindow.quadraticTensor_laws X G H K).congr
  intro g S _ s b hb hd
  exact (native_flat_tensor b hb g s hd (Z g S)).symm

/-- Separating gluing of the submitted four-point tensor in the accepted surface
pairing. Both source factors use the submitted packet at the corresponding classes. -/
theorem native_separating (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    (Z : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental 0 _ (StableArity.separating
      zero_option_fin_two zero_option_fin_two))) = 1)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (TautologicalStratum.fundamental 0 _ zero_option_fin_two)) = 1) :
    (∑ s : ↥(D.splittings b), (EquivariantCalibrationReplay.accepted X).flatPairing.pairContractTarget
      (frameCertified.flatTensor certified s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (frameCertified.flatTensor certified s.val.2 (split_bounded hb s.val s.property).2 0 V)) =
    (C.separating 0 0 (Fin 2) (Fin 2) zero_option_fin_two
      zero_option_fin_two).toLinearMap.compMultilinearMap (frameCertified.flatTensor certified b hb 0 Z) := by
  have h3 (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq 0 zero_option_fin_two (by decide) V
  rw [native_flat_tensor b hb 0 (StableArity.separating zero_option_fin_two zero_option_fin_two)
    (by decide) Z]
  simp only [h3]
  exact PrimitiveNovikovWindow.quadraticTensor_fourPoint X b hb Z hz V hv

open _root_.AxiomaticGW.GKM.GiventalEllipticTwoFrame (handleStable)
open _root_.AxiomaticGW.GKM.GiventalFivePointLabels (Marks main)

/-- The submitted tensor at the elliptic separating boundary uses the same
curve window and flat pairing on the two component tensors. -/
theorem native_elliptic_tail (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : GiventalEllipticTailGeometry.Operations G) :
    (∑ s : ↥(D.splittings b), (EquivariantCalibrationReplay.accepted X).flatPairing.pairContractTarget
      (frameCertified.flatTensor certified s.val.1 (split_bounded hb s.val s.property).1 1
        G.ellipticComponent)
      (frameCertified.flatTensor certified s.val.2 (split_bounded hb s.val s.property).2 0
        G.rationalComponent)) =
    (C.separating 1 0 (Fin 0) (Fin 2) handleStable zero_option_fin_two).toLinearMap.compMultilinearMap
      (frameCertified.flatTensor certified b hb 1 G.ellipticSplit) := by
  have h1 (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq 1 handleStable (by decide) G.ellipticComponent
  have h3 (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq 0 zero_option_fin_two (by decide) G.rationalComponent
  rw [native_flat_tensor b hb 1 (handleStable.separating zero_option_fin_two)
    (by decide) G.ellipticSplit]
  simp only [h1, h3]
  exact PrimitiveNovikovWindow.quadraticTensor_ellipticTail X b hb G H

/-- The analogous five-point identity keeps the three old labels distinct
from the new node on the four-point factor. -/
theorem native_five_point (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))} (G : GiventalFivePointGeometry.Geometry Z V U) :
    (∑ s : ↥(D.splittings b), (EquivariantCalibrationReplay.accepted X).flatPairing.pairContractTarget
      (frameCertified.flatTensor certified s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (frameCertified.flatTensor certified s.val.2 (split_bounded hb s.val s.property).2 0 U)) =
    (C.separating 0 0 (Fin 3) (Fin 2) main zero_option_fin_two).toLinearMap.compMultilinearMap
      (frameCertified.flatTensor certified b hb 0 Z) := by
  have h4 (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq 0 main (by decide) V
  have h3 (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq 0 zero_option_fin_two (by decide) U
  rw [native_flat_tensor b hb 0 (main.separating zero_option_fin_two) (by decide) Z]
  simp only [h4, h3]
  exact PrimitiveNovikovWindow.quadraticTensor_fivePoint X b hb G

/-- Separating gluing on arbitrary finite marking sets through dimension two,
including both orders of each boundary. -/
theorem native_separating_le_two (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    {l r : ℕ} {U : Type} [Fintype U]
    {Z : ∀ g V, [Fintype V] → StrataRealization C g V} (G : GiventalSmallSplits.Geometry Z)
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2) :
    (∑ q : ↥(D.splittings b), (EquivariantCalibrationReplay.accepted X).flatPairing.pairContractTarget
      (frameCertified.flatTensor certified q.val.1 (split_bounded hb q.val q.property).1 l
        (Z l (Option S)))
      (frameCertified.flatTensor certified q.val.2 (split_bounded hb q.val q.property).2 r
        (Z r (Option U)))) =
    (C.separating l r S U s t).toLinearMap.compMultilinearMap
      (frameCertified.flatTensor certified b hb (l + r) (Z (l + r) (S ⊕ U))) := by
  have small := (StableArity.dimension_separating s t).trans_le hd
  have left (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq l s (by omega) (Z l (Option S))
  have right (q : X.Curve) (hq : q ∈ D.bounded (PrimitiveNovikovWindow.bound X)) :=
    native_flat_tensor q hq r t (by omega) (Z r (Option U))
  rw [native_flat_tensor b hb (l + r) (s.separating t) hd (Z (l + r) (S ⊕ U))]
  simp only [left, right]
  exact PrimitiveNovikovWindow.quadraticTensor_separating_of_dimension_le_two X b hb G s t hd

/-- Gluing the two branches of the handle in the submitted basis preserves
the requested curve class, with no curve splitting at this node. -/
theorem native_handle [DecidableEq S] (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : GiventalEllipticDivisorShapes.HandleDivisorRealization U F N P Z s)
    (n : ℕ) (e : GiventalEllipticSelfPullback.Old n ≃ S)
    (cutGeom : GiventalEllipticHandleLower.Geometry U F N P Z s n e) (hs : Fintype.card S ≤ 2) :
    (EquivariantCalibrationReplay.accepted X).flatPairing.selfContractTarget
        ((frameCertified.flatTensor certified b hb 0 (Z 0 (Option (Option S)))).domDomCongr
          (doubleOptionEquiv S)) =
      (C.nonseparating 0 S s).toLinearMap.compMultilinearMap
        (frameCertified.flatTensor certified b hb 1 (Z 1 S)) := by
  have hd : StableArity.dimension 1 S ≤ 2 := by
    simp only [StableArity.dimension]
    omega
  have cut := (StableArity.dimension_nonseparating (g := 0) s).trans_le hd
  rw [native_flat_tensor b hb 0 (StableArity.double_option_iff.mpr s) (by omega)
        (Z 0 (Option (Option S))),
      native_flat_tensor b hb 1 s hd (Z 1 S)]
  exact PrimitiveNovikovWindow.quadraticTensor_handle X b hb U F N P Z s geom n e cutGeom hs

/-- A sufficient class-level comparison for all pairs of powers.
The alternative native_pair_operations uses geometric operations alone. -/
theorem native_pair {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (psi : PsiClasses C)
    (H : HodgeCohFT.HodgeChernPolynomial C) (L : EllipticPairVolumes.Geometry U F N psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      psi.psi 1 _ GenusOnePsi.stableArity 0) (Z : StrataRealization C 1 (Fin 2))
    (d : Fin (count X)) (j l : Index X) (a b : ℕ)
    (hprimary : a + b ≤ 2 →
      EllipticPairHodge.packetClass X frameCertified certified Z (curve X d) (curve_mem X d)
        ![Pi.single j 1, Pi.single l 1] =
      EllipticPairHodge.classValue X U F psi H (direction X d) j l 0 0)
    (hreal : 0 < a + b → min a b ≤ 2 → EllipticPairClassicalComparison.Realization U F N psi Z)
    (hbare : 0 < a + b → min a b = 0 → ∀ i : Fin 2 → Index X,
      I.integrate 1 _ stable (GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z
        (fun t ↦ (EquivariantCalibrationReplay.request X).restrictions.col (i t))) = 0) :
    stableDescendant stable Z psi I (PrimitivePacketTails.calibration X) (by decide)
      (curve X d) (curve_mem X d) ![a, b] ![Pi.single j 1, Pi.single l 1] =
      I.integrate 1 _ stable (EllipticPairHodge.classValue X U F psi H (direction X d) j l a b) := by
  rw [native_descendant]
  refine PrimitiveNovikovWindow.elliptic_pair_moments X U F N psi H L hL Z d j l a b ?_ hreal hbare
  intro h
  refine Eq.trans ?_ (hprimary h)
  exact (native_surfaceClass _ (curve_mem X d) 1 stable (by decide) Z
    (fun s i ↦ NovikovSeries.C D ((![Pi.single j 1, Pi.single l 1] :
      Fin 2 → Index X → Coefficient) s i))).symm

/-- For all powers the only inputs are geometric operations
and the one-marked Hodge identification. -/
theorem native_pair_operations {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (d : Fin (count X)) (j l : Index X) (a b : ℕ)
    (R : min a b = 0 → EllipticPairTopVolumes.Operations G) :
    stableDescendant stable Z G.psi G.integration (PrimitivePacketTails.calibration X) (by decide)
      (curve X d) (curve_mem X d) ![a, b] ![Pi.single j 1, Pi.single l 1] =
      G.integration.integrate 1 _ stable
        (EllipticPairHodge.classValue X G.forget G.sep G.psi H (direction X d) j l a b) := by
  rw [native_descendant]
  exact PrimitiveNovikovWindow.elliptic_pair_all X H d j l G L hL a b R

/-- The submitted packet gives the full stabilized class of the oriented fan at
any pair of powers, assuming top-degree detection on the two-marked elliptic space. -/
theorem native_pair_class {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (R : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (d : Fin (count X)) (j l : Index X) (a b : ℕ) :
    EllipticPairHodge.packetDescendantClass X frameCertified certified Z G.psi member0 (by decide)
      (curve X d) (curve_mem X d) (PrimitivePacketTails.calibration X)
      a b (Pi.single j 1) (Pi.single l 1) =
    EllipticPairHodge.classValue X G.forget G.sep G.psi H (direction X d) j l a b := by
  refine PrimitiveNovikovWindow.elliptic_pair_class X G L H hL R detect
    frameCertified certified ?_ member0 d j l a b
  intro β hb v
  exact native_surfaceClass β hb 1 stable (by decide) Z (fun s i ↦ NovikovSeries.C D (v s i))

/-- Integrating the submitted primitive class recovers the existing descendant
evaluator for arbitrary toric input states, without any comparison assumptions. -/
theorem native_pair_class_integral (Z : StrataRealization C 1 (Fin 2))
    (psi : PsiClasses C) (I : StableCurveIntegration C)
    (d : Fin (count X)) (a b : ℕ) (u v : Index X → Coefficient) :
    I.integrate 1 _ stable
        (EllipticPairHodge.packetDescendantClass X frameCertified certified Z psi member0 (by decide)
          (curve X d) (curve_mem X d) (PrimitivePacketTails.calibration X) a b u v) =
      stableDescendant stable Z psi I (PrimitivePacketTails.calibration X) (by decide)
        (curve X d) (curve_mem X d) ![a, b] ![u, v] :=
  EllipticPairHodge.integrate_packetDescendantClass X frameCertified certified Z psi I member0
    (by decide) (curve X d) (curve_mem X d) (PrimitivePacketTails.calibration X)
    (PrimitiveElliptic.tail_splittings (direction X d)) a b u v
"""


def certificate_source(packet, raw):
    """Retain the literal tables and prove equality with the constructed jet in Lean."""
    held = decode(raw)
    marker = "-- QUADRATIC NATIVE BINDING"
    source, ns = exchange.lean_source(packet, raw, certification=marker)
    body = binding.binding_declarations(packet, held, source)
    end = "\n".join(f"#print axioms {ns}.{name}" for name in AUDITS)
    return (IMPORTS + binding.IMPORTS + source.replace(marker, body)
            + f"\nnamespace {ns}\nnoncomputable section\n" + binding.queries.class_comparison_source(2)
            + CONSEQUENCES + f"\n{end}\nend\nend {ns}\n", ns)


def pair_conclusion(ns, inventory, query, selected, value):
    """Specialize the actual submitted jet to the labelled curve, states and powers."""
    j, l = selected["indices"]
    a, b = selected["powers"]
    d = f"(⟨{query['class'].index(1)}, by decide⟩ : Fin (count X))"
    args = f"{d} {j} {l} {a} {b}"
    if not a or not b:
        # Top operations evaluate either the primary or a bare rational-tail correction.
        inputs = """{Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0) (R : EllipticPairTopVolumes.Operations G)"""
        ops, psi, integration = "G.forget G.sep G.irr G.psi", "G.psi", "G.integration"
        proof = f"native_pair_operations G H L hL {args} (fun _ ↦ R)"
    else:
        inputs = """{I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (psi : PsiClasses C)
    (H : HodgeCohFT.HodgeChernPolynomial C) (L : EllipticPairVolumes.Geometry U F N psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      psi.psi 1 _ GenusOnePsi.stableArity 0) (Z : StrataRealization C 1 (Fin 2))"""
        ops, psi, integration = "U F N psi", "psi", "I"
        # The other marking always retains positive power.
        if min(a, b) <= 2:
            inputs += """
    (hreal : EllipticPairClassicalComparison.Realization U F N psi Z)"""
        hr = "(fun _ _ ↦ hreal)" if min(a, b) <= 2 else "(by intro _ h; omega)"
        proof = f"""(native_descendant _ (curve_mem X {d}) 1 stable (by decide)
    Z psi I (PrimitivePacketTails.calibration X) ![{a}, {b}]
    ![Pi.single {j} 1, Pi.single {l} 1]).trans
    (PrimitiveNovikovWindow.elliptic_pair_comparison X H L hL Z {args}
      (by intro h; omega) {hr} (by intro _ h; omega))"""
    limit = pair.rational_text(value)
    return f"""
namespace {ns}
noncomputable section
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open _root_.AxiomaticGW.GKM.PrimitiveNovikovWindow (curve curve_mem direction count)
open _root_.AxiomaticGW.GKM.BlowupQuantumIdempotents (Index)
open _root_.AxiomaticGW.GKM.EllipticPairStabilization (stable)

/-- The exact curve, powers and labelled states in the submitted tensor
produce the recorded localization class before integration. -/
theorem submitted_pair_class {{C : StableCurveCohomology Coefficient}}
    {{Z : StrataRealization C 1 (Fin 2)}} {{V : StrataRealization C 0 (Fin 4)}}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (R : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0) :
    EllipticPairHodge.packetDescendantClass X frameCertified certified Z G.psi member0 (by decide)
      (curve X {d}) (curve_mem X {d}) (PrimitivePacketTails.calibration X)
      {a} {b} (Pi.single {j} 1) (Pi.single {l} 1) =
    {inventory}.recordedClass G.forget G.sep G.irr G.psi :=
  (native_pair_class G H L hL R detect {args}).trans
    ({inventory}.hodge_inventory G.forget G.sep G.irr G.psi L H hL).symm

/-- Equality to the recorded fan and its ordinary limit, conditional on
the geometric operations used at these powers. -/
theorem submitted_pair {{C : StableCurveCohomology Coefficient}} {inputs} :
    let result := stableDescendant stable Z {psi} {integration} (PrimitivePacketTails.calibration X) (by decide)
      (curve X {d}) (curve_mem X {d}) ![{a}, {b}] ![Pi.single {j} 1, Pi.single {l} 1]
    result = {integration}.integrate 1 _ stable ({inventory}.recordedClass {ops}) ∧
    Specializes result ({limit}) ∧
    SurfaceGenusOne.queryValue? {inventory}.request = some ({limit}) := by
  have he := {proof}
  have eq := he.trans (congrArg ({integration}.integrate 1 _ stable)
    ({inventory}.hodge_inventory {ops} L H hL).symm)
  dsimp only
  refine ⟨eq, ?_⟩
  rw [eq]
  exact {inventory}.ordinary_inventory {ops} L

#print axioms {ns}.submitted_pair_class
#print axioms {ns}.submitted_pair
end
end {ns}
"""


def combine(source, inventory, conclusion):
    """Keep both proof bodies intact in a single, independently replayable Lean file."""
    imports, body = inventory.split("noncomputable section", 1)
    return imports + source + "\nnoncomputable section" + body + "\nend\n" + conclusion


def elliptic_evidence(directory, request, *, markings=2, query_sha256=None,
                      inventory_sha256=None, classes_sha256=None):
    """Check the labelled generator query against both packets and the complete fan."""
    qr, ir, cr = ((directory / (name + ".json")).read_bytes() for name in ("query", "inventory", "classes"))
    require(query_sha256 is None or sha(qr) == query_sha256, "Wrong query digest")
    require(inventory_sha256 is None or sha(ir) == inventory_sha256, "Wrong inventory digest")
    require(classes_sha256 is None or sha(cr) == classes_sha256, "Wrong class packet digest")
    query, data, classes = map(pair.read, (qr, ir, cr))
    require(isinstance(query, dict), "Expected a labelled elliptic query object")
    selected = select({k: v for k, v in query.items() if k != "schema_version"}, request)
    require(markings in (1, 2), "Expected one or two markings")
    arity = "one" if markings == 1 else "two"
    require(query["genus"] == 1 and len(selected["powers"]) == markings and sum(query["class"]) == 1,
            f"Expected a {arity}-marked elliptic generator class")
    if markings == 1:
        from gkm_elliptic_cover_replay import generate
    else:
        generate = pair.generate
    evidence, owner, checked = generate(query, data, classes, sha(ir), sha(cr))
    value = pair.ordinary_candidate(classes["native_integral"])
    info = dict(query=query, query_sha256=sha(qr), inventory_sha256=sha(ir), classes_sha256=sha(cr),
                ordinary_value=[value.numerator, value.denominator], producer_revision=data["source"]["revision"])
    return evidence, owner, checked, selected, value, info


def prepare(target, raw, *, directory=None, expected_sha256=None,
            inventory_sha256=None, classes_sha256=None):
    """Reject stale pins or a mismatched query before starting the kernel."""
    digest = sha(raw)
    require(expected_sha256 is None or expected_sha256 == digest, "Wrong calibration digest")
    packet = quadratic.check_native(target, raw)
    request = packet["request"]
    source, ns = certificate_source(packet, raw)
    names = exchange.audited_theorems(request["order"]) + AUDITS
    receipt = {"target": target, "energy_bound": request["energy_bound"], "classes": request["classes"],
               "order": request["order"], "calibration_sha256": digest, "namespace": ns,
               "geometric_comparison": "required"}
    if directory is None:
        require(inventory_sha256 is None and classes_sha256 is None, "Missing pair for supplied pins")
        return source, [(ns, names)], receipt
    evidence, owner, checked, selected, value, info = elliptic_evidence(
        directory, request, inventory_sha256=inventory_sha256, classes_sha256=classes_sha256)
    query = info["query"]
    source = combine(source, evidence, pair_conclusion(ns, owner, query, selected, value))
    receipt.update(**info,
                   primary_comparison=False,
                   class_comparison_requires_top_detection=True,
                   divisor_realization=0 < min(selected["powers"]) <= 2,
                   classical_bare_integral=False,
                   codimension_two_operations=min(selected["powers"]) == 0)
    return source, [(ns, names + ("submitted_pair_class", "submitted_pair")), (owner, checked)], receipt


def replay(target, raw, *, output=None, **kwargs):
    source, audits, receipt = prepare(target, raw, **kwargs)
    with tempfile.TemporaryDirectory(prefix="gkm-quadratic-") as tmp:
        verify_stage(Path(tmp), "Quadratic", source, audits)
    if output:
        output.write_text(source)
    return dict(receipt, status="kernel_checked", lean_sha256=sha(source.encode()),
                audited_theorems=sum(len(names) for _, names in audits),
                theorems={owner: names for owner, names in audits})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("calibration", type=Path)
    parser.add_argument("--target", required=True, choices=sorted(quadratic.ENERGY))
    parser.add_argument("--pair", type=Path, help="Directory containing query.json, inventory.json and classes.json")
    parser.add_argument("--expected-sha256", help="Pin the exact calibration file")
    parser.add_argument("--inventory-sha256")
    parser.add_argument("--classes-sha256")
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        result = replay(args.target, args.calibration.read_bytes(), output=args.lean_output, directory=args.pair,
                        expected_sha256=args.expected_sha256, inventory_sha256=args.inventory_sha256,
                        classes_sha256=args.classes_sha256)
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
