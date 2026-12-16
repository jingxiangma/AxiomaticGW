/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticPair
public import AxiomaticGW.GKM.GiventalTopPairing

/-! # Top two-marked elliptic ancestors of the primitive quadratic packet

A top cotangent test leaves just the moving genus-one trace. Extracting
the primitive curve coefficient of the product of the two transported
columns gives one moving column and one constant column in either order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalNovikovGraphAction GiventalNovikovJet PrimitiveBlowupPacket
open BlowupQuantumIdempotents (Index)
open EllipticPairStabilization (stable)
open EllipticPairHodge (packetClass)
open EllipticPairVolumes (Geometry moment)
open PrimitiveElliptic (moving)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {P : PsiClasses C} (L : Geometry U F N P) (Z : StrataRealization C 1 (Fin 2))
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stable)) = 1)
    (d : Fin (count X)) (j l : Index X)

private theorem trace_product :
    (extract X Coefficient (∑ i, forwardSeries X i j * forwardSeries X i l)).snd d =
    (∑ i, moving X (direction X d) ((request X).restrictions.col j) i *
      (request X).restrictions i l) +
    (∑ i, moving X (direction X d) ((request X).restrictions.col l) i *
      (request X).restrictions i j) := by
  have hc (i k : Index X) : (extract X Coefficient (forwardSeries X i k)).fst =
      (request X).restrictions i k := (representative_zero X _).trans (forward_fst X i k)
  have hm (i k : Index X) : (extract X Coefficient (forwardSeries X i k)).snd d =
      moving X (direction X d) ((request X).restrictions.col k) i :=
    (representative_curve X _ d).trans (forward_snd X i k _)
  rw [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul,
    smul_eq_mul, hc, hm]
  ring

include hf in
/-- Multiplication by any degree-two class selects the trace of the two
transported states before integration. -/
theorem packet_pair_mul_top (x : C.H 1 (Fin 2)) (hx : x ∈ (C.H 1 (Fin 2)).degree 2) :
    packetClass X (frame X) (certified_two X) Z (curve X d) (curve_mem X d)
      ![Pi.single j 1, Pi.single l 1] * x =
    ((∑ i, moving X (direction X d) ((request X).restrictions.col j) i *
      (request X).restrictions i l) +
     (∑ i, moving X (direction X d) ((request X).restrictions.col l) i *
      (request X).restrictions i j)) • x := by
  have hs (k : Index X) :
      (fun i ↦ NovikovSeries.C X.effective ((Pi.single k 1 : Index X → Coefficient) i)) =
        Pi.single k (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  rw [packetClass, GiventalNovikovFrame.Certified.surfaceClass,
    graphClass_mul_top _ _ _ stable Z hf _ x hx]
  apply congrArg (fun u : Coefficient ↦ u • x)
  change coeffAt ⟨curve X d, curve_mem X d⟩
    ((FixedPointAlgebra.algebra (certified_two X).inverseMetricUnit).correlator 1 (Fin 2) _) = _
  rw [FixedPointTFT.correlator_eq]
  simp only [pow_one, Units.inv_mul, one_mul, Fin.prod_univ_two, cons_val_zero, cons_val_one,
    hs, mulVec_single_one, col_apply, ← map_mul, ← map_sum, coeffAt_project]
  exact trace_product X d j l

include L hf in
/-- Every top cotangent monomial on the two ordered labels gives the same
primitive coefficient of the trace, times the elliptic volume. -/
theorem packet_pair_top (r s : ℕ) (hsum : r + s = 2) :
    I.integrate 1 _ stable (packetClass X (frame X) (certified_two X) Z
      (curve X d) (curve_mem X d) ![Pi.single j 1, Pi.single l 1] *
      P.monomial 1 _ stable ![r, s]) =
    ((∑ i, moving X (direction X d) ((request X).restrictions.col j) i *
      (request X).restrictions i l) +
     (∑ i, moving X (direction X d) ((request X).restrictions.col l) i *
      (request X).restrictions i j)) / 24 := by
  have hd := P.monomial_degree 1 _ stable ![r, s]
  have hv := EllipticPairVolumes.integral U F N P L stable ![r, s] 0 (by decide)
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, hsum] at hd
  simp only [pow_zero, mul_one, moment, Fin.sum_univ_two, cons_val_zero, cons_val_one, hsum,
    Fintype.card_fin, add_zero, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, false_and,
    ↓reduceIte, Nat.cast_one] at hv
  rw [packet_pair_mul_top X Z hf d j l _ hd, map_smul, hv, smul_eq_mul, ← mul_div_assoc, mul_one]

end AxiomaticGW.GKM.PrimitiveNovikovWindow
