/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticCoverFan
public import AxiomaticGW.GKM.Fixtures.EllipticCoverWall
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticHigher
import Mathlib.Tactic.Ring

/-! # One-marked genus-one localization and reconstruction on all primitive walls

At power zero the elliptic contribution is the moving trace. Each increment
replaces the fundamental coefficient by a raised genus-zero column. The
previous fundamental term and the new Hodge correction give the cotangent
coefficient. This identifies both coefficients for every power without
evaluating the equivariant variables.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverFan

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration Matrix
open EllipticCoverContribution EllipticCoverStabilization PrimitiveCalibrationEdges
open PrimitiveCalibrationPowers PrimitiveEllipticAllPowers
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (j : Index X)

private def pairTerm (n : ℕ) (a : Index X → Coefficient) (t : Fin 3) : Coefficient :=
  if Active X d t then
    let v := (presentation X).pairs t
    let w := tangent X t
    let b := (request X).restrictions.col j
    placements ((presentation X).weights d t * w) w 0 n
      (a v.left) (a v.right) (b v.left) (b v.right)
  else 0

private def base : ℕ → Fin 3 → Coefficient
  | 0, t =>
    let v := (presentation X).pairs t
    (presentation X).weights d t * v.diff ((request X).restrictions.col j) *
      ((request X).euler v.left + (request X).euler v.right)
  | n + 1, t => pairTerm X d j n (request X).euler t

private def divisor : ℕ → Fin 3 → Coefficient
  | 0, _ => 0
  | n + 1, t => base X d j n t - pairTerm X d j n (request X).tangentSum t

private theorem euler_ne (i : Index X) : (request X).euler i ≠ 0 := by
  rw [← request_eq]
  exact (presentation X).euler_ne i

private theorem chern (t : Fin 3) (ha : Active X d t) :
    let v := (presentation X).pairs t
    (presentation X).weights d t * tangent X t = 0 ∨
      (request X).euler v.left - (request X).euler v.right =
        tangent X t * ((request X).tangentSum v.left + (request X).tangentSum v.right) := by
  dsimp only
  rcases PrimitiveElliptic.pair_chern X d t with h | h
  · exact Or.inl (mul_eq_zero_of_left h _)
  right
  rw [FirstOrderFixedPoints.Pair.diff] at h
  rw [tangent_gap X d t ha, ← neg_sub, h]
  unfold gap
  ring

private theorem sum_base_zero :
    (∑ t, base X d j 0 t) =
      ∑ i, PrimitiveElliptic.moving X d ((request X).restrictions.col j) i := by
  have h := PrimitiveElliptic.moving_sum X d ((request X).restrictions.col j) 1
  simp only [Pi.one_apply, mul_one] at h
  exact h.symm

/-- Trace of a raised column as a sum over active walls, without a geometric realization. -/
theorem column_trace (m : ℕ) :
    (∑ i, ((request X).restrictions *ᵥ column X d m j) i) =
      localization X d 0 m (request X).euler ((request X).restrictions.col j) := by
  simpa only [mul_one] using contraction X d m j (fun _ ↦ 1)

private theorem column_chern (m : ℕ) :
    (∑ i, ((request X).restrictions *ᵥ column X d m j) i *
        ((request X).tangentSum i / (request X).euler i)) =
      localization X d 0 m (request X).tangentSum ((request X).restrictions.col j) := by
  simpa only [mul_div_cancel₀ _ (euler_ne X _)] using
    contraction X d m j (fun i ↦ (request X).tangentSum i / (request X).euler i)

/-- Direct rational-function comparison for higher powers, before specialization. -/
theorem value_localization (m : ℕ) :
    value X d m j =
      localization X d 0 m (request X).euler ((request X).restrictions.col j) / 24 +
      -localization X d 0 (m+1) (request X).tangentSum ((request X).restrictions.col j) / 24 := by
  rw [value, EllipticClassicalReplay.cotangent, EllipticClassicalReplay.primary,
    column_trace, column_chern]

private theorem sum_base_succ (m : ℕ) :
    (∑ t, base X d j (m+1) t) =
      ∑ i, ((request X).restrictions *ᵥ column X d m j) i :=
  (column_trace X d j m).symm

private theorem sum_divisor (m : ℕ) :
    (∑ t, divisor X d j (m+1) t) =
      (∑ t, base X d j m t) - ∑ i, ((request X).restrictions *ᵥ column X d m j) i *
        ((request X).tangentSum i / (request X).euler i) := by
  simp only [divisor, Finset.sum_sub_distrib, column_chern]
  rfl

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C) (L : Laws U P)

include L

private theorem at_wall (n : ℕ) (t : Fin 3) :
    ((onWall X d t).map (fun s ↦ contribution U P (factors X d j n s))).sum =
      normal P (base X d j n t) (divisor X d j n t) := by
  by_cases ha : Active X d t
  · let v := (presentation X).pairs t
    let w := tangent X t
    let E := (presentation X).weights d t * w
    let e := (request X).euler
    let a := (request X).tangentSum
    let b := (request X).restrictions.col j
    simp only [onWall, if_pos ha, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, ← add_assoc]
    change EllipticCoverWall.classValue U P n w E (e v.left) (e v.right) (a v.left) (a v.right)
      (b v.left) (b v.right) = _
    have hw := tangent_ne_zero X t
    have he := euler_ne X
    have hE : E / w = (presentation X).weights d t := mul_div_cancel_right₀ _ hw
    match n with
    | 0 =>
      rw [EllipticCoverWall.classValue_zero U P L _ _ _ _ _ _ _ _ hw (he _) (he _)
        (chern X d t ha), hE]
      rfl
    | 1 =>
      rw [EllipticCoverWall.classValue_one U P L _ _ _ _ _ _ _ _ hw (he _) (he _), hE]
      simp only [base, divisor, pairTerm, if_pos ha]
      rfl
    | k + 2 =>
      rw [EllipticCoverWall.classValue_eq U P L k _ _ _ _ _ _ _ _ hw (he _) (he _)]
      simp only [base, divisor, pairTerm, if_pos ha]
      rfl
  · have hz (m : ℕ) : base X d j m t = 0 := by
      cases m <;> simp only [base, weight_inactive X d t ha, zero_mul, pairTerm, if_neg ha]
    cases n <;> simp only [onWall, if_neg ha, List.map_nil, List.sum_nil, divisor, hz,
      pairTerm, sub_zero, normal, zero_smul, add_zero]

private theorem sum_normal (n : ℕ) :
    classValue X d j U P n =
      normal P (∑ t, base X d j n t) (∑ t, divisor X d j n t) := by
  simp only [classValue, addresses, List.map_append, List.sum_append,
    at_wall X d j U P L, normal_add, Fin.sum_univ_three]

/-- In primary degree, all cotangent terms cancel against the Hodge correction. -/
theorem classValue_zero :
    classValue X d j U P 0 =
      (∑ i, PrimitiveElliptic.moving X d ((request X).restrictions.col j) i) •
        (1 : C.H 1 (Fin 1)) := by
  rw [sum_normal X d j U P L, sum_base_zero]
  simp only [normal, divisor, Finset.sum_const_zero, zero_smul, add_zero]

/-- The trace of the first calibration and the one-cotangent stable descendant
give the two independent coefficients of the full class. -/
theorem classValue_one :
    classValue X d j U P 1 = normal P
      (∑ i, ((request X).restrictions *ᵥ (raised X 0 d).col j) i)
      (24 * PrimitiveElliptic.descendant X d j) := by
  rw [sum_normal X d j U P L, sum_divisor X d j 0, sum_base_zero, sum_base_succ X d j 0]
  have h : column X d 0 j = (raised X 0 d).col j := column_native X d 0 j
  rw [h, PrimitiveElliptic.descendant, EllipticClassicalReplay.primary]
  apply congrArg (normal P _)
  ring

/-- For every higher power, exactly two adjacent genus-zero columns suffice
on the entire class, even on the ruling outside the first energy window. -/
theorem classValue_high (m : ℕ) :
    classValue X d j U P (m+2) = normal P
      (∑ i, ((request X).restrictions *ᵥ column X d (m+1) j) i)
      (24 * value X d m j) := by
  rw [sum_normal X d j U P L, sum_divisor, sum_base_succ, sum_base_succ, value,
    EllipticClassicalReplay.primary, EllipticClassicalReplay.cotangent]
  apply congrArg (normal P _)
  ring

open PrimitiveNovikovWindow
open GenusOnePsi (stableArity)

variable (Z : StrataRealization C 1 (Fin 1)) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z P U N)

include H

/-- Equality with the calibrated primitive graph in every generator direction,
without requiring a packet containing all other classes of the same energy. -/
theorem primary_graph :
    classValue X d j U P 0 = PrimitiveElliptic.classValue X d U N P 0
      ((request X).restrictions.col j) := by
  rw [classValue_zero X d j U P L, PrimitiveElliptic.calibrated_class d U N P _
    H.divisors.1 H.divisors.2]

/-- At the first cotangent power the primitive graph is multiplied by the
ancestor cotangent. The tail is inserted in the classical elliptic graph. -/
theorem first_graph :
    classValue X d j U P 1 =
      PrimitiveElliptic.classValue X d U N P 0 ((request X).restrictions.col j) *
        P.psi 1 (Fin 1) stableArity 0 +
      EllipticClassicalDiagonal.classValue X U N P (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions *ᵥ (raised X 0 d).col j) := by
  obtain ⟨hk, hp⟩ := H.divisors
  rw [classValue_one X d j U P L, PrimitiveElliptic.calibrated_class d U N P _ hk hp,
    EllipticClassicalDiagonal.classValue_diagonal X U N P _ _ hk hp,
    smul_mul_assoc, one_mul, sub_eq_add_neg, add_left_comm, ← neg_smul, ← add_smul,
    normal, PrimitiveElliptic.descendant, EllipticClassicalReplay.primary]
  congr 2
  ring

/-- Above power one, the curve-zero part of the moving packet and the two
native calibration columns already determine the entire localization class. -/
theorem higher_packet (m : ℕ) :
    classValue X d j U P (m+2) = ellipticHigherClass X d m j Z P := by
  rw [classValue_high X d j U P L, ellipticHigherClass_eq X d m j Z P U N H]

/-- Primary comparison with the complete finite packet in its energy range. -/
theorem primary_packet (r : Fin (count X)) (hb : curve X r ∈ X.effective.bounded (bound X)) :
    classValue X (direction X r) j U P 0 = (frame X).surfaceClass (certified X) (curve X r)
      hb 1 Z (fun _ ↦ Pi.single j 1) := by
  rw [classValue_zero X _ j U P L, elliptic_surfaceClass X r j hb Z P U N H]

/-- First descendant comparison with the complete finite packet in its energy range. -/
theorem first_packet (r : Fin (count X)) (hb : curve X r ∈ X.effective.bounded (bound X)) :
    classValue X (direction X r) j U P 1 = ellipticDescendantClass X r j hb Z P := by
  rw [classValue_one X _ j U P L, ellipticDescendantClass_eq X r j hb Z P U N H]

/-- All one-marked powers in the first window give the descendant computed
by the certified finite action with its original labelled tail recursion. -/
theorem integrate_packet (r : Fin (count X)) (hb : curve X r ∈ X.effective.bounded (bound X))
    (n : ℕ) :
    I.integrate 1 (Fin 1) stableArity (classValue X (direction X r) j U P n) =
      PacketDescendant.descendant (frame X) (certified X) stableArity Z P I
        (PrimitivePacketTails.calibration X) (by decide) (curve X r) hb (fun _ ↦ n)
        (fun _ ↦ Pi.single j 1) := by
  match n with
  | 0 =>
    have hs : (fun i ↦ NovikovSeries.C X.effective
        ((Pi.single j 1 : Index X → Coefficient) i)) =
        Pi.single j (1 : NovikovSeries X.effective Coefficient) := by
      funext i
      simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
    rw [primary_packet X j U P L Z N H r hb]
    simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
      Finset.toList_singleton, CurveClassCohFT.reduceWith, CurveClassCohFT.transferPower,
      dif_pos hb, PacketDescendant.ancestor, Pi.zero_def, PsiClasses.monomial_zero, mul_one]
    rw [← hs]
  | 1 =>
    rw [first_packet X j U P L Z N H r hb, integrate_ellipticDescendantClass]
    rfl
  | m + 2 =>
    rw [higher_packet X _ j U P L Z N H]
    exact integrate_ellipticHigherClass_packet X r m j hb Z P I

end AxiomaticGW.GKM.EllipticCoverFan
