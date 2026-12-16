/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoBoundary
public import AxiomaticGW.GKM.GiventalGenusTwoHandleMomentsDivisors
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutTop
public import AxiomaticGW.GKM.GiventalGenusTwoTrace

/-! # Top-degree sewing on the normalization of a genus-two handle

The ambient eight-column and elliptic nineteen-column sums have the
same integral by the mixed-edge equation. Both classes have degree two
on the normalization. Detection in that degree suffices for equality.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization
open TautologicalStratum
open StrataModule (basis)
open GiventalEllipticTwoFrame (handleStable)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    {C : StableCurveCohomology K}

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

local notation "π" => project D E
local notation "coeff" => coeffAt (D := D) (E := E) (K := K) (Subtype.mk β hb)
local notation "L" => Matrix.map (R 1) (project D E)

open GiventalGenusTwoHandleMoments
open GiventalGenusTwoHandleCut (Volumes top top_degree integrate_top)

variable {I : StableCurveIntegration C} {U : ForgetfulPushforward C I}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {Z : StrataRealization C 2 (Fin 0)}
    (A : Geometry U F N P) (O : Operations U P Z) (hz : Relations Z)

local notation "S" => Option (Option (Fin 0))
local notation "t" => GiventalGenusTwoHandle.flagsStable (Fin 0)
local notation "glue" => C.nonseparating 1 (Fin 0) (GiventalGenusTwoHandle.stable (Fin 0))

include A O hz

/-- Ordered handle mass of each raw ambient column, before dividing by symmetry. -/
theorem handle_column (i : Fin 8) :
    24 * I.integrate 1 S t (glue (Z.map (basis (AdmcyclesGenusTwo.columns i)))) =
      algebraMap ℚ K (handleMass i) := by
  rw [column_eq Z hz, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    kappa_two A O, kappa_square A O, smul_eq_mul, smul_eq_mul,
    ← map_mul, ← map_mul, ← map_add, ← map_ofNat (algebraMap ℚ K) 24,
    ← map_mul, handleMass_eq]
  congr 1
  ring

/-- Equality of the two top masses in the selected effective curve class. -/
theorem handle_integral (a : Fin 0 → ι → NovikovSeries D K)
    (Y : StrataRealization C 1 (Fin 2)) (vol : Volumes Y I) :
    I.integrate 1 S t (glue (quadratic c hn β hb Z a)) =
      I.integrate 1 S t (top c hn β hb Y) := by
  have hu : IsUnit (24 : K) := by
    rw [← map_ofNat (algebraMap ℚ K) 24]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (24 : ℚ) ≠ 0)).map _
  apply hu.mul_left_cancel
  rw [integrate_top c hn β hb Y I vol, ← GiventalGenusTwoTrace.columns_eq c hn a,
    ← mass_sum]
  simp only [quadratic, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, handle_column A O hz]

/-- Pulling back the quadratic sector gives the contracted elliptic top class. -/
theorem handle_quadratic (a : Fin 0 → ι → NovikovSeries D K)
    (Y : StrataRealization C 1 (Fin 2)) (vol : Volumes Y I)
    (detect : ∀ z ∈ (C.H 1 S).degree 2, I.integrate 1 S t z = 0 → z = 0) :
    glue (quadratic c hn β hb Z a) = top c hn β hb Y := by
  apply sub_eq_zero.mp
  apply detect
  · exact Submodule.sub_mem _ (C.nonseparating_degree 1 _ _ 2 _
      (quadratic_degree c hn β hb Z a)) (top_degree c hn β hb Y)
  rw [map_sub, handle_integral c hn β hb A O hz a Y vol, sub_self]

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
