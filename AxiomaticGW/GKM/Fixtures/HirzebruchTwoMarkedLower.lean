/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedReduction
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
import AxiomaticGW.GKM.GiventalTestPrecision
import AxiomaticGW.GKM.GiventalUnitTranslation

/-! # Restricting the submitted cubic tensor to zero and E

The two lower degrees of a tail at 2E belong to the first energy window.
Equality of the moving norm, forward basis and positive loop coefficients
there determines both inverse norms and translations. The comparison uses
the order-three graph sums on both sides, without a dimension bound or
any identification with a virtual class.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLower

open EquivariantCoefficients (Coefficient)
open GiventalNovikovJet (Certified cubicLoop cubicTranslation quotient_eq_iff)
open GiventalNovikovEdge (project inverseLeg)
open GiventalNovikovRestriction (bounded_subset)
open GiventalUnitTranslation (translation_add_inverseLeg)
open PrimitiveNovikovWindow
  (seriesNorm seriesInverseNorm forwardSeries seriesLoop quadraticSeries cubicSeries
   certified_three curve curve_mem)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "R₁" => cubicLoop D (seriesLoop X) (quadraticSeries X) (cubicSeries X)
local notation "T₁" => cubicTranslation D (seriesLoop X) (quadraticSeries X) (cubicSeries X)
local notation "π" => project D 1

/-- Coefficient data to be checked on the original two rows, before forming
the graph products. The zero loop order follows from normalization. -/
structure Agrees (g : Fin 4 → Series) (P : Mat) (R : ℕ → Mat) : Prop where
  norm : ∀ i b, b ∈ (D).bounded 1 → g i b = seriesNorm X i b
  forward : ∀ i j b, b ∈ (D).bounded 1 → P i j b = forwardSeries X i j b
  loop : ∀ n, 0 < n → n ≤ 3 → ∀ i j b, b ∈ (D).bounded 1 → R n i j b = R₁ n i j b

variable {g h u : Fin 4 → Series} {P Q η : Mat} {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : Certified D 2 3 g h R T) (H : Agrees g P R)

include jet H

/-- The inverse norms agree by uniqueness in the energy-one quotient. -/
theorem inverse_norm (i : Fin 4) : π (h i) = π (seriesInverseNorm X i) := by
  let c := jet.restrictEnergy (by decide : 1 ≤ 2) le_rfl
  have eq : c.inverseMetricUnit D i = (certified_three X).inverseMetricUnit D i := by
    apply inv_injective
    apply Units.ext
    exact (quotient_eq_iff D 1 _ _).mpr (H.norm i)
  exact congrArg Units.val eq

private theorem loop_eq (n : ℕ) (hn : n ≤ 3) (i j : Fin 4) (b : (X).Curve)
    (hb : b ∈ (D).bounded 1) : R n i j b = R₁ n i j b := by
  cases n with
  | zero =>
    exact (jet.normalized b (bounded_subset (by decide : 1 ≤ 2) hb) i j).trans
      ((certified_three X).normalized b hb i j).symm
  | succ n => exact H.loop _ (Nat.succ_pos n) hn i j b hb

/-- The flat-unit equation determines every retained translation entry,
including the quartic correction attached to the cubic loop. -/
theorem translation (n : ℕ) (hn : n ≤ 4) (i : Fin 4) (b : (X).Curve)
    (hb : b ∈ (D).bounded 1) : T n i b = T₁ n i b := by
  let c := jet.restrictEnergy (by decide : 1 ≤ 2) le_rfl
  cases n with
  | zero =>
    exact (c.translation_zero i b hb).trans ((certified_three X).translation_zero i b hb).symm
  | succ n =>
    have hn' : n ≤ 3 := Nat.le_of_succ_le_succ hn
    have hg (j : Fin 4) : π (g j) = π (seriesNorm X j) :=
      (quotient_eq_iff D 1 _ _).mpr (H.norm j)
    have hr (j : Fin 4) : π (R n j i) = π (R₁ n j i) :=
      (quotient_eq_iff D 1 _ _).mpr (loop_eq jet H n hn' j i)
    have hT := translation_add_inverseLeg c n hn' i
    have hU := translation_add_inverseLeg (certified_three X) n hn' i
    simp only [inverseLeg, inverse_norm jet H i, hg, hr] at hT
    simp only [inverseLeg] at hU
    exact (quotient_eq_iff D 1 _ _).mp (add_right_cancel (hT.trans hU.symm)) b hb

variable {C : StableCurveCohomology Coefficient}

include frame

/-- Both lower tensors with arbitrary flat input agree at the retained order. -/
theorem tensor (b : (X).Curve) (hb : b ∈ (D).bounded 1)
    (Z : StrataRealization C 2 (Fin 1)) (a : Fin 4 → Coefficient) :
    frame.flatTensor jet b (bounded_subset (by decide : 1 ≤ 2) hb) 2 Z (fun _ ↦ a) =
      (PrimitiveNovikovWindow.frame X).surfaceClass (certified_three X) b hb 2 Z
        (fun _ i ↦ NovikovSeries.C D (a i)) := by
  rw [frame.flatTensor_apply]
  symm
  exact GiventalNovikovRestriction.surfaceClass_at_order (by decide : 1 ≤ 2)
    (PrimitiveNovikovWindow.frame X) frame (certified_three X) b hb jet
    (fun i t ht ↦ (H.norm i t ht).symm)
    (fun i t ht ↦ ((quotient_eq_iff D 1 _ _).mp (inverse_norm jet H i) t ht).symm)
    (fun n hn i j t ht ↦ (loop_eq jet H n hn i j t ht).symm)
    (fun n hn i t ht ↦ (translation jet H n hn i t ht).symm)
    (fun i j t ht ↦ (H.forward i j t ht).symm) _ _ (fun _ _ _ _ ↦ rfl) Z

/-- The constant row, on the original surface basis. -/
theorem zero (Z : StrataRealization C 2 (Fin 1)) (a : Fin 4 → Coefficient) :
    frame.flatTensor jet 0 HirzebruchTwoWindow.zero_mem 2 Z (fun _ ↦ a) =
      (PrimitiveNovikovWindow.frame X).surfaceClass (certified_three X) 0
        (GeneratorProjection.zero_mem_window X) 2 Z
        (fun _ i ↦ NovikovSeries.C D (a i)) :=
  tensor frame jet H 0 (GeneratorProjection.zero_mem_window X) Z a

/-- At E the tensor of the submitted jet is the linear combination of
the four primitive basis columns in the rational-tail reduction. -/
theorem exceptional (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (a : Fin 4 → Coefficient) :
    frame.flatTensor jet ![1, 0] HirzebruchTwoWindow.exceptional_mem 2 (A 2 (Fin 1))
        (fun _ ↦ a) =
      HirzebruchTwoMarkedReduction.primitive A a := by
  let δ := (0 : Fin 1)
  have h : curve X δ = ![1, 0] := by decide +kernel
  let L := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm
    (frame.flatTensor jet ![1, 0] HirzebruchTwoWindow.exceptional_mem 2 (A 2 (Fin 1)))
  have expand : L a = ∑ j : Fin 4, a j • L (Pi.single j 1) := by
    simp only [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one, ← map_sum,
      Finset.univ_sum_single]
  change L a = _
  rw [expand, HirzebruchTwoMarkedReduction.primitive]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (a j • ·) ?_
  change frame.flatTensor jet ![1, 0] HirzebruchTwoWindow.exceptional_mem 2 (A 2 (Fin 1))
    (fun _ ↦ Pi.single j 1) = _
  have hj := tensor frame jet H (curve X δ) (curve_mem X δ) (A 2 (Fin 1)) (Pi.single j 1)
  have hs : (fun (_ : Fin 1) i ↦ NovikovSeries.C D ((Pi.single j 1 : Fin 4 → Coefficient) i)) =
      (fun _ ↦ Pi.single j (1 : Series)) := by
    funext _ i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C D), map_one, map_zero]
  rw [hs] at hj
  refine Eq.trans ?_ hj
  simp only [h]

end AxiomaticGW.GKM.HirzebruchTwoMarkedLower
