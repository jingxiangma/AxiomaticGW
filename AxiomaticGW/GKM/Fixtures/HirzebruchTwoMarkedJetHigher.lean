/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticFrame
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.Fixtures.MarkedCubicFrame
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.SurfacePacketBoundary

/-! # Higher codimensions of the one-marked cubic packet at twice the exceptional class

Only the column order comes from the classical frames. Each coefficient
is extracted at 2E after applying the moving frame and the supplied jet.
The seventeen quadratic columns exhaust their degree formally. In degree
three, compatibility with gluing and forgetting kills thirteen excess
decorations, leaving the forty-nine marked columns in cohomology.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedJetHigher

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedDegree (part part_eq)
open HirzebruchTwoWindow (double_mem)
open TautologicalStratum (boundedStrata mem_boundedStrata)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "quad" => HodgeBoundarySquareRows.columns
local notation "cube" => GenusTwoClassicalCubicRows.columns

variable {g h u : Fin 4 → Series} {P Q η : Mat}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D 2 3 g h R T)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 1))

local notation "weight" => frame.surfaceTermWeight jet β double_mem

private theorem project (n : ℕ) (hn : n ≤ 3) (a : Fin 4 → Coefficient) :
    part n (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a)) =
      ∑ x ∈ (boundedStrata (Fin 1) 2 n).filter (fun x ↦ x.codimension = n),
        weight x (fun _ i ↦ NovikovSeries.C D (a i)) • Z.map (basis x) := by
  let w (x : TautologicalStratum 2 (Fin 1)) := weight x (fun _ i ↦ NovikovSeries.C D (a i))
  have term (x : TautologicalStratum 2 (Fin 1)) :
      part n (w x • Z.map (basis x)) =
        if x.codimension = n then w x • Z.map (basis x) else 0 :=
    part_eq n (Submodule.smul_mem _ _ (Z.map_basis_degree x))
  have strata :
      (@boundedStrata (Fin 1) _ (Classical.decEq _) 2 3).filter (fun x ↦ x.codimension = n) =
        (boundedStrata (Fin 1) 2 n).filter (fun x ↦ x.codimension = n) := by
    ext x
    simp only [Finset.mem_filter, mem_boundedStrata]
    omega
  rw [frame.flatTensor_apply]
  change part n (∑ x ∈ @boundedStrata (Fin 1) _ (Classical.decEq _) 2 3,
    w x • Z.map (basis x)) = _
  rw [map_sum, ← strata, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ term x

/-- All seventeen quadratic weights, including the κ₂ corolla. -/
theorem quadratic (a : Fin 4 → Coefficient) :
    part 2 (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a)) =
      ∑ j : Fin 17, weight (quad j) (fun _ i ↦ NovikovSeries.C D (a i)) •
        Z.map (basis (quad j)) := by
  rw [project frame jet Z 2 (by decide), ← GenusTwoClassicalQuadratic.complete_frame,
    Finset.sum_image GenusTwoClassicalQuadratic.columns_injective.injOn]

private theorem single (j : Fin 4) :
    (fun (_ : Fin 1) i ↦ NovikovSeries.C D ((Pi.single j 1 : Fin 4 → Coefficient) i)) =
      fun _ ↦ Pi.single j 1 := by
  funext _ i
  simp only [Pi.single_apply, apply_ite (NovikovSeries.C D), map_one, map_zero]

/-- Quadratic weights for the original flat basis in the moving frame. -/
theorem quadratic_basis (j : Fin 4) :
    part 2 (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ Pi.single j 1)) =
      ∑ d : Fin 17, weight (quad d) (fun _ ↦ Pi.single j 1) • Z.map (basis (quad d)) := by
  rw [quadratic, single]

variable {I : StableCurveIntegration C}
    {A : ∀ genus S, [Fintype S] → StrataRealization C genus S}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    (L : GiventalKappaRealization.Laws A U S N ψ)

include L

/-- The thirteen remaining formal cubic strata vanish after realization. -/
theorem cubic (a : Fin 4 → Coefficient) :
    part 3 (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ a)) =
      ∑ j : Fin 49, weight (cube j) (fun _ i ↦ NovikovSeries.C D (a i)) •
        (A 2 (Fin 1)).map (basis (cube j)) := by
  rw [project frame jet _ 3 le_rfl]
  exact MarkedCubicFrame.sum_eq L (fun x ↦ weight x (fun _ i ↦ NovikovSeries.C D (a i)))

/-- Cubic weights for the original flat basis in the moving frame. -/
theorem cubic_basis (j : Fin 4) :
    part 3 (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1)) =
      ∑ d : Fin 49, weight (cube d) (fun _ ↦ Pi.single j 1) •
        (A 2 (Fin 1)).map (basis (cube d)) := by
  rw [cubic frame jet L, single]

end AxiomaticGW.GKM.HirzebruchTwoMarkedJetHigher
