/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.PointFreeParts
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperKeys
public import AxiomaticGW.GKM.Fixtures.BlowupTwoRulingUnitPointReplay

/-! # The 64 point-free ruling queries and their exact full-class obligations

Use the audited proper ancestor table separately from the full-class graph
sum. The target sums are candidates from localization minus the signed
correction. No localization value is used to establish a graph identity.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients
open BlowupTwoRulingInterior BlowupTwoRulingInterior.FullSquares
open BlowupTwoRuling (label)

/-- Each row lists the two orders on the first ruling, then both on the second.
The order with total codimension three on the second marking comes first. -/
def native (j : Fin 16) (i : Fin 2) (raisedFirst : Bool) : Fin 300 :=
  let rows : Fin 16 → Fin 4 → Fin 300 :=
    ![![202, 203, 102, 103],
      ![226, 209, 126, 109],
      ![246, 214, 166, 119],
      ![266, 219, 146, 114],
      ![208, 227, 108, 127],
      ![231, 232, 131, 132],
      ![251, 236, 171, 140],
      ![271, 240, 151, 136],
      ![213, 247, 118, 167],
      ![235, 252, 139, 172],
      ![255, 256, 179, 180],
      ![275, 260, 159, 176],
      ![218, 267, 113, 147],
      ![239, 272, 135, 152],
      ![259, 276, 175, 160],
      ![279, 280, 155, 156]]
  rows j (if i = 0 then if raisedFirst then 1 else 0 else if raisedFirst then 3 else 2)

/-- Raised and unraised basis labels, relative to the exceptional axis of the ruling. -/
def profile : Fin 16 → Fin 21 :=
  ![0, 1, 2, 3, 5, 6, 7, 8,
    10, 11, 12, 13, 15, 16, 17, 18]

/-- Candidate signed sums of the eleven pulled-square sources. -/
def target : Fin 16 → ℚ :=
  ![29/2880, -331/5760, 0, -331/5760, -481/5760, 1/96, 23/2880, -1/240,
    0, 23/2880, 1/720, 23/2880, -481/5760, -1/240, 23/2880, -3/160]

/-- Full ordered request including the absolute curve and exceptional labels. -/
def query (j : Fin 16) (i : Fin 2) (f : Bool) :=
  let p := shape (profile j)
  request i (label i p.1) (label i p.2) f

set_option maxHeartbeats 2000000 in
theorem binding (j : Fin 16) (i : Fin 2) (f : Bool) :
    requests (native j i f) = query j i f ∧
      values (native j i f) = target j +
        properCorrection (shape (profile j)).1 (shape (profile j)).2 := by
  fin_cases j <;> fin_cases i <;> cases f <;> decide +kernel

/-- Neither marking order nor the two effective classes collapse in the query set. -/
theorem distinct :
    (Finset.univ.image fun t : Fin 16 × Fin 2 × Bool ↦ requests (native t.1 t.2.1 t.2.2)).card =
      64 := by decide +kernel

/-- Equivalence at the mixed evaluator. Each ruling needs its own verified graph sum. -/
theorem query_iff (j : Fin 16) (i : Fin 2) (f : Bool) :
    queryValue? 0 (requests (native j i f)) = some (values (native j i f)) ↔
      (∑ g, pointFreePart i (profile j) g) = target j := by
  obtain ⟨hq, hv⟩ := binding j i f
  have h := sum_parts i (profile j)
  unfold key at h
  rw [hq, hv, query, query_eq_leading_add_properCorrection, h,
    Option.some.injEq, add_left_inj]
  simp only [pointFreePart_eq, dimensionPart_eq]

/-- A checked sum suffices for both orders and binds the entire character-field comparison. -/
theorem certified (j : Fin 16) (i : Fin 2)
    (hs : (∑ g, pointFreePart i (profile j) g) = target j) (f : Bool) :
    let n := native j i f
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  ⟨.mixed ((query_iff j i f).mpr hs), equivariant_eq_ordinary _, specializes _⟩

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree

namespace AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients
open BlowupTwoRulingInterior.FullSquares
set_option Elab.async false
set_option maxRecDepth 65536

/-- Eleven signed contributions for native indices 246 and 214. -/
private def terms_j2i0 : Fin 11 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 6000000 in
-- Compute every gluing term with its exact class and relative labels.
private theorem graph_j2i0 (g : Fin 11) :
    pointFreePart 0 (profile 2) g = terms_j2i0 g := by
  fin_cases g <;> decide +kernel

private theorem sum_j2i0 :
    (∑ g, pointFreePart 0 (profile 2) g) = target 2 := by
  simp only [graph_j2i0]
  decide +kernel

/-- Original reconstruction and full equivariant comparison for the two orders. -/
theorem checked_j2i0 (f : Bool) :
    let n := native 2 0 f
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  certified 2 0 sum_j2i0 f

#print axioms checked_j2i0

/-- Eleven signed contributions for native indices 166 and 119. -/
private def terms_j2i1 : Fin 11 → ℚ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxHeartbeats 6000000 in
-- Compute every gluing term with its exact class and relative labels.
private theorem graph_j2i1 (g : Fin 11) :
    pointFreePart 1 (profile 2) g = terms_j2i1 g := by
  fin_cases g <;> decide +kernel

private theorem sum_j2i1 :
    (∑ g, pointFreePart 1 (profile 2) g) = target 2 := by
  simp only [graph_j2i1]
  decide +kernel

/-- Original reconstruction and full equivariant comparison for the two orders. -/
theorem checked_j2i1 (f : Bool) :
    let n := native 2 1 f
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  certified 2 1 sum_j2i1 f

#print axioms checked_j2i1

end AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree
