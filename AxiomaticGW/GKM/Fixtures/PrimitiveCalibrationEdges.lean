/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.SemisimpleCalibration
public import AxiomaticGW.GKM.Fixtures.SurfaceEdgeReplay
public import AxiomaticGW.GKM.SingleCoveredEdge

/-! # Primitive calibration from the actual invariant curves

At each of the six primitive effective classes the fixed supports have one
unramified edge. Its tangent character is the oriented anticanonical spectral
gap. Its deformation and obstruction factor is computed from the original
wall and its normal bundle in the pinned surface fan.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCalibrationEdges
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open CurveConventionCertificate (character)

/-- The native fan uses one wall per fixed point on each complete surface. -/
def fan : (X : SurfaceTarget) → CurveConventionCertificate.Tables X (X.blowups+3) (X.blowups+3)
  | .plane => CurveReplay.Plane.tables
  | .hirzebruchOne => CurveReplay.OneBlowup.tables
  | .blowupTwo => CurveReplay.TwoBlowups.tables

/-- The three potentially primitive walls in the order of the quantum pair presentation. -/
def wall : (X : SurfaceTarget) → Fin 3 → Index X
  | .plane => id
  | .hirzebruchOne => ![2,0,3]
  | .blowupTwo => ![2,4,3]

/-- The wall indexed by `t` represents the full primitive class indexed by `d`. -/
def Active (X : SurfaceTarget) (d : Direction X) (t : Fin 3) : Prop :=
  ((fan X).edges (wall X t)).curve = generator X d

instance (X : SurfaceTarget) (d : Direction X) (t : Fin 3) : Decidable (Active X d t) :=
  inferInstanceAs (Decidable (_ = _))

theorem wall_endpoints (X : SurfaceTarget) (t : Fin 3) :
    let edge := (fan X).edges (wall X t)
    let pair := (presentation X).pairs t
    edge.source = pair.left ∧ edge.target = pair.right ∧ pair.left ≠ pair.right := by
  cases X <;> revert t <;> decide +kernel

/-- Every possible target wall for the full primitive class occurs exactly once. -/
theorem wall_frame (X : SurfaceTarget) (d : Direction X) (j : Index X) :
    ((fan X).edges j).curve = generator X d ↔ ∃! t, wall X t = j ∧ Active X d t := by
  unfold ExistsUnique
  cases X <;> revert d j <;> decide +kernel

private theorem dominated_wall (X : SurfaceTarget) (d : Direction X) (j : Index X)
    (h : ∀ k, ((fan X).edges j).curve k ≤ generator X d k) :
    ((fan X).edges j).curve = generator X d := by
  cases X <;> revert d j <;> decide +kernel

/-- Degree and connectedness force two vertices, one edge and a single sheet.
This includes the two distinct fiber walls on the one-point blowup. -/
theorem support (X : SurfaceTarget) (d : Direction X) {v e : ℕ}
    (G : FixedGraphSupport (fan X) v e) (hd : G.degree = generator X d) :
    v = 2 ∧ e = 1 ∧ ∀ j, (G.cover j : ℕ) = 1 ∧ Function.Bijective (G.endpoint j) ∧
      ∃! t, wall X t = G.edgeIndex j ∧ Active X d t := by
  have hc (j : Fin e) : ((fan X).edges (G.edgeIndex j)).curve = generator X d := by
    apply dominated_wall
    intro k
    calc
      _ ≤ (G.cover j : ℕ) * ((fan X).edges (G.edgeIndex j)).curve k :=
        Nat.le_mul_of_pos_left _ (G.cover j).pos
      _ ≤ G.degree k := Finset.single_le_sum (f := fun a : Fin e ↦
        (G.cover a : ℕ) * ((fan X).edges (G.edgeIndex a)).curve k)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ = _ := congrFun hd k
  have hs := congrFun hd d
  simp only [FixedGraphSupport.degree, hc, generator, Pi.single_eq_same, mul_one] at hs
  have hne : ∀ j : Index X, ((fan X).edges j).source ≠ ((fan X).edges j).target := by
    cases X <;> decide +kernel
  obtain ⟨hv, he, h⟩ := G.shape_of_cover_sum_one hs (fun j ↦ hne (G.edgeIndex j))
  exact ⟨hv, he, fun j ↦ ⟨(h j).1, (h j).2, (wall_frame X d _).mp (hc j)⟩⟩

/-- Each retained wall is realized by an actual one-sheeted support in the requested class. -/
theorem realized (X : SurfaceTarget) (d : Direction X) (t : Fin 3) (h : Active X d t) :
    (FixedGraphSupport.singleCover (fan X) (wall X t) 1 false).degree = generator X d := by
  rw [FixedGraphSupport.degree_singleCover]
  change 1 • ((fan X).edges (wall X t)).curve = _
  rw [one_smul]
  exact h

/-- The tangent character of the oriented invariant curve indexed by `t`. -/
def tangent (X : SurfaceTarget) (t : Fin 3) : Coefficient :=
  character ((fan X).edges (wall X t)).weight

/-- The character of the actual oriented edge is the gap at the node end minus
the gap at the retained end, divided by the degree of the anticanonical divisor. -/
theorem tangent_gap (X : SurfaceTarget) (d : Direction X) (t : Fin 3) (h : Active X d t) :
    tangent X t = gap X d ((presentation X).pairs t).left ((presentation X).pairs t).right := by
  cases X <;> fin_cases d <;> fin_cases t <;> try exact absurd h (by decide +kernel)
  all_goals norm_num [tangent, fan, wall, character, gap, request, energy, presentation,
    PlaneQuantumPairs.presentation, PlaneQuantumPairs.pairs,
    BlowupQuantumIdempotents.OneBlowup.presentation, BlowupQuantumIdempotents.OneBlowup.pairs,
    BlowupQuantumIdempotents.TwoBlowups.presentation, BlowupQuantumIdempotents.TwoBlowups.pairs,
    CurveReplay.Plane.tables, CurveReplay.OneBlowup.tables, CurveReplay.TwoBlowups.tables,
    SurfaceFrames.Plane.request, SurfaceFrames.OneBlowup.request, SurfaceFrames.TwoBlowups.request,
    EquivariantCalibrationData.Plane.energy, EquivariantCalibrationData.OneBlowup.energy,
    EquivariantCalibrationData.TwoBlowups.energy,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

theorem weight_inactive (X : SurfaceTarget) (d : Direction X) (t : Fin 3) (h : ¬ Active X d t) :
    (presentation X).weights d t = 0 := by
  cases X <;> fin_cases d <;> fin_cases t <;> first | rfl | exact (h (by decide +kernel)).elim

private def flagVector : (X : SurfaceTarget) → Fin 3 → Fin 2 → ℤ
  | .plane => ![![0,1],![1,0],![1,-1]]
  | .hirzebruchOne => ![![1,-1],![0,-1],![-1,0]]
  | .blowupTwo => ![![1,-1],![0,1],![1,0]]

private def transverseVector : (X : SurfaceTarget) → Fin 3 → Fin 2 → ℤ
  | .plane => ![![1,0],![0,1],![0,-1]]
  | .hirzebruchOne => ![![0,1],![1,-1],![-1,1]]
  | .blowupTwo => ![![0,1],![-1,0],![-1,1]]

private def normalDegree : (X : SurfaceTarget) → Fin 3 → ℤ
  | .plane => fun _ ↦ 1
  | .hirzebruchOne => ![-1,0,0]
  | .blowupTwo => fun _ ↦ -1

private theorem fan_characters (X : SurfaceTarget) (t : Fin 3) :
    let edge := (fan X).edges (wall X t)
    edge.weight = flagVector X t ∧
      CurveConventionCertificate.edgeWeight (fan X) edge.source edge.normalSource =
        transverseVector X t ∧ edge.normalDegree = normalDegree X t := by
  cases X <;> revert t <;> decide +kernel

theorem tangent_ne_zero (X : SurfaceTarget) (t : Fin 3) : tangent X t ≠ 0 := by
  rw [tangent, (fan_characters X t).1]
  cases X <;> fin_cases t <;>
    norm_num [flagVector, character, Matrix.cons_val_two, ← sub_eq_add_neg,
      x_ne_zero, y_ne_zero, x_sub_y_ne_zero]

private theorem negative_edge (w n : Coefficient) (hw : w ≠ 0) :
    SurfaceLocalizationEdge.factor? 1 w n (-1) = some (-1 / w^2) := by
  have hn : SurfaceLocalizationEdge.normal? w n (Int.negSucc 0) = some 1 := by
    simp only [SurfaceLocalizationEdge.normal?, Fin.prod_univ_zero]
  change SurfaceLocalizationEdge.normal? w n (-1) = some 1 at hn
  simp [SurfaceLocalizationEdge.factor?, hw, hn]

private theorem fiber_edge (w n : Coefficient) (hw : w ≠ 0) (hn : n ≠ 0) :
    SurfaceLocalizationEdge.factor? 1 w n 0 = some (-1 / w^2 / n) := by
  have hh : SurfaceLocalizationEdge.normal? w n 0 = some n⁻¹ := by
    simp [SurfaceLocalizationEdge.normal?, hn]
  simp [SurfaceLocalizationEdge.factor?, hw, hh, div_eq_mul_inv]

private theorem line_edge (w n : Coefficient) (hw : w ≠ 0) (hn : n ≠ 0) (hnw : n - w ≠ 0) :
    SurfaceLocalizationEdge.factor? 1 w n 1 = some (-1 / w^2 / (n*(n-w))) := by
  have hh : SurfaceLocalizationEdge.normal? w n 1 = some (n*(n-w))⁻¹ := by
    simp [SurfaceLocalizationEdge.normal?, Fin.prod_univ_two, hn, hnw]
  simp [SurfaceLocalizationEdge.factor?, hw, hh, div_eq_mul_inv]

/-- The deformation and obstruction factor for the single sheet is the primitive
three-point edge weight times its outgoing tangent. The fan supplies the normal
degree and both characters independently of the three-point coefficient. -/
theorem deformation (X : SurfaceTarget) (d : Direction X) (t : Fin 3) (h : Active X d t) :
    SurfaceLocalizationEdge.atEdge? (fan X) (wall X t) 1 =
      some ((presentation X).weights d t * tangent X t) := by
  classical
  obtain ⟨hw, hn, ha⟩ := fan_characters X t
  rw [SurfaceLocalizationEdge.atEdge?, tangent, hw, hn, ha]
  have hnegx : -x ≠ 0 := neg_ne_zero.mpr x_ne_zero
  have hnegy : -y ≠ 0 := neg_ne_zero.mpr y_ne_zero
  have hnxpy : -x + y ≠ 0 := by simpa only [add_comm (-x), ← sub_eq_add_neg] using y_sub_x_ne_zero
  have ht : -y - (x-y) ≠ 0 := by rwa [show -y - (x-y) = -x by ring]
  cases X <;> fin_cases d <;> fin_cases t <;> try exact absurd h (by decide +kernel)
  all_goals norm_num [character,
    flagVector, transverseVector, normalDegree, presentation, PlaneQuantumPairs.presentation,
    PlaneQuantumPairs.weights, BlowupQuantumIdempotents.OneBlowup.presentation,
    BlowupQuantumIdempotents.OneBlowup.weights, BlowupQuantumIdempotents.TwoBlowups.presentation,
    BlowupQuantumIdempotents.TwoBlowups.weights, Matrix.cons_val_two, ← sub_eq_add_neg,
    negative_edge, fiber_edge, line_edge, x_ne_zero, y_ne_zero, x_sub_y_ne_zero,
    y_sub_x_ne_zero, hnegx, hnegy, hnxpy, ht]
  all_goals field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring

end AxiomaticGW.GKM.PrimitiveCalibrationEdges
