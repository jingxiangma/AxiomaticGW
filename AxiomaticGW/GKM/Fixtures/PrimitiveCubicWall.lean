/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationEdges
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicVertex
public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDiagonal

/-! # A marked primitive graph with two endpoints

Orient each cover so the marked vertex has index zero. Reversing the
orientation changes the sign of the outgoing character and exchanges
the two tangent frames. Each placement uses the actual fan table.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicWall

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open PrimitiveCalibrationEdges (fan wall wall_endpoints tangent)
open CurveConventionCertificate (character)
open BlowupQuantumIdempotents (Index)
open ExceptionalGenusTwoVertexValues (seed)
open SurfaceLocalizationVertex
open PrimitiveCubicVertex (normalized)

variable (X : SurfaceTarget) (t : Fin 3)

/-- Characters in the order used by the imported fan table. -/
def weight (i : Index X) (k : Fin 2) : Coefficient :=
  character ((fan X).tangent i k)

/-- The ordered fan and the state packet may interchange the two tangent directions. -/
theorem frame (i : Index X) :
    (request X).tangentSum i = weight X i 0 + weight X i 1 ∧
    (request X).euler i = weight X i 0 * weight X i 1 := by
  rw [(EllipticClassicalDiagonal.tangent_frame X i).1,
    (EllipticClassicalDiagonal.tangent_frame X i).2]
  have he : (weight X i 0 = EllipticClassicalDiagonal.tangent X i 0 ∧
      weight X i 1 = EllipticClassicalDiagonal.tangent X i 1) ∨
      (weight X i 0 = EllipticClassicalDiagonal.tangent X i 1 ∧
      weight X i 1 = EllipticClassicalDiagonal.tangent X i 0) := by
    cases X
    · exact (CurveReplay.Plane.accepted.tangent_eq i).imp
        (And.imp (congrArg character) (congrArg character))
        (And.imp (congrArg character) (congrArg character))
    · exact (CurveReplay.OneBlowup.accepted.tangent_eq i).imp
        (And.imp (congrArg character) (congrArg character))
        (And.imp (congrArg character) (congrArg character))
    · exact (CurveReplay.TwoBlowups.accepted.tangent_eq i).imp
        (And.imp (congrArg character) (congrArg character))
        (And.imp (congrArg character) (congrArg character))
  rcases he with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h, k]
  · exact ⟨rfl, rfl⟩
  · exact ⟨add_comm _ _, mul_comm _ _⟩

/-- The two signed flags are members of the ordered tangent frames. -/
theorem flags :
    let p := (presentation X).pairs t
    let w := tangent X t
    (w = weight X p.left 0 ∨
      w = weight X p.left 1) ∧
    (-w = weight X p.right 0 ∨
      -w = weight X p.right 1) := by
  have hv (Y : SurfaceTarget) (k : Fin 3) :
      let p := (presentation Y).pairs k
      let e := ((fan Y).edges (wall Y k)).weight
      (e = (fan Y).tangent p.left 0 ∨ e = (fan Y).tangent p.left 1) ∧
      (-e = (fan Y).tangent p.right 0 ∨ -e = (fan Y).tangent p.right 1) := by
    cases Y <;> revert k <;> decide +kernel
  have hn (w : Fin 2 → ℤ) : -character w = character (-w) := by
    simp only [character, Pi.neg_apply, Int.cast_neg]
    ring
  dsimp only
  simp only [tangent, weight, hn]
  exact ⟨(hv X t).1.imp (congrArg character) (congrArg character),
    (hv X t).2.imp (congrArg character) (congrArg character)⟩

/-- The GKM graph has one unramified cover and distinct fixed-point images. -/
def support (b : Bool) : FixedGraphSupport (fan X) 2 1 :=
  FixedGraphSupport.singleCover (fan X) (wall X t) 1 b

/-- Image of the marked vertex, with `true` indicating the right endpoint. -/
def point (b : Bool) : Index X :=
  if b then ((presentation X).pairs t).right else ((presentation X).pairs t).left

/-- Outgoing tangent at the marked vertex. -/
def outgoingWeight (b : Bool) : Coefficient :=
  if b then -tangent X t else tangent X t

theorem images (b : Bool) :
    (support X t b).image 0 = point X t b ∧ (support X t b).image 1 = point X t (!b) := by
  obtain ⟨hl, hr, _⟩ := wall_endpoints X t
  cases b <;> simp only [support, FixedGraphSupport.singleCover, point, Bool.false_eq_true,
    if_false, if_true, Bool.not_true, Bool.not_false, Matrix.cons_val_zero,
    Matrix.cons_val_one, hl, hr, and_self]

theorem weights (b : Bool) :
    outgoing (support X t b) (0,0) = outgoingWeight X t b ∧
    outgoing (support X t b) (0,1) = -outgoingWeight X t b := by
  have hn : ((fan X).edges (wall X t)).target ≠ ((fan X).edges (wall X t)).source := by
    obtain ⟨hl, hr, h⟩ := wall_endpoints X t
    rw [hl, hr]
    exact h.symm
  cases b <;> simp only [outgoing, support, FixedGraphSupport.singleCover,
    outgoingWeight, tangent, Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, hn, PNat.val_ofNat, Nat.cast_one, div_one, neg_neg, and_self]

/-- The first entry is the genus at the marked point, the second the remaining genus. -/
def genera (g : Fin 3) : Fin 2 → ℕ := ![g.val, g.rev.val]

/-- Use the indexed native vertex with its own Euler factor. -/
def vertex? (b : Bool) (g : Fin 3) (k : Fin 2) : Option Coefficient :=
  (atVertex? (support X t b) (genera g) (fun _ : Fin 1 ↦ 0) 1 k seed).map
    (fun z ↦ (request X).euler ((support X t b).image k) * z)

private theorem factor_at (b : Bool) (g : Fin 3) (k : Fin 2) (i : Index X)
    (w : Coefficient) (l : Fin 3) (m : Bool) (hi : (support X t b).image k = i)
    (hw : outgoing (support X t b) (0, k) = w) (hl : genera g k = l.val)
    (hm : powersAt (fun _ : Fin 1 ↦ 0) 1 k = if m then [1] else [])
    (hf : w = weight X i 0 ∨ w = weight X i 1) :
    vertex? X t b g k = some (normalized l m w) := by
  classical
  have hk : flagsAt (support X t b) k = [(0, k)] := by fin_cases k <;> rfl
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq, (frame X i).2] at he
  rw [vertex?, atVertex?, hk, List.map_singleton, hw, hi, hl, hm, (frame X i).2]
  exact PrimitiveCubicVertex.factor l m _ _ w
    (left_ne_zero_of_mul he) (right_ne_zero_of_mul he) hf

/-- The native factors, with the marked and unmarked powers in their original places. -/
theorem vertices (b : Bool) (g : Fin 3) :
    vertex? X t b g 0 = some (normalized g true (outgoingWeight X t b)) ∧
    vertex? X t b g 1 = some (normalized g.rev false (-outgoingWeight X t b)) := by
  constructor
  · apply factor_at X t b g 0 _ _ _ true (images X t b).1 (weights X t b).1 rfl rfl
    cases b
    · exact (flags X t).1
    · exact (flags X t).2
  · apply factor_at X t b g 1 _ _ _ false (images X t b).2 (weights X t b).2 rfl rfl
    cases b
    · exact (flags X t).2
    · rw [show outgoingWeight X t true = -tangent X t from rfl, neg_neg]
      exact (flags X t).1

end AxiomaticGW.GKM.PrimitiveCubicWall
