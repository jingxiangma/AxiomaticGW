/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedStrata

/-! # Resolving the normalized cubic action on a surface basis vector

Summing a row of the pure Taylor matrix acts on the flat unit at a forgotten
marking. Its product with the restriction column acts with the opposite sign
at the original marking. The ordered node retains both projector indices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicActionRows

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable)
open PrimitiveCubicAction (action vertex insertion)
open PrimitiveCubicExpansion (motion pureEntry pure_diagonal pure_off)
open PrimitiveCubicConnection (cubic_classical cubic_equation cubic_variation)
open PrimitiveCubicLoop (cubic)
open PrimitiveCubicMarkedStrata (entry)
open PrimitiveCubicVertexVariation (row)
open PrimitiveTaylorTranslation (offDiagonal)

variable (X : SurfaceTarget) (d : Fin (count X))
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (Z : StrataRealization CQ 2 (Fin 1))
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)

local notation "α" => direction X d
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "p" => P.psi 2 (Fin 1) (stable 1) 0
local notation "V" => vertex X F

/-- The flat-unit row acting on the extra marking before forgetting. -/
def forgotten (i : Index X) : C.H 2 (Fin 1) :=
  ∑ l : Fin 3, row X d i (l.val + 1) •
    PrimitiveCubicForget.translation P U (V i (stable 1).option) l

/-- The pure inverse-leg contribution before applying its minus sign. -/
def carried (i j : Index X) : C.H 2 (Fin 1) :=
  ∑ l ∈ Finset.range 3, entry X d i j (l + 1) • (p ^ (l + 1) * V i (stable 1))

/-- The marked elliptic component has color i. The other component has
color k and supplies the Euler factor raising the second index. -/
def nodes (j : Index X) : C.H 2 (Fin 1) :=
  ∑ i, ∑ k, ∑ l : Fin 3, (offDiagonal X α (l.val + 1) i k * (R i j * (request X).euler k)) •
    PrimitiveCubicNode.node P S (V i markedStable) (V k unmarkedStable) l

private theorem pair (i j k : Index X) :
    (if i = k then 0 else ∑ l, pureEntry X α (cubic X) l i k •
      insertion X F P I U S ((R).col j) i k l) =
      ∑ l : Fin 3, offDiagonal X α (l.val + 1) i k •
        insertion X F P I U S ((R).col j) i k l := by
  by_cases h : i = k
  · simp only [h, if_true, offDiagonal, zero_smul, Finset.sum_const_zero]
  simp only [if_neg h, pure_off X α _ (cubic_classical X) (cubic_equation X) _ i k h]

private theorem insertion_sum (i j : Index X) :
    (∑ k, if i = k then 0 else ∑ l, pureEntry X α (cubic X) l i k •
      insertion X F P I U S ((R).col j) i k l) =
    R i j • forgotten X d F P I U i - carried X d F P i j +
      ∑ k, ∑ l : Fin 3, (offDiagonal X α (l.val + 1) i k * (R i j * (request X).euler k)) •
        PrimitiveCubicNode.node P S (V i markedStable) (V k unmarkedStable) l := by
  simp only [pair]
  simp only [insertion, Matrix.col_apply, smul_add, smul_sub, ← mul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [add_left_inj]
  apply congrArg₂ (· - ·)
  · rw [Finset.sum_comm, forgotten, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul, row, ← Finset.sum_mul, ← mul_smul, mul_comm]
  · rw [Finset.sum_comm, carried, ← Fin.sum_univ_eq_sum_range]
    simp only [entry, Finset.sum_smul]

/-- The normalized diagonal contributes no cubic ambiguity. Every remaining
term is a motion, a forgotten or original marking, or an ordered node. -/
theorem decomposition (j : Index X) :
    action X α F P I U S Z L (cubic X) ((R).col j) =
    (∑ i, (motion X α ((R).col j) i • V i (stable 1) +
      R i j • forgotten X d F P I U i - carried X d F P i j)) + nodes X d F P I S j := by
  simp only [action, pure_diagonal, cubic_variation, PrimitiveCubicTransport.cubic_diagonal,
    mul_zero, zero_smul, add_zero]
  rw [nodes, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [insertion_sum, ← add_assoc, ← add_sub_assoc]

end AxiomaticGW.GKM.PrimitiveCubicActionRows
