/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopCubicCorrection
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicWeights

/-! # The quadratic Hodge correction on a separating elliptic component

Only the marked side has room for a degree-two Hodge expression. After
attaching the unmarked elliptic leaf its fourteen surviving coefficients
are the same for every slot, up to the diagonal square and the constant
of the forgotten leaf. Seven archived cubic relations suffice.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicCorrection

open EquivariantCoefficients (Coefficient)
open GenusTwoClassicalCubicRows (columns rows)
open RelationCertificate
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedSepCubicWeights (coeff)
open HirzebruchTwoMarkedLoopCubicCorrection (transfer)
open StrataModule (basis)

/-- The two-marked elliptic quadratic Bernoulli coefficients after
attaching the fundamental leaf, with the diagonal square factored out. -/
def residual : Coordinates 49 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, -1, -1, 0, 0, 1/2, 1, 1/2, 1, -1/2,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1/2, 0, -1/2, -1/2, -1/2, 0, 1/2, 1/2,
    0, 0, 0, 0, 0, 0]

/-- The sparse witness uses the original row positions, without rescaling. -/
def witness : Certificate 45 := ⟨fun j ↦
  if j = 7 ∨ j = 11 then 1/30 else
  if j = 8 ∨ j = 12 ∨ j = 37 then -1/30 else
  if j = 28 then 1/60 else
  if j = 38 then -17/150 else 0⟩

/-- Check all forty-nine coordinates against the original PPZ rows. -/
theorem checked : check rows residual witness = true := by decide +kernel

/-- Slots 8 and 9 have a forgotten leaf, contributing the section and κ₀.
Slot 11 has two nodes already and therefore no quadratic term. -/
def factor (r : Bool) : Fin 6 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  let t := transverse r
  let u := transverse (!r)
  let p := -(u / (w * t)) / 12
  let q := t / (w * u) / 12
  ![p ^ 2, -2 * w⁻¹ * p ^ 2, -3 * w⁻¹ * q ^ 2, q ^ 2, 0, q ^ 2]

/-- The full graph expansion in each separating slot. -/
def fullCoeff (r : Bool) (i : Fin 6) (j : Fin 49) : Coefficient :=
  coeff r i j + factor r i * (residual j : Coefficient)

variable {X : SurfaceTarget} {C : StableCurveCohomology Coefficient}
    {F : CurveClassCohFT Coefficient (BlowupQuantumIdempotents.Index X → Coefficient)
      X.Curve X.effective C}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (G : PrimitiveCubicRealization.Geometry X F P I)

/-- Restoring the raw coefficients preserves the realized class in each slot. -/
theorem sum_eq {Z : StrataRealization C 2 (Fin 1)}
    (hA : MarkedProjectorComparison.Compatible G Z) (r : Bool) (i : Fin 6) :
    ∑ j, fullCoeff r i j • Z.map (basis (columns j)) =
      ∑ j, coeff r i j • Z.map (basis (columns j)) := by
  simp only [fullCoeff, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    transfer G hA residual witness checked, smul_zero, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicCorrection
