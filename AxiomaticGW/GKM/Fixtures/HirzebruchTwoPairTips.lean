/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPowerRows

/-! # Moving cotangents from labelled exceptional incidences

A moving marking is alone on a genus-zero end of valence one. Its
cotangent is the negative of the outgoing tangent divided by the sheet
number. Extract these factors from the original labels before acting
with the powers at the remaining, stable vertices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open SingleCoverInventory (Incidence)

/-- Endpoint and sheet number at a moving tip, using the one-based archive label. -/
def tip? (r : Bool) (row : Incidence) (j : Fin 2) : Option (Bool × ℕ) := do
  let v ← row.1.zipIdx.find? fun v ↦ decide (v.1.1 = 0 ∧ v.1.2.2 = [j.val + 1])
  let [e] := row.2.filter fun e ↦ decide (v.2 = e.1 ∨ v.2 = e.2.1) | none
  return (v.1.2.1 == (if r then 3 else 1), e.2.2)

/-- The unit factor at a stable marking leaves its cotangent on the source. -/
def tipFactor (r : Bool) (w : Coefficientˣ) (row : Incidence) (j : Fin 2) : Coefficient :=
  match tip? r row j with
  | none => 1
  | some (p, k) => (if p then -(w : Coefficient) else w) / k

/-- Keep precisely those powers that belong to stable components. -/
def retained (r : Bool) (row : Incidence) (d : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![if (tip? r row 0).isSome then 0 else d 0, if (tip? r row 1).isSome then 0 else d 1]

private def addresses : Fin 20 → Option (Bool × ℕ) × Option (Bool × ℕ) :=
  let half := some (false, 2)
  let back := some (true, 1)
  let leaf := some (false, 1)
  let stable := (none, none)
  ![stable, (none, half), (half, none), stable,
    stable, stable, (none, back), stable, stable, (none, back), (back, none), (back, none), stable,
    stable, (none, leaf), (leaf, none), stable, (leaf, leaf), stable, stable]

private theorem addresses_eq (r : Bool) (i : Fin 20) :
    (tip? r (incidence r i) 0, tip? r (incidence r i) 1) = addresses i := by
  decide +kernel +revert

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Read off both moving cotangents from the labelled graph itself. -/
theorem powerTerm_tips (w : Coefficientˣ) (r : Bool) (i : Fin 20) (d : Fin 2 → ℕ)
    (a : ActivePowers) :
    let row := incidence r i
    powerTerm U F N P w d i a =
      (tipFactor r w row 0 ^ d 0 * tipFactor r w row 1 ^ d 1) •
        powerTerm U F N P w (retained r row d) i a := by
  intro row
  have h := addresses_eq r i
  change (tip? r row 0, tip? r row 1) = addresses i at h
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj (show (tip? r row 0, tip? r row 1) =
    ((addresses i).1, (addresses i).2) from h)
  have hd : ![d 0, d 1] = d := by funext j; fin_cases j <;> rfl
  have u₀ : Function.update ![0, d 1] 0 0 = Function.update d 0 0 := by
    funext j; fin_cases j <;> rfl
  have u₁ : Function.update ![d 0, 0] 1 0 = Function.update d 1 0 := by
    funext j; fin_cases j <;> rfl
  simp only [tipFactor, retained, h₀, h₁]
  clear h₀ h₁ h
  -- Reduce the literal slot and the two marking indices in each finite table.
  fin_cases i <;>
    simp +decide [addresses, hd, u₀, u₁, pole, powerTerm, splitPowerTerm, tailPowerTerm,
      starRetainedPowerTerm, starDistinctPowerTerm, smul_smul,
      mul_comm ((0 : Coefficient) ^ d 0) ((-(w : Coefficient)) ^ d 1)]

/-- Factor both moving characters out of the sum, with all original coefficients. -/
theorem powerRow_tips (terms : Raw) (r : Bool) (i : Fin 20) (d : Fin 2 → ℕ) :
    let row := incidence r i
    powerRow U F N P terms r i d =
      (tipFactor r (wallWeight r) row 0 ^ d 0 * tipFactor r (wallWeight r) row 1 ^ d 1) •
        powerRow U F N P terms r i (retained r row d) := by
  intro row
  unfold powerRow
  rw [List.smul_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [powerTerm_tips, Function.comp_apply, smul_comm]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
