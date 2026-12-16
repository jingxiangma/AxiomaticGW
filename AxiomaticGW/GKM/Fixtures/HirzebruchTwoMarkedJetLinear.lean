/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EquivariantCoefficients
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.Fixtures.HodgeDegreeOneRealization
public import AxiomaticGW.GKM.GiventalNovikovDivisorWeights

/-! # The four one-marked genus-two divisor weights at twice the exceptional class

The inverse metric cancels the vertex norm in the retained Novikov window.
All products still convolve the full curve coefficients. Only the ordered
loop has a branch symmetry, since the marking distinguishes the two elliptic
components of the separating graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedJetLinear

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow (double_mem)
open HodgeDegreeOneRealization (stable rawGraph1_eq_psi rawGraph2_eq_kappa
  rawGraph3_eq_loop rawGraph4_eq_left)
open AdmcyclesHodgeStrataCandidates (rawGraph1 rawGraph2 rawGraph3 rawGraph4)
open GiventalNovikovEdge (project laws)
open Matrix

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "π" => project D 2

variable {g h u : Fin 4 → Series} {P Q η : Mat} {N : ℕ}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D 2 N g h R T)
    (hn : 1 ≤ N)

include jet in
private theorem cancel (i : Fin 4) : π (g i) * π (h i) = 1 :=
  (mul_comm ..).trans ((laws jet).reciprocal i)

include jet in
private theorem handles (i : Fin 4) : π (g i) * π (h i) ^ 2 = π (h i) := by
  rw [sq, ← mul_assoc, cancel jet, one_mul]

private theorem retained {x y : Series} (he : π x = π y) : x β = y β :=
  (GiventalNovikovJet.quotient_eq_iff D 2 x y).mp he β double_mem

include hn

/-- The single external cotangent has the negative first inverse-leg correction. -/
theorem psi (a : Fin 4 → Series) :
    frame.surfaceTermWeight jet β double_mem rawGraph1 (fun _ ↦ a) =
      -((∑ i, ∑ k, h i * R 1 i k * (P *ᵥ a) k) β) := by
  have col : rawGraph1 = TautologicalStratum.oneVertex 2 (Fin 1) stable 0
      (fun t ↦ if t = 0 then 1 else 0) := by
    simp only [rawGraph1_eq_psi, TautologicalStratum.fundamental,
      TautologicalStratum.addLegPsi_oneVertex, ← Pi.zero_def, zero_add,
      Subsingleton.elim (α := Fin 1) _ 0, if_true]
  rw [col, frame.surface_psi_divisor_weight jet β double_mem hn]
  have empty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [empty, Finset.prod_empty, mul_one, mul_neg, Finset.sum_neg_distrib]
  apply congrArg Neg.neg
  apply retained
  simp only [map_sum, map_mul, map_pow, handles jet]
  simp only [Finset.mul_sum, mul_assoc]

/-- A forgotten cotangent of power two contributes the submitted second translation. -/
theorem kappa (a : Fin 4 → Series) :
    frame.surfaceTermWeight jet β double_mem rawGraph2 (fun _ ↦ a) =
      (∑ i, h i * T 2 i * (P *ᵥ a) i) β := by
  rw [rawGraph2_eq_kappa, TautologicalStratum.kappaGenerator,
    frame.surface_kappa_divisor_weight jet β double_mem hn]
  apply retained
  simp only [Fin.prod_univ_one, map_sum, map_mul, map_pow, handles jet]

/-- The raw nonseparating gluing retains half of the diagonal bivector. -/
theorem irr (a : Fin 4 → Series) :
    frame.surfaceTermWeight jet β double_mem rawGraph3 (fun _ ↦ a) =
      (∑ i, h i * R 1 i i * (P *ᵥ a) i) β / 2 := by
  rw [rawGraph3_eq_loop]
  change frame.surfaceTermWeight jet β double_mem
    (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr stable)).stratum
    (fun _ ↦ a) = _
  rw [frame.surface_loop_divisor_weight jet β double_mem hn, map_inv₀, map_ofNat,
    ← div_eq_mul_inv]
  apply congrArg (· / 2)
  apply retained
  simp only [Fin.prod_univ_one, pow_one, map_sum, map_mul, cancel jet, one_mul]

/-- The marked side is the first endpoint. The opposite colour is summed
without a second orientation or a symmetry divisor. -/
theorem sep (a : Fin 4 → Series) :
    frame.surfaceTermWeight jet β double_mem rawGraph4 (fun _ ↦ a) =
      (∑ i, ∑ k, h i * R 1 k i * (P *ᵥ a) i) β := by
  have s : StableArity 1 (Option (Fin 1)) := by unfold StableArity; decide
  have t : StableArity 1 (Option (Fin 0)) := by unfold StableArity; decide
  rw [rawGraph4_eq_left]
  change frame.surfaceTermWeight jet β double_mem
    ((GiventalNodeFactorization.bridge s t).stratum.relabel
      (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)) (fun _ ↦ a) = _
  rw [frame.surface_separating_divisor_weight jet β double_mem hn,
    if_neg (by decide), Nat.cast_one, inv_one, map_one, mul_one]
  apply retained
  simp only [Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty,
    pow_one, map_sum, map_mul, cancel jet, one_mul, mul_one]

/-- In column `j`, the opposite index of the loop acts on the moving leg. -/
theorem psi_entry (j : Fin 4) :
    frame.surfaceTermWeight jet β double_mem rawGraph1 (fun _ ↦ Pi.single j 1) =
      -((∑ i, ∑ k, h i * R 1 i k * P k j) β) := by
  simp only [psi frame jet hn, mulVec_single_one, col_apply]

/-- The unit translation and the submitted basis column have the same colour. -/
theorem kappa_entry (j : Fin 4) :
    frame.surfaceTermWeight jet β double_mem rawGraph2 (fun _ ↦ Pi.single j 1) =
      (∑ i, h i * T 2 i * P i j) β := by
  simp only [kappa frame jet hn, mulVec_single_one, col_apply]

/-- The loop coefficient of a flat basis vector uses the diagonal of the jet. -/
theorem irr_entry (j : Fin 4) :
    frame.surfaceTermWeight jet β double_mem rawGraph3 (fun _ ↦ Pi.single j 1) =
      (∑ i, h i * R 1 i i * P i j) β / 2 := by
  simp only [irr frame jet hn, mulVec_single_one, col_apply]

/-- The marked colour indexes the restriction matrix and the raised flag. -/
theorem sep_entry (j : Fin 4) :
    frame.surfaceTermWeight jet β double_mem rawGraph4 (fun _ ↦ Pi.single j 1) =
      (∑ i, ∑ k, h i * R 1 k i * P i j) β := by
  simp only [sep frame jet hn, mulVec_single_one, col_apply]

end AxiomaticGW.GKM.HirzebruchTwoMarkedJetLinear
