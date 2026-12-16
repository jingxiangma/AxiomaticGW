/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedPrecision
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTails

/-! # Precision of the complete marked packet at twice the exceptional class

Only the final tail order has no remaining cotangent factor. Keep its
two primary contributions explicit. The other terms, including the
double-class ancestor, can be computed from the normalized cubic jet.
The comparison here is between graph packets, before interpreting their
coefficients as virtual classes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedPacket

open EquivariantCoefficients HirzebruchTwoWindow HirzebruchTwoTransport
open HirzebruchTwoMarkedTails (combine)
open GiventalNovikovJet (Certified)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "st" => GenusTwoLocalizationClass.stable 1

variable {g h u : Fin 4 → Series} {R Y : ℕ → Mat} {T U : ℕ → Fin 4 → Series}
    {P Q η : Mat} {N : ℕ} {C : StableCurveCohomology Coefficient}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : Certified D 2 N g h Y U)
    (Z : StrataRealization C 2 (Fin 1)) (ψ : PsiClasses C)
    (a : Fin 4 → Coefficient)

local notation "test" => ψ.monomial 2 (Fin 1) st

/-- Both ordered positive-tail splittings, evaluated with the given jet. -/
def tail (k : ℕ) : C.H 2 (Fin 1) :=
  frame.flatTensor jet 0 zero_mem 2 Z (fun _ ↦ allCalibration (k+1) β a) +
    frame.flatTensor jet ε exceptional_mem 2 Z (fun _ ↦ allCalibration (k+1) ε a)

/-- The full one-marked class for the stable packet recursion. -/
def full (r : ℕ) : C.H 2 (Fin 1) :=
  combine ψ r (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a))
    (tail frame jet Z a)

/-- Use the externally supplied final tail at the unique untested order. -/
def completed (r : ℕ) (last : C.H 2 (Fin 1)) : C.H 2 (Fin 1) :=
  combine ψ r (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a))
    (fun k ↦ if k+1 = r then last else tail frame jet Z a k)

/-- Integrating the assembled class agrees with the existing recursive
packet evaluator for every power at sufficient jet order. -/
theorem integrate_full (I : StableCurveIntegration C) (hd : StableArity.dimension 2 (Fin 1) ≤ N)
    (r : ℕ) :
    I.integrate 2 (Fin 1) st (full frame jet Z ψ a r) =
      PacketDescendant.descendant frame jet st Z ψ I allCalibration hd β double_mem
        (fun _ ↦ r) (fun _ ↦ a) := by
  let A (b : (X).Curve) (d : Fin 1 → ℕ) (v : Fin 1 → Fin 4 → Coefficient) :=
    if hb : b ∈ (D).bounded 2 then
      PacketDescendant.ancestor frame jet st Z ψ I b hb d v else 0
  let f (k : ℕ) := CurveClassCohFT.transferPower D allCalibration 0 A k β
    (fun _ ↦ r-k) (fun _ ↦ a)
  have step (k : ℕ) (hk : k < r) : f (k+1) - f k =
      I.integrate 2 (Fin 1) st (tail frame jet Z a k * test (fun _ ↦ r-1-k)) := by
    let term (p : (X).Curve × (X).Curve) :=
      A p.1 (fun _ ↦ r-1-k) (fun _ ↦ allCalibration (k+1) p.2 a)
    have ht : (∑ p : ↥((D).positiveTailSplittings β), term p.val) =
        term (0, β) + term (ε, ε) := by
      rw [Finset.sum_coe_sort, double_positive, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [f, CurveClassCohFT.transferPower, Function.update_eq_const_of_subsingleton,
      show r-(k+1) = r-1-k by omega, show r-1-k+1 = r-k by omega]
    change f k + (∑ p : ↥((D).positiveTailSplittings β), term p.val) - f k = _
    rw [add_sub_cancel_left, ht]
    simp only [term, A, dif_pos zero_mem, dif_pos exceptional_mem, tail, add_mul, map_add,
      GiventalNovikovFrame.Certified.flatTensor_apply, PacketDescendant.ancestor]
  have first : f 0 = I.integrate 2 (Fin 1) st
      (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a) * test (fun _ ↦ r)) := by
    simp only [f, CurveClassCohFT.transferPower, Nat.sub_zero, A, dif_pos double_mem,
      GiventalNovikovFrame.Certified.flatTensor_apply, PacketDescendant.ancestor]
  simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
    Finset.toList_singleton, CurveClassCohFT.reduceWith]
  have last : f r = CurveClassCohFT.transferPower D allCalibration 0 A r β 0 (fun _ ↦ a) := by
    simp only [f, Nat.sub_self, Pi.zero_def]
  rw [← last, Finset.eq_sum_range_sub f r, first, full, combine, map_add, map_sum]
  congr 1
  rw [Finset.sum_congr (s₂ := Finset.range r) rfl (fun k hk ↦ step k (Finset.mem_range.mp hk))]
  apply Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
  intro k hk hout
  rw [Finset.mem_range] at hk
  simp only [Finset.mem_Ico, hk, and_true, not_le] at hout
  have hz := C.eq_zero_of_dimension_lt 2 (Fin 1) st (r-1-k) (test (fun _ ↦ r-1-k))
    (by simpa only [Fin.sum_univ_one] using ψ.monomial_degree 2 (Fin 1) st (fun _ ↦ r-1-k))
    (by change 4 < r-1-k; omega)
  rw [hz, mul_zero, map_zero]

variable (c : Certified D 2 3 g h R T) (hn : 3 ≤ N)
    {H : Fin 4 → Fin 4 → (X).Curve → Coefficient} {eigen : Fin 4 → (X).Curve → Coefficient}
    (hH : ∀ i j, H i j 0 = 0) (he : ∀ i j, i ≠ j → eigen i 0 ≠ eigen j 0)
    (hR : Connection H eigen R) (hdR : Diagonal H R)
    (hY : Connection H eigen Y) (hdY : Diagonal H Y)
    (hz : ∀ k ≤ 3, ∀ i j, R k i j 0 = Y k i j 0)

include hn hH he hR hdR hY hdY hz

/-- At every positive power the cubic packet, completed only at the last
tail order, is equal as a class to the packet of the higher solution. -/
theorem completed_eq_full (r : ℕ) (hr : 0 < r) :
    completed frame c Z ψ a r (tail frame jet Z a (r-1)) = full frame jet Z ψ a r := by
  have agree := marked_mul_psi (C := C) frame c jet hn hH he hR hdR hY hdY hz
  rw [completed, full, combine, combine,
    agree β double_mem Z (fun _ ↦ a) ψ r hr]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨_, hkr⟩ := Finset.mem_Ico.mp hk
  split
  · next heq => rw [show r-1 = k by omega]
  · next hne =>
      have pos : 0 < r-1-k := by omega
      rw [tail, tail, add_mul, add_mul, agree 0 zero_mem Z _ ψ _ pos,
        agree ε exceptional_mem Z _ ψ _ pos]

/-- The case of a dimension-sufficient extension computes the existing
stable packet evaluator using the cubic plus the two final primaries. -/
theorem integrate_completed (I : StableCurveIntegration C)
    (hd : StableArity.dimension 2 (Fin 1) ≤ N) (r : ℕ) (hr : 0 < r) :
    I.integrate 2 (Fin 1) st (completed frame c Z ψ a r (tail frame jet Z a (r-1))) =
      PacketDescendant.descendant frame jet st Z ψ I allCalibration hd β double_mem
        (fun _ ↦ r) (fun _ ↦ a) := by
  rw [completed_eq_full frame jet Z ψ a c hn hH he hR hdR hY hdY hz r hr,
    integrate_full frame jet Z ψ a I hd r]

end AxiomaticGW.GKM.HirzebruchTwoMarkedPacket
