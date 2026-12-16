/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTransport
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
import AxiomaticGW.GKM.GiventalNovikovRestriction
import AxiomaticGW.GKM.GiventalUnitTranslation

/-! # From the normalized cubic loop to the flat tensor on the energy-two window

For two certified jets on the same moving frame, uniqueness of the loop
determines the quartic unit translation. The resulting surface tensors agree
through dimension three. Passing through the full coefficient quotient keeps
the exceptional-exceptional splitting in the twice-exceptional coefficient.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoTransport

open EquivariantCoefficients
open GiventalNovikovEdge (inverseLeg project)
open GiventalNovikovJet (Certified quotient_eq_iff)
open GiventalUnitTranslation (translation_add_inverseLeg)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series

variable {g h : Fin 4 → Series} {R Y : ℕ → Mat} {T U : ℕ → Fin 4 → Series}
    (c : Certified D 2 3 g h R T) (other : Certified D 2 3 g h Y U)
    (loop : ∀ b ∈ (D).bounded 2, ∀ k ≤ 3, ∀ i j, R k i j b = Y k i j b)

include c other loop

/-- The unit equation determines every retained translation coefficient
through order four from the bounded loop equality. -/
theorem translation_of_loop (b : (X).Curve) (hb : b ∈ (D).bounded 2)
    (k : ℕ) (hk : k ≤ 4) (i : Fin 4) :
    T k i b = U k i b := by
  cases k with
  | zero => exact (c.translation_zero i b hb).trans (other.translation_zero i b hb).symm
  | succ k =>
    have h₃ : k ≤ 3 := Nat.le_of_succ_le_succ hk
    have leg (j : Fin 4) : project D 2 (R k j i) = project D 2 (Y k j i) :=
      (quotient_eq_iff D 2 _ _).mpr fun a ha ↦ loop a ha k h₃ j i
    have hT := translation_add_inverseLeg c k h₃ i
    have hU := translation_add_inverseLeg other k h₃ i
    simp only [inverseLeg, leg] at hT hU
    exact (quotient_eq_iff D 2 _ _).mp (add_right_cancel (hT.trans hU.symm)) b hb

/-- Equality in the original surface basis as multilinear maps on every
stable label set of dimension at most three, before integration. -/
theorem flatTensor_of_loop {P Q η : Mat} {u : Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (b : (X).Curve) (hb : b ∈ (D).bounded 2)
    {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S] {genus : ℕ}
    (st : StableArity genus S) (hd : StableArity.dimension genus S ≤ 3)
    (Z : StrataRealization C genus S) :
    frame.flatTensor c b hb genus Z = frame.flatTensor other b hb genus Z := by
  ext a
  rw [frame.flatTensor_apply, frame.flatTensor_apply]
  exact GiventalNovikovRestriction.surfaceClass_independent le_rfl frame frame c other
    b hb st hd hd (by intros; rfl) (by intros; rfl)
    (fun k hk i j a ha ↦ loop a ha k (hk.trans hd) i j)
    (fun k hk i a ha ↦ translation_of_loop c other loop a ha k (hk.trans (Nat.succ_le_succ hd)) i)
    (by intros; rfl) Z _ _ (by intros; rfl)

end AxiomaticGW.GKM.HirzebruchTwoTransport
