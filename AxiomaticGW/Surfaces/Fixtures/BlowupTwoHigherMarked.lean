/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.GenusTwoSingletonTransferBound

/-! # Genus-two singletons and marked pairs at energies three and four on Bl₂

The common transfer bound supplies five singleton expressions in each of 25 classes.
After excluding previously covered support and divisor slices, the singletons and
their ordered string, dilaton and divisor reductions supply 1,162 distinct requests.
This counts the scope of the reduction independently of its numerical evaluation.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoHigherMarked
open SurfaceGenusTwo.SingletonTransfer
open SurfaceTarget (blowupTwo)

/-- Exactly 125 singleton queries supply these reductions, including exceptional point values. -/
theorem card_inputs :
    ((inputKeys blowupTwo).image (fun p ↦ request p.1 p.2)).card = 125 := by
  rw [Finset.card_image_of_injective _ request_injective]
  decide +kernel

/-- Distinct requests at each energy, independently of the values of the singletons. -/
theorem card_rows : (rows blowupTwo 3).card = 458 ∧ (rows blowupTwo 4).card = 704 := by
  constructor <;> rw [card_eq _ _ (by decide) (by decide)] <;> decide +kernel

/-- The two energy slices are disjoint, preserving both marking orders. -/
theorem card_additional : (additional blowupTwo).card = 1162 := by
  rw [card_additional_eq, card_rows.1, card_rows.2]

end AxiomaticGW.BlowupTwoHigherMarked
