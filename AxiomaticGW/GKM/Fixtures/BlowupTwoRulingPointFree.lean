/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.BlowupTwoPositivePlaneEnergyTwoPairs
public import AxiomaticGW.Surfaces.Fixtures.MixedExceptionalInteriorPairs.Transfer
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.DimensionSources
public import AxiomaticGW.Surfaces.Fixtures.RulingPairs.ProperKeys

/-! # Point-free pairs on the two rulings of the two-point blowup

The 64 ordered rows reduce to 16 pulled squares on each ruling. The calibration
corrections are already evaluated on the proper classes. Subtracting them from
the localization archive determines a target for each square. The comparison
criterion keeps the signed contraction on the ordinary side independent of that target.
-/

@[expose] public section
namespace AxiomaticGW.GKM.BlowupTwoRulingPointFree
open SurfaceGenusTwoBlowupDescendants BlowupTwoRulingInterior
open BlowupTwoPositivePlaneEnergyTwoPairs (requests values)
open BlowupTwoRuling (label)

/-- Point-free slot in the 21-profile pulled-square frame. -/
def square (a b : Fin 4) : Fin 21 := ⟨5 * a.val + b.val, by omega⟩

private theorem square_shape : ∀ a b, FullSquares.shape (square a b) =
    (a.castSucc, b.castSucc) := by decide +kernel

/-- The original smooth correction and ten signed graph contractions on the full class. -/
def leadingSum (i : Fin 2) (a b : Fin 4) : ℚ :=
  ∑ g, FullSquares.dimensionPart i (square a b) g

/-- On either ruling the same signed sum works for the two orders of each raised pair. -/
theorem ordinary (i : Fin 2) (a b : Fin 4) (first : Bool) :
    queryValue? 0 (request i (label i a.castSucc) (label i b.castSucc) first) =
      some (leadingSum i a b + properCorrection a.castSucc b.castSucc) := by
  have hk : FullSquares.key i (square a b) = leading i a.castSucc b.castSucc := by
    rw [FullSquares.key, square_shape]
  rw [query_eq_leading_add_properCorrection, ← hk, FullSquares.sum_parts, leadingSum]
  simp only [FullSquares.dimensionPart_eq]

/-- Convert relative labels to the archive order unit, H, E₁, E₂. -/
def absolute (i : Fin 2) (a : Fin 4) : Fin 4 :=
  if i = 0 then a else ![0, 1, 3, 2] a

/-- The archive uses absolute exceptional labels and lists E₂ + L before E₁ + L.
The local 32-row ordering is shared with the other energy-two pair frames. -/
def index (i : Fin 2) (a b : Fin 4) (first : Bool) : Fin 300 :=
  let x := absolute i (if first then a else b)
  let y := absolute i (if first then b else a)
  let j : Fin 32 := ⟨8*x.val + 2*y.val + (if first then 1 else 0), by split <;> omega⟩
  let n := BlowupTwoMixedExceptionalInteriorPairs.index j
  ⟨(if i = 0 then 200 else 100) + n.val, by split <;> omega⟩

/-- The required leading values in the relative order unit, H, Eᵢ and the opposite divisor.
Rows denote the raised marking. These are targets derived from the archive. -/
def required : Fin 4 → Fin 4 → ℚ :=
  ![![29/2880, -331/5760, 0, -331/5760],
    ![-481/5760, 1/96, 23/2880, -1/240],
    ![0, 23/2880, 1/720, 23/2880],
    ![-481/5760, -1/240, 23/2880, -3/160]]

/-- The full labels, powers, curve and signed proper correction match the literal rows. -/
theorem binding : ∀ i a b first,
    let n := index i a b first
    (requests n, values n) =
      (request i (label i a.castSucc) (label i b.castSucc) first,
        required a b + properCorrection a.castSucc b.castSucc) := by
  decide +kernel

/-- A numerical replay of a full-class sum is necessary and sufficient for the corresponding
ordinary mixed evaluation to agree with the reported specialization, in either order. -/
theorem comparison_iff (i : Fin 2) (a b : Fin 4) (first : Bool) :
    let n := index i a b first
    queryValue? 0 (requests n) = some (values n) ↔ leadingSum i a b = required a b := by
  obtain ⟨hq, hv⟩ := Prod.mk.inj (binding i a b first)
  dsimp only
  rw [hq, hv, ordinary, Option.some.injEq, add_left_inj]

/-- Each ordered query occurs once across the two full classes. -/
theorem card_indices : (Finset.univ.image fun p : Fin 2 × Fin 4 × Fin 4 × Bool ↦
    index p.1 p.2.1 p.2.2.1 p.2.2.2).card = 64 := by decide +kernel

end AxiomaticGW.GKM.BlowupTwoRulingPointFree
