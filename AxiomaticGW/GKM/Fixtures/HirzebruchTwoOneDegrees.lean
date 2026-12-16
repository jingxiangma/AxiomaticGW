/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOnePushforward
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairVertexDegrees
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrderedDegrees

/-! # Numerical degrees of the one-marked exceptional double

The smoothing powers on each elliptic vertex carry degree in units of
one twenty-fourth. A cycle has rational normalization and contributes one
before its symmetry factor, which is included in the submitted coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked

open EquivariantCoefficients
open GenusOnePsi (stableArity)
open EllipticPairVolumes (Geometry)

/-- Scaled vertex degree. The original marking lies on the elliptic
component in slots zero, two and five. Slot seven is a rational cycle. -/
def weight (i : Fin 8) (p : ℕ × List ℕ) : ℕ :=
  let m := (![1, 0, 1, 0, 0, 1, 0, 0] : Fin 8 → ℕ) i
  if i = 7 then 24
  else if p.1 + p.2.sum = m + p.2.length then TwoMarked.ways m p.2 else 0

/-- Each orientation has the same ordered profile of vertex degrees. -/
def weights (i : Fin 8) : List ℕ :=
  (orders i).map (weight i)

/-- Contract the ordered scalar list with the corresponding vertex degrees.
The expansion identity below binds both the length and the order. -/
def rowValue (terms : Raw) (r : Bool) (i : Fin 8) : Coefficient :=
  (List.zipWith (fun p (n : ℕ) ↦ p.2.2 * (n : Coefficient)) (terms r i) (weights i)).sum / 24

/-- Numerical contribution of the indicated toric basis insertion. -/
def scalarTerm (terms : Raw) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (r : Bool) (i : Fin 8) (j : Fin 4) : Coefficient :=
  ins r i j * rowValue terms r i

private theorem shapes : ∀ (i : Fin 8), ∀ p ∈ orders i,
    p.1 ≤ 1 ∧ p.2.length = (![1, 1, 1, 1, 1, 2, 2, 0] : Fin 8 → ℕ) i := by
  decide +kernel

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P)

include L

/-- Each term realizes precisely its ordered degree weight. -/
theorem integrate_pushTerm (i : Fin 8) (p : ℕ × List ℕ) (hp : p ∈ orders i) :
    I.integrate 1 _ stableArity (pushTerm U N P i p) * 24 = (weight i p : Coefficient) := by
  obtain ⟨h, f⟩ := p
  obtain ⟨hh, len⟩ := shapes i (h, f) hp
  change h ≤ 1 at hh
  match i with
  | 0 | 2 =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
    change I.integrate 1 _ stableArity (U.push 1 _ stableArity
      (singleTerm N P stableArity.option none (h, [a]))) * 24 =
      ((if h + a = 1 + 1 then 1 else 0 : ℕ) : Coefficient)
    rw [U.integrate_push, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact TwoMarked.single_degree L stableArity.option none 1 (by decide) (by decide) h hh a
  | 1 | 3 | 4 =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp len
    change I.integrate 1 _ stableArity (singleTerm N P stableArity 0 (h, [a])) * 24 =
      ((if h + a = 0 + 1 then 1 else 0 : ℕ) : Coefficient)
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact TwoMarked.single_degree L stableArity 0 0 (by decide) (by decide) h hh a
  | 5 =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp len
    change I.integrate 1 _ stableArity (U.push 1 _ stableArity (U.push 1 _ stableArity.option
      (doubleTerm N P stableArity.option.option (some none) none (h, [a, b])))) * 24 =
      ((if h + (a + b) = 1 + 2 then TwoMarked.ways 1 [a, b] else 0 : ℕ) : Coefficient)
    rw [U.integrate_push, U.integrate_push, ← Nat.add_assoc,
      Nat.cast_ite, Nat.cast_zero]
    exact TwoMarked.double_degree L stableArity.option.option (some none) none (by decide)
      1 (by decide) h hh a b
  | 6 =>
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp len
    change I.integrate 1 _ stableArity (U.push 1 _ stableArity
      (doubleTerm N P stableArity.option none (some 0) (h, [a, b]))) * 24 =
      ((if h + (a + b) = 0 + 2 then TwoMarked.ways 0 [a, b] else 0 : ℕ) : Coefficient)
    rw [U.integrate_push, ← Nat.add_assoc, Nat.cast_ite, Nat.cast_zero]
    exact TwoMarked.double_degree L stableArity.option none (some 0) (by decide)
      0 (by decide) h hh a b
  | 7 =>
    change I.integrate 1 _ stableArity (N.push 0 _ stableArity 1) * 24 = ((24 : ℕ) : Coefficient)
    let e : Option (Option (Fin 1)) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [N.integrate_push 0, ← I.integrate_rename 0 _ _ _ PsiBoundaryExpansion.tailStable e,
      map_one, L.vol, one_mul, Nat.cast_ofNat]

/-- The checked expansion fixes the number and order of the terms on
each support, so taking the integral contracts the full coefficient list. -/
theorem integrate_pushRow (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 8) :
    I.integrate 1 _ stableArity (pushRow U N P terms r i) = rowValue terms r i := by
  rw [pushRow, rowValue, hr, expansion, weights]
  apply integrate_ordered (B := ℕ × List ℕ × Coefficient) (I.integrate 1 _ stableArity)
    (orders i) _ (fun p ↦ p.2.2)
    (fun p ↦ pushTerm U N P i (p.1, p.2.1))
  rintro ⟨h, f⟩ hp
  exact integrate_pushTerm L i (h, f) hp

end AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked
