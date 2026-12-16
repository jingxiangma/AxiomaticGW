/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSingleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairDoubleSeries

/-! # Stabilizing the ordered one-marked expansion of the exceptional double

Retain each term's Hodge exponent, ordered smoothing powers and exact
coefficient through the geometric maps. On the star with a marked leaf,
the first edge is unmarked. Its flag is forgotten and the second flag
becomes the original marking.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked

open EquivariantCoefficients EllipticCoverStabilization
open EllipticPairVolumes (Geometry ellipticBoundary)
open StableBridgeLocalization (flag)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "s₁" => stableArity
local notation "s₂" => stableArity.option
local notation "s₃" => stableArity.option.option
local notation "V" => C.H 1 (Fin 1)

/-- Hodge and cotangent monomial at an elliptic end. -/
def singleTerm {S : Type} [Fintype S] (s : StableArity 1 S) (i : S)
    (a : ℕ × List ℕ) : C.H 1 S :=
  ellipticBoundary N s ^ a.1 * P.psi 1 _ s i ^ a.2[0]!

/-- The two cotangent powers follow the source edge order at the center. -/
def doubleTerm {S : Type} [Fintype S] (s : StableArity 1 S) (i j : S)
    (a : ℕ × List ℕ) : C.H 1 S :=
  ellipticBoundary N s ^ a.1 * (P.psi 1 _ s i ^ a.2[0]! * P.psi 1 _ s j ^ a.2[1]!)

/-- Apply forgetting or ordered loop gluing at the specified labelled support. -/
def pushTerm : Fin 8 → (ℕ × List ℕ) → V :=
  let keep := singleTerm N P s₁ 0
  let forget := fun a ↦ U.push 1 _ s₁ (singleTerm N P s₂ none a)
  let center := fun a ↦ U.push 1 _ s₁ (U.push 1 _ s₂
    (doubleTerm N P s₃ (some none) none a))
  let leaf := fun a ↦ U.push 1 _ s₁ (doubleTerm N P s₂ none (some 0) a)
  ![forget, keep, forget, keep, keep, center, leaf, fun _ ↦ N.push 0 _ s₁ 1]

/-- Sum the actual coefficients times their individually stabilized monomials. -/
def pushRow (terms : Raw) (r : Bool) (i : Fin 8) : V :=
  ((terms r i).map fun p ↦ p.2.2 • pushTerm U N P i (p.1, p.2.1)).sum

/-- Apply the flat insertion on each row and retain both wall orientations. -/
def pushClass (terms : Raw) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (a : Fin 4 → Coefficient) : V :=
  let part (r : Bool) := ∑ i, (∑ j, ins r i j * a j) • pushRow U N P terms r i
  part false + part true

/-- Number of elliptic smoothing denominators for each support. -/
def poles : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 2, 2, 0]

/-- Smoothing weight on the elliptic component, including the cover degree. -/
def pole (w : Coefficientˣ) (i : Fin 8) : Coefficientˣ :=
  if i.val < 2 then Units.mk0 ((w : Coefficient) / 2)
    (div_ne_zero (Units.ne_zero w) two_ne_zero) else w

/-- Restore the elliptic smoothing and Hodge coefficients before applying
a chosen operation to each ordered profile. -/
def series (H : Coefficient) (z : Coefficientˣ) (n : ℕ)
    (powers : List (ℕ × List ℕ)) (T : ℕ × List ℕ → V) : V :=
  (powers.map fun a ↦ ((-H) ^ a.1 / (z : Coefficient) ^ (a.2.sum + n)) • T a).sum

/-- Split the full list into its moving weight and its local elliptic
series, for any termwise stabilization operation. -/
theorem expansion_sum (w : Coefficientˣ) (t : Coefficient) (i : Fin 8)
    (T : ℕ × List ℕ → V) :
    ((expansion w t i).map fun p ↦ p.2.2 • T (p.1, p.2.1)).sum =
      moving w t i • series ((w + t) / ((w : Coefficient) * t))
        (pole w i) (poles i) (orders i) T := by
  have hp : (pole w i : Coefficient) = if i.val < 2 then (w : Coefficient) / 2 else w := by
    unfold pole
    split <;> rfl
  have hd : leadingDenominator w i = (pole w i : Coefficient) ^ poles i := by
    fin_cases i <;> first | rfl | exact (pow_one _).symm
  rw [series, List.smul_sum, expansion, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨h, a⟩ _
  simp only [Function.comp_apply, ← hp, hd, neg_div, smul_smul]
  congr 1
  rw [pow_add]
  ring

variable {U N P} {F : SeparatingPushforward C I} (L : Geometry U F N P)
include L

private theorem sum_marked (H : Coefficient) (z : Coefficientˣ) :
    series H z 1 (TwoMarked.localPowers 1 1 0) (singleTerm N P s₁ 0) = marked P H z := by
  rw [marked_flag, L.hp]
  exact TwoMarked.single_series N P s₁ 0 0 (by decide) H z

private theorem sum_unmarked (H : Coefficient) (z : Coefficientˣ) :
    series H z 1 (TwoMarked.localPowers 1 1 1)
      (fun a ↦ U.push 1 _ s₁ (singleTerm N P s₂ none a)) = unmarked U P H z 0 := by
  rw [unmarked_flag, pow_zero, one_mul, L.hp, map_sub, map_one, map_smul,
    EllipticPairVolumes.forget F N L.G, ← TwoMarked.single_series N P s₂ none 1 (by decide)]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_smul, series, singleTerm]

private theorem sum_center (H : Coefficient) (z : Coefficientˣ) :
    series H z 2 (TwoMarked.localPowers 1 2 1) (pushTerm U N P 5) = markedCenter U P H z := by
  simp only [markedCenter, L.hp, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  rw [← TwoMarked.double_series N P s₃ (some none) none 1 (by decide)]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_smul]
  rfl

private theorem sum_leaf (H : Coefficient) (z : Coefficientˣ) :
    series H z 2 (TwoMarked.localPowers 1 2 0) (pushTerm U N P 6) = markedLeaf U P H z := by
  rw [markedLeaf, L.hp, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_comm (flag _ _ _ _), ← TwoMarked.double_series N P s₂ none (some 0) 0 (by decide)]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_smul]
  rfl

private theorem sum_stabilized (w : Coefficientˣ) (t : Coefficient) (i : Fin 8) :
    series ((w + t) / ((w : Coefficient) * t)) (pole w i) (poles i) (orders i)
      (pushTerm U N P i) = stabilized U N P w t i := by
  let h := (w + t) / ((w : Coefficient) * t)
  let u := pole w 0
  fin_cases i
  · exact sum_unmarked L h u
  · exact sum_marked L h u
  · exact sum_unmarked L h w
  · exact sum_marked L h w
  · exact sum_marked L h w
  · exact sum_center L h w
  · exact sum_leaf L h w
  · change series h w 0 [(0, [])] (pushTerm U N P 7) = N.push 0 _ s₁ 1
    simp only [series, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, pow_zero, div_one, one_smul]
    rfl

/-- Every submitted monomial contributes to the stabilized row with its own
weight. The closed Hodge and smoothing expression follows by summing the list. -/
theorem pushRow_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 8) :
    pushRow U N P terms r i = moving (wallWeight r) (transverse r) i •
      stabilized U N P (wallWeight r) (transverse r) i := by
  rw [pushRow, hr, expansion_sum, sum_stabilized L]

/-- The two oriented sums agree with the existing class reconstructed from
the leading rows, for every insertion in the supplied frame. -/
theorem pushClass_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (ins : Bool → Fin 8 → Fin 4 → Coefficient) (a : Fin 4 → Coefficient) :
    pushClass U N P terms ins a = fromRows U N P (leading terms) ins a := by
  simp only [pushClass, fromRows, pushRow_eq L terms hr, leading_eq terms hr,
    smul_smul, mul_comm (moving _ _ _)]

end AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked
