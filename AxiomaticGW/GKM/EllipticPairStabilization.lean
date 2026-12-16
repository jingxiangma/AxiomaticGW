/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairVolumes
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # Stabilization of each Hodge and cotangent term of a two-marked elliptic cover

A Boolean pair records the two labelled marks on the elliptic endpoint.
When both stay there the extra flag is forgotten. When exactly one stays,
the opposite mark replaces the flag. When neither stays, the rational
vertex survives and the cover contracts to the separating node. Moving
characters and the distal descendant weights are external coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairStabilization

open EquivariantCoefficients TensorProduct EllipticPairVolumes
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)

theorem stable : StableArity 1 (Fin 2) := GiventalEllipticTwoFrame.stable

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- The labelled cotangents on the three-pointed rational tail, with no
power at its node. Any positive node power already exceeds the dimension. -/
def rationalTail (a b : ℕ) : C.H 0 (Option (Fin 2)) :=
  P.monomial 0 _ zero_option_fin_two (fun m ↦ m.elim 0 ![a, b])

/-- The trivalent tail contributes the fundamental class precisely when both
incoming descendant powers are zero. -/
theorem rationalTail_eq (a b : ℕ) :
    rationalTail P a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  split_ifs with hab
  · rcases hab with ⟨rfl, rfl⟩
    simp only [rationalTail, PsiClasses.monomial, Fintype.prod_option, Fin.prod_univ_two,
      Option.elim_none, Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
      one_mul]
  · apply C.eq_zero_of_dimension_lt 0 _ zero_option_fin_two _ _
      (P.monomial_degree 0 _ zero_option_fin_two (fun m ↦ m.elim 0 ![a, b]))
    rw [show StableArity.dimension 0 (Option (Fin 2)) = 0 by decide]
    simp only [Fintype.sum_option, Fin.sum_univ_two, Option.elim_none, Option.elim_some,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- A realization with the given elliptic line class. The original marking
powers are `a,b`, the Hodge exponent is `h`, and `k` decorates the elliptic flag.
A distal unstable marking has its moving weight in the scalar coefficient. -/
def realize (l : ∀ {S : Type} [Fintype S], StableArity 1 S → C.H 1 S)
    (r : Bool × Bool) (a b h k : ℕ) : C.H 1 (Fin 2) :=
  match r with
  | (true, true) =>
    U.push 1 (Fin 2) stable
      (P.monomial 1 _ stable.option (fun m ↦ m.elim k ![a, b]) * l stable.option ^ h)
  | (true, false) => P.monomial 1 _ stable ![a, k] * l stable ^ h
  | (false, true) => P.monomial 1 _ stable ![k, b] * l stable ^ h
  | (false, false) =>
    C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
      (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
      (F.push 1 0 (Fin 0) (Fin 2) handleStable zero_option_fin_two
        ((P.monomial 1 _ handleStable (fun _ ↦ k) * l handleStable ^ h) ⊗ₜ[Coefficient]
          rationalTail P a b))

/-- Positive descendant powers on a trivalent rational tail already vanish
as classes, independently of the Hodge representative and of integration. -/
theorem realize_distal_zero (l : ∀ {S : Type} [Fintype S], StableArity 1 S → C.H 1 S)
    (a b h k : ℕ) (hab : ¬ (a = 0 ∧ b = 0)) :
    realize U F P l (false, false) a b h k = 0 := by
  rw [realize, rationalTail_eq, if_neg hab, TensorProduct.tmul_zero, map_zero, map_zero]

/-- The stabilized class using the ordered nonseparating boundary divided by 24. -/
def monomial (r : Bool × Bool) (a b h k : ℕ) : C.H 1 (Fin 2) :=
  realize U F P (fun s ↦ ellipticBoundary N s) r a b h k

/-- A geometric Hodge representative can be substituted separately at each
elliptic vertex before taking the forgetful or separating pushforward. -/
theorem monomial_eq_realize (l : ∀ {S : Type} [Fintype S], StableArity 1 S → C.H 1 S)
    (hl : ∀ {S : Type} [Fintype S] (s : StableArity 1 S), l s = ellipticBoundary N s)
    (r : Bool × Bool) (a b h k : ℕ) :
    monomial U F N P r a b h k = realize U F P l r a b h k := by
  rcases r with ⟨_ | _, _ | _⟩ <;> simp only [monomial, realize, hl]

/-- Integrals in units of 1/24. The two split cases keep the original order
of the marks, replacing the unique distal insertion by the elliptic flag. -/
def multiplicity (r : Bool × Bool) (a b h k : ℕ) : ℕ :=
  match r with
  | (true, true) => moment (fun m : Option (Fin 2) ↦ m.elim k ![a, b]) h
  | (true, false) => moment ![a, k] h
  | (false, true) => moment ![k, b] h
  | (false, false) =>
    if a = 0 ∧ b = 0 then moment (fun _ : Option (Fin 0) ↦ k) h else 0

/-- For Hodge exponent zero or one the multiplicity is nonzero precisely in top
degree on each stable vertex. A distal unstable power belongs to the moving character. -/
theorem multiplicity_ne_zero_iff (r : Bool × Bool) (a b h k : ℕ) :
    multiplicity r a b h k ≠ 0 ↔
      (r = (false, false) → a = 0 ∧ b = 0) ∧ h ≤ 1 ∧
      (if r.1 then a else 0) + (if r.2 then b else 0) + h + k =
        1 + r.1.toNat + r.2.toNat := by
  have top {S : Type} [Fintype S] (d : S → ℕ) :
      moment d h ≠ 0 ↔ h ≤ 1 ∧ (∑ i, d i) + h = Fintype.card S := by
    unfold moment
    split_ifs <;> omega
  rcases r with ⟨_ | _, _ | _⟩
  · rw [multiplicity]
    by_cases hab : a = 0 ∧ b = 0
    · simp only [if_pos hab, top, Fintype.sum_option, Fin.sum_univ_zero, Fintype.card_option,
        Fintype.card_fin, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false]
      omega
    · rw [if_neg hab]
      exact iff_of_false (not_not_intro rfl) (fun hh ↦ hab (hh.1 rfl))
  all_goals
    simp only [multiplicity, top, Fintype.sum_option, Fin.sum_univ_two, Option.elim_none,
      Option.elim_some, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_option,
      Fintype.card_fin, Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
      Bool.toNat_false, Bool.toNat_true, ↓reduceIte, false_and, and_false,
      false_implies, true_and]
    omega

private theorem rational_volume
    (hv : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1) :
    I.integrate 0 (Option (Fin 2)) zero_option_fin_two 1 = 1 := by
  let e : Option Bool ≃ Option (Fin 2) := Fintype.equivOfCardEq (by decide)
  rw [← I.integrate_rename 0 _ _ PsiBoundaryExpansion.tailStable zero_option_fin_two e,
    map_one] at hv
  exact hv

/-- Each labelled term integrates to its exact elliptic multiplicity divided by 24.
The labelled separating pushforward carries no extra symmetry factor. -/
theorem integrate_monomial (L : Geometry U F N P) (r : Bool × Bool) (a b h k : ℕ) :
    I.integrate 1 (Fin 2) stable (monomial U F N P r a b h k) =
      (multiplicity r a b h k : Coefficient) / 24 := by
  rw [monomial]
  match r with
  | (true, true) =>
    rw [realize, U.integrate_push, multiplicity]
    exact integral U F N P L _ _ _ (by decide)
  | (true, false) | (false, true) =>
    rw [realize, multiplicity]
    exact integral U F N P L _ _ _ (by decide)
  | (false, false) =>
    rw [multiplicity]
    split_ifs with hab
    · rw [realize, I.integrate_rename, F.integrate_push 1 0, I.tensorIntegral_tmul,
        rationalTail_eq, if_pos hab, rational_volume L.vol, mul_one]
      exact integral U F N P L _ _ _ (by decide)
    · rw [realize_distal_zero _ _ _ _ _ _ _ _ hab, map_zero, Nat.cast_zero, zero_div]

end AxiomaticGW.GKM.EllipticPairStabilization
