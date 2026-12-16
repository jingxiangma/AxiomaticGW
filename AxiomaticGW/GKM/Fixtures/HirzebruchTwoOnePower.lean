/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOnePushforward
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllComparison

/-! # Termwise descendants on the one-marked exceptional double

Attach the original cotangent power before forgetting any smoothing flags.
A marking on an unstable tip uses the negative outgoing tangent character.
A marking on a stable rational component uses its three-point cotangent,
which vanishes in positive degree.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked

open EquivariantCoefficients EllipticCoverStabilization
open EllipticPairVolumes (Geometry)
open StableBridgeLocalization (flag psi_pow_zero)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "s₁" => stableArity
local notation "s₂" => stableArity.option
local notation "s₃" => stableArity.option.option
local notation "cut" => StableArity.double_option_iff.mpr s₁
local notation "V" => C.H 1 (Fin 1)

/-- Decorate each archived source monomial with the original marked power.
For the parallel cycle take the ordered loop pushforward of the three-point class. -/
def powerTerm (w : Coefficientˣ) (m : ℕ) : Fin 8 → (ℕ × List ℕ) → V :=
  let forget := fun a ↦ U.push 1 _ s₁
    (P.psi 1 _ s₂ (some 0) ^ m * singleTerm N P s₂ none a)
  let tip := fun (v : Coefficient) i a ↦ v ^ m • pushTerm U N P i a
  let center := fun a ↦ U.push 1 _ s₁ (U.push 1 _ s₂
    (P.psi 1 _ s₃ (some (some 0)) ^ m * doubleTerm N P s₃ (some none) none a))
  let rational := P.psi 0 _ cut (some (some 0)) ^ m
  ![forget, tip ((w : Coefficient) / 2) 1, forget,
    fun a ↦ I.integrate 0 _ cut rational • pushTerm U N P 3 a,
    tip (-(w : Coefficient)) 4, center, tip w 6, fun _ ↦ N.push 0 _ s₁ rational]

/-- Sum the stabilized descendant terms at one oriented labelled support. -/
def powerRow (terms : Raw) (r : Bool) (i : Fin 8) (m : ℕ) : V :=
  ((terms r i).map fun p ↦ p.2.2 • powerTerm U N P (wallWeight r) m i (p.1, p.2.1)).sum

/-- The complete ordered expansion, evaluated against a flat insertion. -/
def powerClass (terms : Raw) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (a : Fin 4 → Coefficient) (m : ℕ) : V :=
  let part (r : Bool) := ∑ i, (∑ j, ins r i j * a j) • powerRow U N P terms r i m
  part false + part true

/-- Existing stabilized classes in the indexing of the original marked power. -/
def powerStabilized (w : Coefficientˣ) (t : Coefficient) : ℕ → Fin 8 → V
  | 0 => stabilized U N P w t
  | 1 => firstStabilized U P w t
  | n + 2 => higherStabilized U P w t n

private theorem powerStabilized_apply (w : Coefficientˣ) (t : Coefficient) (m : ℕ) :
    let z := (w : Coefficient) / 2
    let h := (w + t) / ((w : Coefficient) * t)
    powerStabilized U N P w t m =
      ![unmarked U P h z m, z ^ m • marked P h z, unmarked U P h w m,
        (0 : Coefficient) ^ m • marked P h w, (-(w : Coefficient)) ^ m • marked P h w,
        higherCenter U P h w m, (w : Coefficient) ^ m • markedLeaf U P h w,
        (0 : Coefficient) ^ m • N.push 0 _ s₁ 1] := by
  rcases m with _ | _ | m
  · simp only [powerStabilized, pow_zero, one_smul, higherCenter, one_mul]
    rfl
  · simp only [powerStabilized, Nat.zero_add, pow_one, zero_smul, higherCenter]
    rfl
  · simp only [powerStabilized, zero_pow (Nat.succ_ne_zero _), zero_smul]
    rfl

variable {U N P} {F : SeparatingPushforward C I} (L : Geometry U F N P)
include L

private theorem sum_forget (H : Coefficient) (z : Coefficientˣ) (m : ℕ) :
    series H z 1 (TwoMarked.localPowers 1 1 1) (fun a ↦ U.push 1 _ s₁
        (P.psi 1 _ s₂ (some 0) ^ m * singleTerm N P s₂ none a)) =
      unmarked U P H z m := by
  rw [unmarked_flag, L.hp, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_left_comm, ← TwoMarked.single_series N P s₂ none 1 (by decide),
    ← List.sum_map_mul_left]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_smul, series, singleTerm,
    mul_smul_comm]

private theorem sum_center_power (H : Coefficient) (z : Coefficientˣ) (m : ℕ) :
    series H z 2 (TwoMarked.localPowers 1 2 1) (powerTerm U N P z m 5) =
      higherCenter U P H z m := by
  simp only [higherCenter, L.hp, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  rw [mul_left_comm, ← TwoMarked.double_series N P s₃ (some none) none 1 (by decide),
    ← List.sum_map_mul_left]
  simp only [map_list_sum, List.map_map, Function.comp_def, map_smul, mul_smul_comm]
  rfl

private theorem rational_integral (m : ℕ) :
    I.integrate 0 _ cut (P.psi 0 _ cut (some (some 0)) ^ m) = (0 : Coefficient) ^ m := by
  cases m with
  | zero =>
    let e : Option (Option (Fin 1)) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [pow_zero, pow_zero,
      ← I.integrate_rename 0 _ _ _ PsiBoundaryExpansion.tailStable e, map_one, L.vol]
  | succ m =>
    rw [psi_pow_zero P cut _ _ (by exact Nat.succ_pos _), map_zero,
      zero_pow (Nat.succ_ne_zero _)]

/-- Apply the original marked cotangent to each term before summing. This recovers
the stabilized row both at power zero and for all positive descendants. -/
theorem powerRow_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 8) (m : ℕ) :
    powerRow U N P terms r i m = moving (wallWeight r) (transverse r) i •
      powerStabilized U N P (wallWeight r) (transverse r) m i := by
  let w := wallWeight r
  let h := (w + transverse r) / ((w : Coefficient) * transverse r)
  have scale (k : Fin 8) (v : Coefficient)
      (he : ∀ p, powerTerm U N P w m k p = v • pushTerm U N P k p) :
      powerRow U N P terms r k m = moving w (transverse r) k •
        (v • stabilized U N P w (transverse r) k) := by
    rw [smul_comm, ← pushRow_eq L terms hr]
    simp only [powerRow, pushRow, List.smul_sum, List.map_map, Function.comp_def, w] at he ⊢
    simp only [he, smul_comm v]
  rw [powerStabilized_apply]
  fin_cases i
  · rw [powerRow, hr, expansion_sum]
    exact congrArg (fun v ↦ moving w (transverse r) 0 • v)
      (sum_forget L h (pole w 0) m)
  · exact scale 1 (((w : Coefficient) / 2) ^ m) (fun _ ↦ rfl)
  · rw [powerRow, hr, expansion_sum]
    exact congrArg (fun v ↦ moving w (transverse r) 2 • v) (sum_forget L h w m)
  · refine scale 3 (0 ^ m) fun p ↦ ?_
    change I.integrate 0 _ cut (P.psi 0 _ cut (some (some 0)) ^ m) • _ = _
    rw [rational_integral L]
  · exact scale 4 ((-(w : Coefficient)) ^ m) (fun _ ↦ rfl)
  · rw [powerRow, hr, expansion_sum]
    exact congrArg (fun v ↦ moving w (transverse r) 5 • v) (sum_center_power L h w m)
  · exact scale 6 ((w : Coefficient) ^ m) (fun _ ↦ rfl)
  · refine scale 7 (0 ^ m) fun p ↦ ?_
    change N.push 0 _ s₁ (P.psi 0 _ cut (some (some 0)) ^ m) =
      (0 : Coefficient) ^ m • N.push 0 _ s₁ 1
    cases m with
    | zero => rw [pow_zero, pow_zero, one_smul]
    | succ m =>
      rw [psi_pow_zero P cut _ _ (by exact Nat.succ_pos _), map_zero,
        zero_pow (Nat.succ_ne_zero _), zero_smul]

/-- Recover the complete ray class directly from the ordered monomials for
all powers of the original cotangent and all flat insertions. -/
theorem powerClass_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion (wallWeight r) (transverse r) i)
    (ins : Bool → Fin 8 → Fin 4 → Coefficient) (a : Fin 4 → Coefficient) (m : ℕ) :
    powerClass U N P terms ins a m = rayLoci P U N (leading terms) ins a m := by
  have ray : rayLoci P U N (leading terms) ins a m =
      let part (r : Bool) := ∑ i, (leading terms r i * leadingDenominator (wallWeight r) i *
        (∑ j, ins r i j * a j)) • powerStabilized U N P (wallWeight r) (transverse r) m i
      part false + part true := by
    rcases m with _ | _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [rayLoci, dif_neg (by omega)]
      rfl
  rw [ray]
  simp only [powerClass, powerRow_eq L terms hr, leading_eq terms hr, smul_smul,
    mul_comm (moving _ _ _)]

end AxiomaticGW.GKM.HirzebruchTwoWindow.OneMarked
