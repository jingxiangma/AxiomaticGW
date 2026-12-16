/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverStabilization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # From the elliptic localization expansion to the stabilized class

The ordered list records every Hodge and smoothing monomial up to dimension,
including those killed by the forgetful map. The two coefficients computed
from this list recover the actual pushforward under the elliptic curve laws.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverContribution
open EquivariantCoefficients EllipticCoverStabilization

/-- The sign of the weight is outgoing from the elliptic component.
The single sheet, with different endpoint genera, has no symmetry factor. -/
structure Factors where
  /-- True if the original marking lies on the elliptic component. -/
  retained : Bool
  /-- Descendant exponent at the original marking. -/
  power : ℕ
  /-- Outgoing flag character at the elliptic vertex. -/
  weight : Coefficient
  /-- Product of the two tangent characters at the elliptic image. -/
  euler : Coefficient
  /-- Sum of the same two tangent characters. -/
  tangentSum : Coefficient
  /-- Deformation and obstruction factor for the moving cover. -/
  edge : Coefficient
  /-- Restriction of the submitted state at the original marked image. -/
  insertion : Coefficient

/-- An old marking at the tip contributes the moving cotangent character.
An empty tip contributes the opposite tangent instead. -/
def scale (f : Factors) : Coefficient :=
  f.edge * f.insertion * (if f.retained then -f.weight else f.weight ^ f.power)

/-- Hodge power, smoothing power and their joint coefficient. -/
abbrev Term := ℕ × ℕ × Coefficient

/-- The flag is retained as the marking on the one-pointed curve, or it is
forgotten on the two-pointed curve with the original descendant still present. -/
def powers : Bool → ℕ → List (ℕ × ℕ)
  | false, _ | true, 1 => [(0, 0), (0, 1), (1, 0)]
  | true, 0 => [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)]
  | true, 2 => [(0, 0)]
  | true, _ => []

/-- Exactly the monomials below the dimension cutoff, with Hodge exponent at most one. -/
theorem mem_powers (retained : Bool) (m h k : ℕ) :
    (h, k) ∈ powers retained m ↔
      h ≤ 1 ∧ (if retained then m else 0) + h + k ≤ (if retained then 2 else 1) := by
  cases retained
  · simp only [powers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Bool.false_eq_true,
      ↓reduceIte]
    omega
  · match m with
    | 0 | 1 | 2 | _ + 3 =>
      simp only [powers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        false_iff, ↓reduceIte]
      omega

/-- With λ² = 0 the alternating Euler product is uv − (u+v)λ. -/
def expansion (f : Factors) : List Term :=
  (powers f.retained f.power).map fun (h, k) ↦
    (h, k, scale f * (if h = 0 then f.euler else -f.tangentSum) / f.weight ^ (k + 1))

/-- The two coefficients on the base. The Hodge line alone is pulled back,
so it does not contribute to the fundamental class under forgetting. -/
def reduceTerms (retained : Bool) (m : ℕ) (ts : List Term) : Coefficient × Coefficient :=
  (ts.map fun (h, k, c) ↦
    let degree := (if retained then m else 0) + h + k
    let shift := if retained then 1 else 0
    (if degree = shift ∧ h = 0 then c else 0, if degree = shift + 1 then c else 0)).sum

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- The normalized Hodge factor and inverse smoothing class before integration. -/
def contribution (f : Factors) : C.H 1 (Fin 1) :=
  (scale f * f.euler) •
    (if f.retained then unmarked U P (f.tangentSum / f.euler) f.weight f.power
      else marked P (f.tangentSum / f.euler) f.weight)

/-- Recover the stabilized class from the submitted terms, including its
degree-zero part. No volume or geometric localization identity is used. -/
theorem of_expansion (L : Laws U P) (f : Factors) (hw : f.weight ≠ 0)
    (he : f.euler ≠ 0) (ts : List Term) (ht : ts = expansion f) (a b : Coefficient)
    (hab : reduceTerms f.retained f.power ts = (a, b)) :
    contribution U P f = normal P a b := by
  subst ts
  rw [← show (reduceTerms f.retained f.power (expansion f)).1 = a from congrArg Prod.fst hab,
    ← show (reduceTerms f.retained f.power (expansion f)).2 = b from congrArg Prod.snd hab]
  rcases f with ⟨r, m, w, e, t, edge, insertion⟩
  change w ≠ 0 at hw
  change e ≠ 0 at he
  cases r
  · rw [contribution, if_neg Bool.false_ne_true, marked_eq, normal_smul]
    apply congrArg₂ (normal P)
    all_goals norm_num [reduceTerms, expansion, powers, List.sum_cons]
    all_goals field_simp <;> ring
  · rw [contribution, if_pos rfl, unmarked_eq U P L, normal_smul]
    apply congrArg₂ (normal P)
    all_goals
      match m with
      | _ + 3 => simp only [constant, linear, mul_zero, reduceTerms, expansion, powers,
          List.map_nil, List.sum_nil, Prod.fst_zero, Prod.snd_zero]
      | 0 | 1 | 2 =>
        norm_num [reduceTerms, expansion, powers, constant, linear, List.sum_cons]
        <;> field_simp <;> ring

end AxiomaticGW.GKM.EllipticCoverContribution
