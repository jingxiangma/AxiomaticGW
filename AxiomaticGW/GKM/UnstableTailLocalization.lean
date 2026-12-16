/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.StableBridgeLocalization
public import AxiomaticGW.GKM.SurfaceLocalizationVertex

/-!
# Stabilizing the unstable end of a single positive cover

A rational moving component meeting the stable curve in one node is
contracted on forgetting the map. Without a distal marking this forgets
the attachment; with one distal marking the attachment becomes that label.
The cotangent character of a distal stable-map marking is the negative
of its outgoing flag weight. The two flags of the cover have opposite signs.
-/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.UnstableTailLocalization

open StableBridgeLocalization HodgeCohFT
open scoped BigOperators

/-- A one-valent contracted component is unstable exactly when it is rational
and has at most one retained marking. -/
theorem unstable_end_iff (g marks : ℕ) :
    ¬ 3 ≤ 2 * g + (marks + 1) ↔ g = 0 ∧ marks ≤ 1 := by omega

/-- Global stable arity rules out a single-edge source with two unstable
endpoints. A single positive cover has no other contracted vertices. -/
theorem stable_end_exists (g₁ g₂ m₁ m₂ : ℕ) (h : 3 ≤ 2 * (g₁ + g₂) + (m₁ + m₂)) :
    3 ≤ 2 * g₁ + (m₁ + 1) ∨ 3 ≤ 2 * g₂ + (m₂ + 1) := by omega

section Native

variable {L : Type*} [Field L] [DecidableEq L]
variable (seed : ↥GenusTwoVertexHodgeReduction.seeds → ℚ) (u w v : Lˣ)

/-- The unstable endpoint with no external mark has outgoing weight -u.
The valence-one tangent normalization cancels its inverse Euler weight. -/
theorem unmarked_source :
    (SurfaceLocalizationVertex.factor? seed 0 [] (w : L) (v : L) [-(u : L)]).map
      (fun c ↦ ((w : L) * (v : L)) * c) = some (-(u : L)) := by
  have hu : (0 : L) ≠ -(u : L) := (neg_ne_zero.mpr u.ne_zero).symm
  simp only [SurfaceLocalizationVertex.factor?, w.ne_zero, v.ne_zero, List.mem_singleton,
    hu, or_self, if_false, Option.map_some]
  exact congrArg some (mul_div_cancel₀ _ (mul_ne_zero w.ne_zero v.ne_zero))

/-- A single distal descendant instead samples the character u to its
external power. The source factor is independent of the Hodge seed. -/
theorem marked_source (k : ℕ) :
    (SurfaceLocalizationVertex.factor? seed 0 [k] (w : L) (v : L) [-(u : L)]).map
      (fun c ↦ ((w : L) * (v : L)) * c) = some ((u : L) ^ k) := by
  have hu : (0 : L) ≠ -(u : L) := (neg_ne_zero.mpr u.ne_zero).symm
  simp only [SurfaceLocalizationVertex.factor?, w.ne_zero, v.ne_zero, List.mem_singleton,
    hu, or_self, if_false, Option.map_some, neg_neg]
  exact congrArg some (mul_div_cancel₀ _ (mul_ne_zero w.ne_zero v.ne_zero))

end Native

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    (P : PsiClasses C) {I : StableCurveIntegration C} (F : ForgetfulPushforward C I)
    {g : ℕ} {S : Type} [Fintype S]

/-- For an unmarked tail the attachment is forgotten by proper pushforward. -/
def unmarked (h : StableArity g S) (u : Kˣ) (x : C.H g (Option S)) : C.H g S :=
  (-(u : K)) • F.push g S h (x * flag P h.option none u)

/-- With one distal mark, the near attaching point becomes the surviving
label none. The external state is restricted at the far endpoint. -/
def marked (h : StableArity g (Option S)) (u : Kˣ) (x : C.H g (Option S))
    (farState : K) (k : ℕ) : C.H g (Option S) :=
  (farState * (u : K) ^ k) • (x * flag P h none u)

/-- A distal stable-map cotangent power changes the scalar character at the
unstable end. The stable component retains its complete smoothing factor. -/
theorem marked_succ (h : StableArity g (Option S)) (u : Kˣ) (x : C.H g (Option S))
    (farState : K) (k : ℕ) :
    marked P h u x farState (k + 1) = (u : K) • marked P h u x farState k := by
  rw [marked, marked, smul_smul, pow_succ]
  congr 1
  ac_rfl

/-- On this moving tail, replacing the stable-map cotangent power by the
ancestor power leaves a finite correction. The difference of powers cancels
the smoothing denominator exactly at every order and before integration. -/
theorem descendant_sub_ancestor (h : StableArity g (Option S)) (u : Kˣ)
    (x : C.H g (Option S)) (farState : K) (k : ℕ) :
    let ψ := P.psi g (Option S) h none
    let w := algebraMap K (C.H g (Option S)) (u : K)
    marked P h u x farState k - ψ ^ k * marked P h u x farState 0 =
      farState • (x * ∑ j ∈ Finset.range k, w ^ j * ψ ^ (k - 1 - j)) := by
  dsimp only
  let ψ := P.psi g (Option S) h none
  let w := algebraMap K (C.H g (Option S)) (u : K)
  let r := algebraMap K (C.H g (Option S)) farState
  let f := flag P h none u
  let q := ∑ j ∈ Finset.range k, w ^ j * ψ ^ (k - 1 - j)
  have hq : q * (w - ψ) = w ^ k - ψ ^ k := geom_sum₂_mul w ψ k
  have hf : (w - ψ) * f = 1 := flag_inverse P h none u
  simp only [marked, Algebra.smul_def, map_mul, map_pow, pow_zero, mul_one]
  change r * w ^ k * (x * f) - ψ ^ k * (r * (x * f)) = r * (x * q)
  calc
    _ = (r * x) * ((w ^ k - ψ ^ k) * f) := by ring
    _ = _ := by rw [← hq, mul_assoc q, hf, mul_one, mul_assoc]

/-- Proper integration of the unmarked class retains the extra attaching flag. -/
theorem integrate_unmarked (h : StableArity g S) (u : Kˣ) (x : C.H g (Option S)) :
    I.integrate g S h (unmarked P F h u x) =
      -(u : K) * I.integrate g (Option S) h.option (x * flag P h.option none u) := by
  rw [unmarked, map_smul, smul_eq_mul, F.integrate_push]

/-- Integrating with a distal descendant multiplies the stable source
integral by exactly its point restriction and the native cotangent character. -/
theorem integrate_marked (h : StableArity g (Option S)) (u : Kˣ) (x : C.H g (Option S))
    (farState : K) (k : ℕ) :
    I.integrate _ _ h (marked P h u x farState k) =
      (farState * (u : K) ^ k) * I.integrate _ _ h (x * flag P h none u) := by
  rw [marked, map_smul, smul_eq_mul]

/-- Forgetting a flag on the universal curve replaces its positive powers
by kappa classes. Its degree-zero term vanishes under this pushforward. -/
theorem push_flag (h : StableArity g S) (u : Kˣ) :
    F.push g S h (flag P h.option none u) =
      ∑ k ∈ Finset.range (StableArity.dimension g (Option S)),
        ((↑(u⁻¹) : K) ^ (k + 2)) • P.kappa F g S h k := by
  have h1 : F.push g S h 1 = 0 :=
    F.push_eq_zero_of_degree_zero g S h 1 SetLike.GradedOne.one_mem
  simp only [flag, Finset.sum_range_succ', map_add, map_sum, map_smul, pow_zero, h1, smul_zero,
    add_zero, PsiClasses.kappa]

/-- For primary insertions the normalized Hodge class pulls back, so the
entire unmarked-tail class is a finite kappa polynomial times the primary
vertex class in the target. Retained descendants can instead use `unmarked`
on the actual source cotangent classes. -/
theorem unmarked_primary (H : HodgeChernPolynomial C) (w : Fin 2 → Kˣ)
    (h : StableArity g S) (u : Kˣ) (states : S → K) :
    unmarked P F h u (vertex P H w h.option states (fun _ ↦ 0)) =
      (-(u : K)) • ((((∏ s, states s) * (↑(∏ j, w j) : K) ^ g) •
        (tangentTwist H w).value g S h) *
        ∑ k ∈ Finset.range (StableArity.dimension g (Option S)),
          ((↑(u⁻¹) : K) ^ (k + 2)) • P.kappa F g S h k) := by
  have hzero : (fun s : Option S ↦ s.elim 0 (fun _ ↦ (0 : ℕ))) = fun _ ↦ 0 := by
    funext s
    cases s <;> rfl
  rw [unmarked, vertex, hzero, P.monomial_zero, mul_one, ← (tangentTwist H w).forget g S h,
    ← map_smul (C.forget g S h), F.projection_formula, push_flag]

end AxiomaticGW.GKM.UnstableTailLocalization
