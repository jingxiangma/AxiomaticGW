/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverContribution

/-! # Two labelled insertions on a primitive elliptic cover

The outgoing flag is always at the genus-one vertex. An empty opposite
end contributes the unstable character. A single original mark contributes
its descendant character. Two original marks give a stable three-point
rational component whose smoothing denominator has the opposite sign.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairCover
open EquivariantCoefficients
open EllipticCoverContribution (Term)

/-- The two Booleans record which original marks are on the elliptic component. -/
structure Factors where
  /-- Placement in the submitted order, including equal state labels. -/
  retained : Bool × Bool
  /-- Cotangent exponent of the first original mark. -/
  first : ℕ
  /-- Cotangent exponent of the second original mark. -/
  second : ℕ
  /-- Character leaving the elliptic vertex. -/
  weight : Coefficient
  /-- Tangent Euler class at the elliptic image. -/
  euler : Coefficient
  /-- First Chern character at the elliptic image. -/
  tangentSum : Coefficient
  /-- Deformation and obstruction factor for the unramified wall. -/
  edge : Coefficient
  /-- Product of the two restrictions at the respective marked images. -/
  insertion : Coefficient

variable (f : Factors)

/-- Dimension of the elliptic vertex, including its flag. -/
def arity : ℕ := 1 + f.retained.1.toNat + f.retained.2.toNat

/-- Total original cotangent power on the elliptic component. -/
def old : ℕ :=
  (if f.retained.1 then f.first else 0) + (if f.retained.2 then f.second else 0)

/-- Only a stable opposite vertex carries genuine rational cotangents. -/
def rationalDegree : ℕ := if f.retained = (false, false) then f.first + f.second else 0

/-- The rational Euler denominator has already cancelled the tangent normalization. -/
def scale : Coefficient :=
  f.edge * f.insertion * match f.retained with
    | (true, true) => -f.weight
    | (true, false) => f.weight ^ f.second
    | (false, true) => f.weight ^ f.first
    | (false, false) => (-f.weight)⁻¹

/-- Surviving smoothing exponents at a fixed Hodge degree. -/
def exponents (h : ℕ) : List (ℕ × ℕ) :=
  (List.range (arity f + 1 - (old f + h))).map fun k ↦ (h, k)

/-- The full ordered support in both dimensions, including non-top terms. -/
def profiles : List (ℕ × ℕ) :=
  if rationalDegree f = 0 then exponents f 0 ++ exponents f 1 else []

theorem mem_profiles (h k : ℕ) :
    (h, k) ∈ profiles f ↔ rationalDegree f = 0 ∧ h ≤ 1 ∧ old f + h + k ≤ arity f := by
  unfold profiles
  split
  · simp only [List.mem_append, exponents, List.mem_map, List.mem_range, Prod.mk.injEq,
      exists_eq_right_right]
    omega
  · simp only [List.not_mem_nil, false_iff]
    omega

/-- Coefficient of the indicated Hodge power in the tangent numerator. -/
def hodge (h : ℕ) : Coefficient := if h = 0 then f.euler else -f.tangentSum

/-- Exact ordered coefficients before any pushforward or specialization. -/
def expansion : List Term :=
  (profiles f).map fun (h, k) ↦ (h, k, scale f * hodge f h / f.weight ^ (k + 1))

/-- Evaluate a submitted list in the indicated module, retaining the full class. -/
def evaluate {M : Type*} [AddCommMonoid M] [Module Coefficient M]
    (v : ℕ → ℕ → M) (ts : List Term) : M :=
  (ts.map fun (h, k, c) ↦ c • v h k).sum

theorem map_evaluate {M V : Type*} [AddCommMonoid M] [Module Coefficient M]
    [AddCommMonoid V] [Module Coefficient V] (J : M →ₗ[Coefficient] V)
    (v : ℕ → ℕ → M) (ts : List Term) :
    J (evaluate v ts) = evaluate (fun h k ↦ J (v h k)) ts := by
  induction ts with
  | nil => simp only [evaluate, List.map_nil, List.sum_nil, map_zero]
  | cons t ts ih =>
    rcases t with ⟨h, k, c⟩
    simp only [evaluate, List.map_cons, List.sum_cons, map_add, map_smul] at ih ⊢
    rw [ih]

private theorem evaluate_block {C : StableCurveCohomology Coefficient}
    (P : PsiClasses C) {S : Type} [Fintype S] (s : StableArity 1 S)
    (d : S → ℕ) (i : S) (l : C.H 1 S) (hl : l ∈ (C.H 1 S).degree 1)
    (hn : arity f = StableArity.dimension 1 S) (ho : old f = ∑ j, d j)
    (hw : f.weight ≠ 0) (h : ℕ) :
    (∑ k ∈ Finset.range (arity f + 1 - (old f + h)), (scale f * hodge f h / f.weight ^ (k+1)) •
      (P.monomial 1 S s d * P.psi 1 S s i ^ k * l ^ h)) =
    (scale f * hodge f h) • (P.monomial 1 S s d *
      StableBridgeLocalization.flag P s i (Units.mk0 f.weight hw) * l ^ h) := by
  rw [StableBridgeLocalization.flag, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    hn, ho]
  refine (Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) ?_).trans ?_
  · intro k hk he
    simp only [Finset.mem_range] at he
    have hz : P.monomial 1 S s d * P.psi 1 S s i ^ k * l ^ h = 0 := by
      apply C.eq_zero_of_dimension_lt 1 _ s _ _
        (SetLike.mul_mem_graded (SetLike.mul_mem_graded (P.monomial_degree 1 _ s d)
          (SetLike.pow_mem_graded k (P.psi_degree 1 _ s i))) (SetLike.pow_mem_graded h hl))
      simp only [smul_eq_mul, mul_one]
      omega
    rw [hz, smul_zero]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_smul_comm, smul_mul_assoc, smul_smul,
      inv_pow, div_eq_mul_inv]

/-- Restoring the omitted degrees gives the genuine inverse smoothing class.
The dimension cutoff holds before applying a stabilization pushforward. -/
theorem evaluate_expansion {C : StableCurveCohomology Coefficient}
    (P : PsiClasses C) {S : Type} [Fintype S] (s : StableArity 1 S)
    (d : S → ℕ) (i : S) (l : C.H 1 S) (hl : l ∈ (C.H 1 S).degree 1)
    (hn : arity f = StableArity.dimension 1 S) (ho : old f = ∑ j, d j)
    (hr : rationalDegree f = 0) (hw : f.weight ≠ 0) :
    evaluate (fun h k ↦ P.monomial 1 S s d * P.psi 1 S s i ^ k * l ^ h) (expansion f) =
      scale f • ((f.euler • (1 : C.H 1 S) - f.tangentSum • l) *
        (P.monomial 1 S s d * StableBridgeLocalization.flag P s i (Units.mk0 f.weight hw))) := by
  simp only [evaluate, expansion, profiles, if_pos hr, exponents, List.map_append, List.map_map,
    Function.comp_def, List.sum_append, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  rw [evaluate_block f P s d i l hl hn ho hw 0, evaluate_block f P s d i l hl hn ho hw 1]
  simp only [hodge, ↓reduceIte, Nat.one_ne_zero, pow_zero, pow_one, mul_one, sub_mul,
    smul_mul_assoc, one_mul, smul_sub, smul_smul, mul_neg, neg_smul]
  rw [mul_comm l, sub_eq_add_neg]

end AxiomaticGW.GKM.EllipticPairCover
