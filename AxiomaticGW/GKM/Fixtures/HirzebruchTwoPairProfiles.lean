/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw

/-! # Active flag powers in the ordered pair archive

Only positive-dimensional vertices contribute nonconstant cotangent
monomials. Read the elliptic flags and the two rational four-point flags
in canonical edge order. Keep the Hodge exponent, the original total
flag degree and the sign of the opposite vertex in the comparison.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients

/-- The possible positive-dimensional source factors. The parameter
counts old markings on an elliptic vertex. -/
inductive SourceFactors where
  | single (marks : ℕ)
  | double (marks : ℕ)
  | middle
  | cycle
  | point
  deriving DecidableEq

open SourceFactors (single double)

/-- Shape at a fixed address, independent of orientation. -/
def sourceFactors : Fin 20 → SourceFactors :=
  ![single 2, single 1, single 1, single 0,
    single 2, single 1, single 1, single 1, .middle, single 0,
    single 1, single 0, single 0,
    double 2, double 1, double 1, double 0, double 0, .cycle, .point]

/-- Elliptic Hodge power and ordered flags, then the rational flags. -/
abbrev ActivePowers := (ℕ × List ℕ) × List ℕ

/-- The elliptic vertex is last. The rational middle is at the opposite
image and the four-point vertex of a cycle is at the distinguished image. -/
def activePowers (r : Bool) (i : Fin 20) (h : ℕ) (flags : List (List ℕ)) : ActivePowers :=
  ((h, if i.val < 18 then flags.getLastD [] else []),
    if i = 8 then flags[if r then 0 else 1]?.getD []
    else if i = 18 then flags[if r then 1 else 0]?.getD []
    else [])

/-- Cartesian product of local powers in vertex order. -/
def SourceFactors.powers : SourceFactors → List ActivePowers
  | .single m => (localPowers 1 1 m).map (·, [])
  | .double m => (localPowers 1 2 m).map (·, [])
  | .middle => (localPowers 0 2 2).flatMap fun b ↦
      (localPowers 1 1 0).map fun a ↦ (a, b.2)
  | .cycle => (localPowers 0 2 2).map fun b ↦ ((0, []), b.2)
  | .point => [((0, []), [])]

/-- Number of smoothing factors on the elliptic component. -/
def SourceFactors.ellipticFlags : SourceFactors → ℕ
  | .single _ | .middle => 1
  | .double _ => 2
  | _ => 0

/-- Number of smoothing factors at the rational four-point vertex. -/
def SourceFactors.rationalFlags : SourceFactors → ℕ
  | .middle | .cycle => 2
  | _ => 0

/-- Only the rational middle has the opposite tangent weight. -/
def SourceFactors.parity (s : SourceFactors) (a : ActivePowers) : ℕ :=
  if s = .middle then a.2.sum % 2 else 0

/-- Read the two local lists without changing the order of the terms or
the scalar data used by the archive. This also checks that the suppressed
three-point flags and unstable factors have no positive exponent. -/
theorem orders_active : ∀ (r : Bool) (i : Fin 20),
    (orders r i).map (fun p ↦
      (activePowers r i p.1 p.2, sign i p.2, p.2.flatten.sum)) =
    (sourceFactors i).powers.map (fun a ↦
      (a, (sourceFactors i).parity a, a.1.2.sum + a.2.sum)) := by
  decide +kernel

/-- The double cover has half the tangent weight. -/
def pole (w : Coefficientˣ) (i : Fin 20) : Coefficientˣ :=
  if i.val < 4 then Units.mk0 ((w : Coefficient) / 2)
    (div_ne_zero (Units.ne_zero w) two_ne_zero) else w

/-- The sign disappears on the pair of rational constant denominators. -/
theorem denominator_pole (w : Coefficientˣ) (i : Fin 20) :
    denominator w i =
      (pole w i : Coefficient) ^
        ((sourceFactors i).ellipticFlags + (sourceFactors i).rationalFlags) := by
  fin_cases i <;> first | rfl | exact (pow_one _).symm

/-- Each smoothing factor contributes one extra denominator in addition
to its flag power. The four-point middle is at the opposite image. -/
def SourceFactors.scalar (s : SourceFactors) (H : Coefficient) (z : Coefficientˣ)
    (a : ActivePowers) : Coefficient :=
  (-H)^a.1.1 / (z : Coefficient)^(a.1.2.sum + s.ellipticFlags) *
    (1 / (if s = .middle then -(z : Coefficient) else z) ^ (a.2.sum + s.rationalFlags))

private theorem sign_rule (b : ℕ) (z : Coefficient) :
    1 / (-z)^(b+2) = (-1)^ (b%2) / z^(b+2) := by
  rw [← neg_one_pow_eq_pow_mod_two, pow_add, pow_add, neg_sq, neg_pow,
    one_div, mul_inv, mul_inv, ← inv_pow, inv_neg, inv_one, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem regroup (s : SourceFactors) (m H : Coefficient) (z : Coefficientˣ)
    (a : ActivePowers) :
    m / (z : Coefficient)^(s.ellipticFlags + s.rationalFlags) *
        (-H)^a.1.1 * (-1)^s.parity a / (z : Coefficient)^(a.1.2.sum + a.2.sum) =
      m * s.scalar H z a := by
  cases s <;> simp only [SourceFactors.scalar, SourceFactors.parity, SourceFactors.rationalFlags,
    reduceCtorEq, ↓reduceIte, sign_rule, pow_zero] <;>
    simp only [pow_add, div_eq_mul_inv, mul_inv] <;> ring

/-- Separate the common moving coefficient before the geometric maps.
The identity works with any operation on each decorated term. -/
theorem expansion_sum {V : Type} [AddCommMonoid V] [Module Coefficient V]
    (r : Bool) (w : Coefficientˣ) (t : Coefficient) (i : Fin 20) (T : ActivePowers → V) :
    ((expansion r w t i).map fun p ↦ p.2.2 • T (activePowers r i p.1 p.2.1)).sum =
      moving w t i • ((sourceFactors i).powers.map fun a ↦
        (sourceFactors i).scalar ((w+t) / ((w : Coefficient)*t)) (pole w i) a • T a).sum := by
  let f := fun v : ActivePowers × ℕ × ℕ ↦
    (moving w t i / denominator w i * (-((w+t) / ((w : Coefficient)*t)))^v.1.1.1 *
      (-1)^v.2.1 / (pole w i : Coefficient)^v.2.2) • T v.1
  have hz : (pole w i : Coefficient) = if i.val < 4 then (w : Coefficient)/2 else w := by
    unfold pole
    split <;> rfl
  refine Eq.trans (b := (((orders r i).map (fun p ↦
    (activePowers r i p.1 p.2, sign i p.2, p.2.flatten.sum))).map f).sum) ?_ ?_
  · simp only [expansion, List.map_map, Function.comp_def, f, hz, neg_div, activePowers]
  · rw [orders_active, List.smul_sum]
    simp only [List.map_map, Function.comp_def, f, denominator_pole, regroup, smul_smul]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
