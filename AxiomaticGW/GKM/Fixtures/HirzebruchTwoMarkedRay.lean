/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction

/-! # Support of the moving factors on the exceptional ray

The two off-wall projectors can have nonzero constant coefficients.
Their contributions at E and 2E vanish. A factor crossing the wall
vanishes also at zero, so its product with any series vanishes on the ray.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedRay

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoWindow.TwoMarked (rayIdeal mul_first mul_double add_coeff)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X

abbrev Series := NovikovSeries D Coefficient
abbrev Mat := Matrix (Fin 4) (Fin 4) Series

/-- Projector colors of the two endpoints of the exceptional curve. -/
def Wall (i : Fin 4) : Prop := i = 1 ∨ i = 3

/-- The constant coefficient is unrestricted. -/
def Constant (f : Series) : Prop := f ![1, 0] = 0 ∧ f ![2, 0] = 0

/-- Membership in the exceptional-ray ideal, including the constant term. -/
def Vanish (f : Series) : Prop := f ∈ rayIdeal

variable {f g : Series}

theorem vanish_zero : Vanish 0 := rayIdeal.zero_mem

theorem Vanish.constant (h : Vanish f) : Constant f :=
  (show f ∈ rayIdeal from h).2

theorem Vanish.mul_left (f : Series) {g : Series} (h : Vanish g) : Vanish (f * g) :=
  rayIdeal.mul_mem_left f h

theorem Vanish.mul_right (h : Vanish f) (g : Series) : Vanish (f * g) :=
  rayIdeal.mul_mem_right g h

theorem Vanish.add (h : Vanish f) (k : Vanish g) : Vanish (f + g) :=
  rayIdeal.add_mem h k

theorem Vanish.neg (h : Vanish f) : Vanish (-f) := rayIdeal.neg_mem h

theorem Vanish.sub (h : Vanish f) (k : Vanish g) : Vanish (f - g) := rayIdeal.sub_mem h k

theorem vanish_sum {ι : Type*} (s : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ s, Vanish (f i)) : Vanish (∑ i ∈ s, f i) :=
  rayIdeal.sum_mem hf

theorem constant_zero : Constant 0 := vanish_zero.constant

theorem constant_C (z : Coefficient) : Constant (NovikovSeries.C D z) :=
  ⟨NovikovSeries.coeff_C_ne D (by decide) z, NovikovSeries.coeff_C_ne D (by decide) z⟩

theorem constant_one : Constant 1 :=
  (map_one (NovikovSeries.C D : Coefficient →+* Series)) ▸ constant_C 1

theorem Constant.mul (h : Constant f) (k : Constant g) : Constant (f * g) := by
  simp only [Constant, mul_first, mul_double, h.1, h.2, k.1, k.2, zero_mul, mul_zero,
    zero_add, and_self]

theorem Constant.add (h : Constant f) (k : Constant g) : Constant (f + g) := by
  simp only [Constant, add_coeff, h.1, h.2, k.1, k.2, zero_add, and_self]

theorem Constant.neg (h : Constant f) : Constant (-f) := by
  change -f ![1, 0] = 0 ∧ -f ![2, 0] = 0
  rw [h.1, h.2, neg_zero, and_self]

theorem Constant.sub (h : Constant f) (k : Constant g) : Constant (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Constant.pow (h : Constant f) (n : ℕ) : Constant (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact constant_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem constant_nat (n : ℕ) : Constant (n : Series) := by
  rw [← map_natCast (NovikovSeries.C D)]
  exact constant_C _

theorem constant_sum {ι : Type*} (s : Finset ι) (f : ι → Series)
    (hf : ∀ i ∈ s, Constant (f i)) : Constant (∑ i ∈ s, f i) :=
  Finset.sum_induction f Constant (fun _ _ ↦ Constant.add) constant_zero hf

/-- Support checks for the cubic jet. The two flat labels numbered 1 and 3
are the pullback line and point, both of which restrict to zero on the wall.
No restriction is put on the ruling coefficient. -/
structure Supported (P : Mat) (g h : Fin 4 → Series) (R : ℕ → Mat)
    (T : ℕ → Fin 4 → Series) : Prop where
  metric : ∀ i, ¬Wall i → Constant (g i)
  inverse : ∀ i, ¬Wall i → Constant (h i)
  translation : ∀ n, n ≤ 4 → ∀ i, ¬Wall i → Constant (T n i)
  basis : ∀ i, ¬Wall i → ∀ t, Constant (P i t)
  restrict : ∀ i, Wall i → ∀ t, Wall t → Vanish (P i t)
  loop : ∀ n, n ≤ 3 → ∀ i j, ¬Wall i → ¬Wall j → Constant (R n i j)
  cross : ∀ n, n ≤ 3 → ∀ i j, ¬(Wall i ↔ Wall j) → Vanish (R n i j)

end AxiomaticGW.GKM.HirzebruchTwoMarkedRay
