/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw
public import AxiomaticGW.GKM.EllipticPairVolumes

/-! # Two equal smoothing poles at a genus-one fixed vertex

For Hodge exponent h the producer records the triangle of pairs of powers
a, b with h + a + b at most the dimension. Filling the square of powers
occurring in the two truncated inverses changes no class, since the extra
monomials vanish by degree before any stabilization or integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (ellipticBoundary boundary_degree)
open StableBridgeLocalization (flag)

private theorem two_profiles {M : Type} [AddCommMonoid M] (d : ℕ) (f : List ℕ → M) :
    ((profiles 2 d).map f).sum =
      ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d - a + 1), f [a, b] := by
  simp only [profiles, List.map_flatMap, List.map_cons, List.map_nil]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def,
    List.sum_cons, List.sum_nil, add_zero, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    {S : Type} [Fintype S] (s : StableArity 1 S) (i j : S)

private theorem layer (h : ℕ) (H : Coefficient) (z : Coefficientˣ) :
    ((profiles 2 (StableArity.dimension 1 S - h)).map fun a ↦
      ((-H)^h / (z : Coefficient)^(a.sum + 2)) •
        (ellipticBoundary N s ^ h * (P.psi 1 _ s i ^ a[0]! * P.psi 1 _ s j ^ a[1]!))).sum =
      ((-H)^h • ellipticBoundary N s ^ h) * (flag P s i z * flag P s j z) := by
  let d := StableArity.dimension 1 S
  let f (a b : ℕ) := ((-H)^h / (z : Coefficient)^(a + b + 2)) •
    (ellipticBoundary N s ^ h * (P.psi 1 _ s i ^ a * P.psi 1 _ s j ^ b))
  have hz (a b : ℕ) (hab : d < h + (a + b)) : f a b = 0 := by
    apply C.eq_zero_of_dimension_lt 1 S s _ _ _ hab
    apply Submodule.smul_mem
    simpa only [smul_eq_mul, mul_one] using SetLike.mul_mem_graded
      (SetLike.pow_mem_graded h (boundary_degree N s)) (SetLike.mul_mem_graded
        (SetLike.pow_mem_graded a (P.psi_degree 1 _ s i))
        (SetLike.pow_mem_graded b (P.psi_degree 1 _ s j)))
  rw [two_profiles]
  simp only [List.sum_cons, List.sum_nil, add_zero, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  change (∑ a ∈ Finset.range (d - h + 1), ∑ b ∈ Finset.range (d - h - a + 1), f a b) = _
  calc
    _ = ∑ a ∈ Finset.range (d - h + 1), ∑ b ∈ Finset.range (d + 1), f a b := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_subset (Finset.range_mono ?_) ?_
      · omega
      · intro b _ hb
        rw [Finset.mem_range] at hb
        apply hz
        omega
    _ = ∑ a ∈ Finset.range (d + 1), ∑ b ∈ Finset.range (d + 1), f a b := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro a _ ha
      rw [Finset.mem_range] at ha
      exact Finset.sum_eq_zero fun b _ ↦ hz a b (by omega)
    _ = _ := by
      rw [flag, flag, Finset.sum_mul, Finset.mul_sum]
      simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        Units.val_inv_eq_inv_val, f, d]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← pow_add, show b + 1 + (a + 1) = a + b + 2 by omega, inv_pow,
        div_eq_mul_inv, mul_comm ((-H)^h)]

/-- The ordered local expansion with m original markings is the product of
the genus-one Hodge numerator and the two smoothing factors. -/
theorem double_series (m : ℕ) (hd : StableArity.dimension 1 S = m + 2)
    (H : Coefficient) (z : Coefficientˣ) :
    ((localPowers 1 2 m).map fun a ↦
      ((-H)^a.1 / (z : Coefficient)^(a.2.sum + 2)) •
        (ellipticBoundary N s ^ a.1 * (P.psi 1 _ s i ^ a.2[0]! * P.psi 1 _ s j ^ a.2[1]!))).sum =
      (1 - H • ellipticBoundary N s) * (flag P s i z * flag P s j z) := by
  simp only [localPowers, one_ne_zero, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_append, List.sum_append, List.map_map, Function.comp_def, ← hd]
  rw [layer, layer, ← add_mul, pow_zero, pow_zero, one_smul, pow_one, pow_one,
    neg_smul, sub_eq_add_neg]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
