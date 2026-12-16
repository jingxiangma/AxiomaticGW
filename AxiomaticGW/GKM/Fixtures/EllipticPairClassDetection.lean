/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalComparison
public import AxiomaticGW.GKM.Fixtures.EllipticPairTailGeometry

/-! # Detecting equality on the two-point elliptic curve

Cotangent tests miss the rational tail. Project away the fundamental
class, the ordered-loop Hodge class and degree two. Equality in this
quotient leaves only three coefficients to be detected by integration.
No assumption that boundary classes generate all divisors is needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairClassDetection

open EquivariantCoefficients EllipticPairVolumes EllipticPairStabilization
open EllipticPairClassicalComparison (ordered_loop pair)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    (N : NonseparatingPushforward C I) {P : PsiClasses C}

local notation "V" => C.H 1 (Fin 2)

/-- The three pieces detected by the unweighted, single and double cotangent tests. -/
def tested : Submodule Coefficient V :=
  (Submodule.span Coefficient {(1 : V)} ⊔
    Submodule.span Coefficient {ellipticBoundary N stable}) ⊔ (V).degree 2

/-- Projection retaining any untested divisor information. -/
abbrev residual := (tested N).mkQ

/-- The constant term is discarded. -/
theorem residual_one : residual N 1 = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.mem_sup_left
    (Submodule.subset_span (Set.mem_singleton _)))

/-- The normalized ordered loop is discarded. -/
theorem residual_hodge : residual N (ellipticBoundary N stable) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.subset_span (Set.mem_singleton _)))

/-- All classes of top degree are discarded. -/
theorem residual_top (x : V) (h : x ∈ (V).degree 2) : residual N x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right h)

variable {N} (L : Geometry U F N P)

include L

/-- Both marked cotangents have exactly the residual rational-tail contribution. -/
theorem residual_psi (i : Fin 2) :
    residual N (P.psi 1 _ stable i) = residual N (EllipticPairHodge.attach F P 0 0 1) := by
  rw [EllipticPairTailGeometry.psi U F N P L i, map_add, residual_hodge, zero_add]

/-- The kappa divisor has the same residual contribution as either leg. -/
theorem residual_kappa :
    residual N (P.kappa U 1 _ stable 1) = residual N (EllipticPairHodge.attach F P 0 0 1) := by
  rw [EllipticPairTailGeometry.kappa U F N P L, map_add, residual_hodge, zero_add, residual_psi L]

/-- Agreement in the residual quotient and three numerical tests suffice
for equality of the two classes if integration detects degree two. -/
theorem eq_of_tests
    (detect : ∀ z ∈ (V).degree 2, I.integrate 1 _ stable z = 0 → z = 0) (x y : V)
    (hr : residual N x = residual N y)
    (h₂ : I.integrate 1 _ stable (x * P.monomial 1 _ stable ![2, 0]) =
      I.integrate 1 _ stable (y * P.monomial 1 _ stable ![2, 0]))
    (h₁ : I.integrate 1 _ stable (x * P.psi 1 _ stable 0) =
      I.integrate 1 _ stable (y * P.psi 1 _ stable 0))
    (h₀ : I.integrate 1 _ stable x = I.integrate 1 _ stable y) : x = y := by
  have hm : x - y ∈ tested N :=
    (Submodule.Quotient.mk_eq_zero _).mp (by
      change residual N (x - y) = 0
      rw [map_sub, hr, sub_self])
  obtain ⟨u, hu, z, hz, h⟩ := Submodule.mem_sup.mp hm
  obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hc
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb
  let p := P.psi 1 _ stable 0
  have hp : p ∈ (V).degree 1 := P.psi_degree 1 _ stable _
  have hpp : p * p ∈ (V).degree 2 := SetLike.mul_mem_graded hp hp
  have zero : z * p = 0 :=
    C.eq_zero_of_dimension_lt 1 _ stable _ _ (SetLike.mul_mem_graded hz hp) (by decide)
  have zero' : ellipticBoundary N stable * (p * p) = 0 :=
    C.eq_zero_of_dimension_lt 1 _ stable _ _
      (SetLike.mul_mem_graded (boundary_degree N stable) hpp) (by decide)
  have ha : I.integrate 1 _ stable ((x - y) * (p * p)) = 0 := by
    rw [show (![2, 0] : Fin 2 → ℕ) = Pi.single 0 2 by decide,
      P.monomial_single, pow_two] at h₂
    rw [sub_mul, map_sub, h₂, sub_self]
  rw [← h, add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, zero', smul_zero,
    ← mul_assoc z, zero, zero_mul, add_zero, add_zero, map_smul, pair L, smul_eq_mul] at ha
  have a0 : a = 0 := (mul_eq_zero.mp ha).resolve_right (by norm_num)
  rw [a0, zero_smul, zero_add] at h
  have hd : I.integrate 1 _ stable ((x - y) * p) = 0 := by
    rw [sub_mul, map_sub, h₁, sub_self]
  rw [← h, add_mul, zero, add_zero, smul_mul_assoc, ellipticBoundary, smul_mul_assoc,
    map_smul, map_smul, ordered_loop L, smul_eq_mul, smul_eq_mul, mul_one] at hd
  have d0 : d = 0 := (mul_eq_zero.mp hd).resolve_right (by norm_num)
  rw [d0, zero_smul, zero_add] at h
  apply sub_eq_zero.mp
  apply detect _ (h ▸ hz)
  rw [map_sub, h₀, sub_self]

end AxiomaticGW.GKM.EllipticPairClassDetection
