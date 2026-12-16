/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDoubleCover
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedKappa
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorComparison

/-! # The seven one-vertex contributions through codimension three

A flag term of codimension n leaves room for the classical projector
through codimension 3 − n. The two-flag strata include the corrections
from the sections and the merged κ index before this truncation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTrees

open EquivariantCoefficients (Coefficient)
open GenusTwoLocalizationClass (stable)
open HirzebruchTwoWindow (wallWeight transverse TwoFlagLaws)
open HirzebruchTwoMarkedDoubleCover (near halfWeight)
open HirzebruchTwoMarkedKappa
open HirzebruchTwoMarkedLoci (smooth normalized)
open PrimitiveCubicMarkedStrata (classicalPart)
open GiventalKappaRealization (Laws)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "s₁" => stable 1

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C) (Z : StrataRealization C 2 (Fin 1))

local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "ψ" => P.psi 2 _ s₁ 0
local notation "κ" => P.kappa U 2 _ s₁

/-- The homogeneous flag factor at the retained vertex, in support order. -/
def layer (r : Bool) (i : Fin 7) (n : ℕ) : C.H 2 (Fin 1) :=
  let z := (halfWeight r : Coefficient)⁻¹
  let w := (wallWeight r : Coefficient)⁻¹
  ![z ^ (n+1) • κ n, z ^ n • ψ ^ n, w ^ (n+1) • κ n,
    w ^ n • ψ ^ n, w ^ n • ψ ^ n,
    w ^ (n+2) • centerLayer U P n, w ^ (n+1) • leafLayer U P n] i

theorem layer_degree (r : Bool) (i : Fin 7) (n : ℕ) :
    layer U P r i n ∈ (C.H 2 (Fin 1)).degree n := by
  have hψ : ψ ^ n ∈ (C.H 2 (Fin 1)).degree n := by
    simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded n (P.psi_degree 2 _ s₁ 0)
  fin_cases i
  · exact Submodule.smul_mem _ _ (P.kappa_degree U 2 _ s₁ n)
  · exact Submodule.smul_mem _ _ hψ
  · exact Submodule.smul_mem _ _ (P.kappa_degree U 2 _ s₁ n)
  · exact Submodule.smul_mem _ _ hψ
  · exact Submodule.smul_mem _ _ hψ
  · exact Submodule.smul_mem _ _ (centerLayer_degree U P n)
  · exact Submodule.smul_mem _ _ (leafLayer_degree U P n)

/-- Multiply the flag factors by the complementary truncation of the
classical fixed projector, removing its leading tangent Euler class. -/
def trees (r : Bool) (i : Fin 7) : C.H 2 (Fin 1) :=
  ((wallWeight r : Coefficient) * transverse r)⁻¹ •
    ∑ n ∈ Finset.range 4, layer U P r i n * classicalPart X (near r) Z (3-n)

variable (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)

/-- All five degrees of the flag factor before truncating the product. -/
theorem smooth_eq (H : TwoFlagLaws U P) (r : Bool) (i : Fin 7) :
    smooth U P F r i = normalized F r * ∑ n ∈ Finset.range 5, layer U P r i n := by
  fin_cases i
  · exact congrArg (normalized F r * ·) (single_pole U P (halfWeight r))
  · rfl
  · exact congrArg (normalized F r * ·) (single_pole U P (wallWeight r))
  · rfl
  · rfl
  · exact congrArg (normalized F r * ·) (center_pole U P H (wallWeight r))
  · exact congrArg (normalized F r * ·) (leaf_pole U P H (wallWeight r))

private theorem top_mul {z : C.H 2 (Fin 1)} (hz : z ∈ top) (v : C.H 2 (Fin 1)) :
    z * v ∈ top := by
  induction v using DirectSum.Decomposition.inductionOn (C.H 2 (Fin 1)).degree with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add v w hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
  | @homogeneous d v =>
    have hd := SetLike.mul_mem_graded hz v.property
    cases d with
    | zero => exact hd
    | succ d =>
      rw [C.eq_zero_of_dimension_lt 2 _ s₁ _ _ hd (by change 4 < 4 + (d+1); omega)]
      exact Submodule.zero_mem _

variable {P F} (G : PrimitiveCubicRealization.Geometry X F P I)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

include L hA in
/-- Only the top degree is omitted in the seven one-vertex terms. -/
theorem through_three (r : Bool) (i : Fin 7) :
    smooth G.elliptic.forget P F r i - trees G.elliptic.forget P (A 2 (Fin 1)) r i ∈ top := by
  rw [smooth_eq _ _ _ (TwoFlagLaws.ofGeometry G.elliptic.curves), normalized, trees,
    smul_mul_assoc, ← smul_sub]
  apply Submodule.smul_mem
  rw [mul_comm, Finset.sum_mul, Finset.sum_range_succ, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  apply Submodule.add_mem
  · refine Submodule.sum_mem _ fun n hn ↦ ?_
    cases n with
    | zero =>
      rw [Nat.sub_zero, ← MarkedProjectorComparison.classical G L hA (near r), near, sub_self]
      exact Submodule.zero_mem _
    | succ n =>
      exact PrimitiveCubicMarkedPrecision.multiply_of_top X (near r) (A 2 (Fin 1))
        (MarkedProjectorComparison.through_three G L hA _) n
        (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) _ (layer_degree _ _ _ _ _)
  · exact top_mul (layer_degree _ _ _ _ 4) _

end AxiomaticGW.GKM.HirzebruchTwoMarkedTrees
