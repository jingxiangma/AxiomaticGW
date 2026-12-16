/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTrees

/-! # Homogeneous projections of the seven marked tree terms

For either orientation of the exceptional wall, the degree-`k` projection
pairs each flag layer of degree `n ≤ k` with the classical projector in
degree `k - n`. The inverse tangent Euler factor normalizes the whole sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeHigher

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedDegree (part part_eq)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedLoci (smooth)
open HirzebruchTwoMarkedTrees (trees layer layer_degree)
open HirzebruchTwoWindow (wallWeight transverse)
open MarkedProjectorDegrees (homogeneous)
open PrimitiveCubicMarkedStrata (classicalPart projector)
open StrataModule (basis)
open TautologicalStratum (boundedStrata mem_boundedStrata)

local notation "X" => SurfaceTarget.hirzebruchOne

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}

/-- Homogeneous projection of the truncated tree expression, before using
the geometric comparison for the fixed vertex. -/
theorem trees_projection (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (Z : StrataRealization C 2 (Fin 1)) (r : Bool) (i : Fin 7) (k : ℕ) (hk : k ≤ 3) :
    part k (trees U P Z r i) =
      ((wallWeight r : Coefficient) * transverse r)⁻¹ •
        ∑ n ∈ Finset.range (k+1), layer U P r i n * homogeneous X (near r) Z (k-n) := by
  have term (n : ℕ) (x : TautologicalStratum 2 (Fin 1)) :
      part k (layer U P r i n * projector X (near r) x • Z.map (basis x)) =
        if n + x.codimension = k then
          layer U P r i n * projector X (near r) x • Z.map (basis x) else 0 :=
    part_eq k (SetLike.mul_mem_graded (layer_degree U P r i n)
      (Submodule.smul_mem _ _ (Z.map_basis_degree x)))
  rw [trees, map_smul, map_sum]
  congr 1
  have sub : Finset.range (k+1) ⊆ Finset.range 4 := Finset.range_mono (by omega)
  rw [← Finset.sum_subset sub]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := Finset.mem_range.mp hn
    have frame : (boundedStrata (Fin 1) 2 (k-n)).filter (fun x ↦ x.codimension = k-n) =
        (boundedStrata (Fin 1) 2 (3-n)).filter (fun x ↦ n + x.codimension = k) := by
      ext x
      simp only [Finset.mem_filter, mem_boundedStrata]
      omega
    rw [classicalPart, Finset.mul_sum, map_sum, homogeneous, frame,
      Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ term n x
  · intro n _ hn
    rw [Finset.mem_range] at hn
    rw [classicalPart, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun x _ ↦ (term n x).trans (if_neg (by omega))

variable {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "U" => G.elliptic.forget
local notation "Z" => A 2 (Fin 1)

include L hA

/-- Exact degree-`k` contribution of a stabilized tree through degree three. -/
theorem convolution (r : Bool) (i : Fin 7) (k : ℕ) (hk : k ≤ 3) :
    part k (smooth U P F r i) =
      ((wallWeight r : Coefficient) * transverse r)⁻¹ •
        ∑ n ∈ Finset.range (k+1), layer U P r i n * homogeneous X (near r) Z (k-n) := by
  have hs := part_eq k (HirzebruchTwoMarkedTrees.through_three G L hA r i)
  rw [map_sub, if_neg (by omega), sub_eq_zero] at hs
  exact hs.trans (trees_projection U P Z r i k hk)

/-- All three complementary pairs of degrees at codimension two. -/
theorem quadratic (r : Bool) (i : Fin 7) :
    part 2 (smooth U P F r i) =
      ((wallWeight r : Coefficient) * transverse r)⁻¹ •
        ∑ n ∈ Finset.range 3, layer U P r i n * homogeneous X (near r) Z (2-n) :=
  convolution G L hA r i 2 (by decide)

/-- All four complementary pairs of degrees at codimension three. -/
theorem cubic (r : Bool) (i : Fin 7) :
    part 3 (smooth U P F r i) =
      ((wallWeight r : Coefficient) * transverse r)⁻¹ •
        ∑ n ∈ Finset.range 4, layer U P r i n * homogeneous X (near r) Z (3-n) :=
  convolution G L hA r i 3 le_rfl

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeHigher
