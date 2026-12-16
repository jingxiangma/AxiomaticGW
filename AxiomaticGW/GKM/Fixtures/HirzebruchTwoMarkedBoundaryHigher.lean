/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeLayers

/-! # Elliptic contributions to the higher components at 2E

Expand the twists, cotangent poles and forgotten leaves before gluing.
Each gluing uses its own degree shift. The resulting formula uses just the
stable-curve classes and the wall characters, in the order of the archive.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryHigher

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary boundary_degree)
open HirzebruchTwoWindow (wallWeight)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedBoundary (glue stabilized)
open HirzebruchTwoMarkedExpansion (boundary boundary_eq twist)
open HirzebruchTwoMarkedNodeLayers (piece piece_eq product split_node loop_node tail_node)
open HirzebruchTwoMarkedFlags (pole)
open HirzebruchTwoMarkedEllipticFlags (series)
open LoopSeparatingGysin (markedStable unmarkedStable loopStable separatingPush loopPush)
open PsiBoundaryExpansion (tailPush)
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "R" => EquivariantCalibrationReplay.request SurfaceTarget.hirzebruchOne
local notation "pairs" => Finset.HasAntidiagonal.antidiagonal

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (P : PsiClasses C) (U : ForgetfulPushforward C I)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    {A : Type} [Fintype A]

/-- Product on a single elliptic component. -/
def times (a b : ℕ → C.H 1 A) (n : ℕ) : C.H 1 A :=
  ∑ ij ∈ pairs n, a ij.1 * b ij.2

/-- The normalized Hodge numerator has at most two terms. -/
def hodge (i : Fin 4) (s : StableArity 1 A) (n : ℕ) : C.H 1 A :=
  (if 0 = n then 1 else 0) -
    ((R).tangentSum i / (R).euler i) • (if 1 = n then ellipticBoundary N s else 0)

/-- One term of the normalized flag expansion. -/
def flag (s : StableArity 1 A) (l : A) (w : Coefficientˣ) (n : ℕ) : C.H 1 A :=
  ((w : Coefficient)⁻¹ ^ n) • P.psi 1 _ s l ^ n

/-- The retained flag multiplies both the section term and the κ terms. -/
def leaf (s : StableArity 1 (Option A)) (w : Coefficientˣ) (n : ℕ) : C.H 1 (Option A) :=
  (w : Coefficient)⁻¹ • times (flag P s none w)
    (fun j ↦ (if 0 = j then 1 else 0) + ((w : Coefficient)⁻¹ ^ j) • P.kappa U 1 _ s j) n

private theorem truncated (s : StableArity 1 A) (m : ℕ)
    (hm : StableArity.dimension 1 A < m) (f : ℕ → C.H 1 A)
    (hf : ∀ k, f k ∈ (C.H 1 A).degree k) (n : ℕ) :
    piece n (∑ k ∈ Finset.range m, f k) = f n := by
  simp only [map_sum, fun k ↦ piece_eq n (hf k), Finset.sum_ite_eq', Finset.mem_range]
  split
  · rfl
  · exact (C.eq_zero_of_dimension_lt 1 _ s n _ (hf n) (by omega)).symm

private theorem one_piece (n : ℕ) :
    piece n (1 : C.H 1 A) = if 0 = n then 1 else 0 :=
  piece_eq n SetLike.GradedOne.one_mem

theorem hodge_eq (i : Fin 4) (s : StableArity 1 A) (n : ℕ) :
    piece n (twist N i s) = hodge N i s n := by
  rw [twist, map_sub, one_piece, map_smul, piece_eq _ (boundary_degree N s), hodge]

theorem flag_eq (s : StableArity 1 A) (l : A) (w : Coefficientˣ) (n : ℕ) :
    piece n (pole P s l w) = flag P s l w n := by
  apply truncated s _ (Nat.lt_succ_self _) (flag P s l w) _ n
  intro k
  apply Submodule.smul_mem
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (P.psi_degree 1 _ s l)

theorem leaf_eq (s : StableArity 1 (Option A)) (w : Coefficientˣ) (n : ℕ) :
    piece n (series U P s w) = leaf P U s w n := by
  have h := truncated s (StableArity.dimension 1 (Option (Option A)))
    (by simp only [StableArity.dimension, Fintype.card_option]; omega)
    (fun k ↦ ((w : Coefficient)⁻¹ ^ k) • P.kappa U 1 _ s k)
    (fun k ↦ Submodule.smul_mem _ _ (P.kappa_degree U 1 _ s k))
  simp only [series, map_smul, product, flag_eq, map_add, one_piece, h, leaf, times]

/-- Order `n+1` on the one-marked genus-two space. The loop has ordered
branches and the marked elliptic side of a separating node is on the left.
All localization and automorphism factors are applied outside this vector. -/
def layers (r : Bool) (n : ℕ) : Fin 8 → C.H 2 (Fin 1) :=
  let p : Fin 4 := if r then 3 else 1
  let q : Fin 4 := if r then 1 else 3
  let w := wallWeight r
  let z := Units.mk0 ((w : Coefficient) / 2) (div_ne_zero w.ne_zero two_ne_zero)
  let left (i : Fin 4) (t : Coefficientˣ) :=
    times (hodge N i markedStable) (flag P markedStable none t)
  let right (i : Fin 4) (t : Coefficientˣ) :=
    times (hodge N i unmarkedStable) (flag P unmarkedStable none t)
  let split (a : ℕ → C.H 1 (Option (Fin 1))) (b : ℕ → C.H 1 (Option (Fin 0))) :=
    ∑ ij ∈ pairs n, separatingPush S (a ij.1 ⊗ₜ[Coefficient] b ij.2)
  let s := GenusOnePsi.stableArity
  ![split (left p z) (right q (-z)),
    split (left p w) (times (hodge N q unmarkedStable) (leaf P U unmarkedStable (-w))),
    split (times (hodge N q markedStable) (leaf P U markedStable (-w))) (right p w),
    split (times (left q (-w)) (flag P markedStable (some 0) (-w))) (right p w),
    split (fun j ↦ if j = 0 then 0 else tailPush S s 0
      (times (hodge N q s) (flag P s 0 (-w)) (j-1))) (right q (-w)),
    split (left q (-w)) (right q (-w)),
    loopPush N (times (times (hodge N p loopStable) (flag P loopStable none w))
      (flag P loopStable (some none) w) n),
    loopPush N (if n = 0 then 0 else tailPush S markedStable (some 0)
      (times (left p w) (flag P markedStable (some 0) w) (n-1)))]

theorem boundary_layers (r : Bool) (i : Fin 8) (n : ℕ) :
    part (n+1) (boundary P U S N r i) = layers P U S N r n i := by
  fin_cases i <;>
    simp only [boundary, glue, layers, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      split_node, loop_node, tail_node, product, times, hodge_eq, flag_eq, leaf_eq]

variable {P} {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)

include hd in
/-- In particular `n = 1` and `n = 2` give the quadratic and cubic components
of each stabilized boundary term. -/
theorem projection (r : Bool) (i : Fin 8) (n : ℕ) :
    part (n+1) (stabilized G.elliptic.forget P G.elliptic.sep G.elliptic.irr F r i) =
      layers P G.elliptic.forget G.elliptic.sep G.elliptic.irr r n i := by
  rw [boundary_eq G hd, boundary_layers]

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundaryHigher
