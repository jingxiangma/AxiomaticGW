/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopWeights
public import AxiomaticGW.GKM.GiventalFivePointUnitPairs
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors

/-! # Five-point boundary weights for a certified quadratic jet

At a fixed central colour, raising each attached trivalent component cancels
its norm. The remaining edge matrix acts on the product of its two old legs.
Only a cotangent at the central node needs the quadratic correction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients GiventalNovikovGraphAction GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)
open GiventalFivePointTopFrame GiventalFivePointTopWeights GiventalFivePointUnitAlgebra

namespace SurfaceQuadratic

open QuadraticContraction

variable (X : SurfaceTarget) {E : ℕ}
    {g h : Index X → NovikovSeries X.effective Coefficient}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient)

/-- Rational graph weights act in the retained quotient. -/
local instance fivePointBoundaryRat : Algebra ℚ (Coefficients X.effective Coefficient E) :=
  rationalAlgebra X.effective Coefficient E

local notation "π" => project X.effective E
local notation "G" => (fun i ↦ π (g i))
local notation "J" => factors jet
local notation "b" => (fun i d k ↦ GiventalGraphAction.Factors.leg (J) d i (a k))
local notation "L" => projectedLoop X E R
local notation "C" => projectedCorrection X E R

private theorem tail_pair (p : Pair) (i : Index X) (r : ℕ)
    (M : Matrix (Index X) (Index X) (Coefficients X.effective Coefficient E))
    (he : ∀ j, (J).edge r 0 i j = M i j * π (h j))
    (x : Coefficients X.effective Coefficient E) :
    (∑ j, (J).edge r 0 i j * x *
      ((J).vertex j 0 0 * ∏ t, (J).leg 0 j (a (labels p (.inr t))))) =
    x * paired M b i (labels p (.inr 0)) (labels p (.inr 1)) := by
  rw [paired, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he, vertex_empty, pow_zero, mul_one, Fin.prod_univ_two]
  linear_combination
    x * M i j * (b j 0 (labels p (.inr 0)) * b j 0 (labels p (.inr 1))) * reciprocal X jet j

/-- Sum the five supported decorations at a fixed bridge before summing the
choice of trivalent tail. The four-point norm remains on the central vertex. -/
theorem fivePoint_branch (p : Pair) :
    (∑ d, (J).stratumCoefficient (onMain p d) a) =
      ∑ i, G i * branch (∑ j, L i j) (b i) (paired L b i) (paired C b i) p := by
  simp only [onMain_weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_option]
  have perm :
      ![labels p (.inl 0), labels p (.inl 1), labels p (.inl 2)] =
        (fun t : Fin 3 ↦ labels p (.inl t)) := by
    funext t
    fin_cases t <;> rfl
  have old (j t : Fin 3) :
      power (some (some j)) (some t) = (Pi.single j 1 : Fin 3 → ℕ) t := by
    simp only [power, Option.some.injEq, Pi.single_apply, eq_comm]
  simp only [old]
  simp only [power, kappa, reduceCtorEq, ↓reduceIte, Option.some.injEq,
    tail_pair X jet a p i 0 L (edge_zero X jet i), tail_pair X jet a p i 1 C (edge_one X jet i)]
  simp only [vertex_empty, vertex_kappa, pow_zero, mul_one, branch, perm]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- In a fixed two-edge tree each outer colour sums independently, leaving
one norm and one undecorated marked leg on the central vertex. -/
theorem fivePoint_fork (k : Fin 5) (j : Fin 3) :
    (J).stratumCoefficient (tree k j) a =
      ∑ i, G i * fork (b i) (paired L b i) k j := by
  rw [tree_weight]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := treeLabels k j
  unfold fork paired
  dsimp only
  rw [mul_assoc (b i 0 (e (.inl 0))), Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [edge_zero, vertex_empty, pow_zero, mul_one, Fin.prod_univ_two]
  let m := G i * b i 0 (e (.inl 0)) *
    (L i t * (b t 0 (e (.inl 2)) * b t 0 (e (.inl 1)))) *
    (L i u * (b u 0 (e (.inr 0)) * b u 0 (e (.inr 1))))
  calc
    _ = π (h t) * G t * (π (h u) * G u) * m := by
      dsimp only [m, e]
      ring
    _ = _ := by
      rw [reciprocal X jet, reciprocal X jet, one_mul, one_mul]
      dsimp only [m, e]
      ring

end SurfaceQuadratic

namespace PrimitiveNovikovWindow

/-! ## Specialization to the first positive window -/

variable (X : SurfaceTarget) (a : Fin 5 → Index X → NovikovSeries X.effective Coefficient)

/-- Rational graph weights act in the retained quotient. -/
local instance fivePointBoundaryAlgebra : Algebra ℚ (Window X Coefficient) :=
  rationalAlgebra X.effective Coefficient (bound X)

local notation "π" => project X.effective (bound X)
local notation "g" => (fun i ↦ π (seriesNorm X i))
local notation "J" => factors (certified_two X)
local notation "b" => (fun i d k ↦ GiventalGraphAction.Factors.leg (J) d i (a k))
local notation "L" => projectedLoop X
local notation "C" => projectedCorrection X

/-- Sum the five supported decorations at a fixed bridge before summing the
choice of trivalent tail. The four-point norm remains on the central vertex. -/
theorem fivePoint_branch (p : Pair) :
    (∑ d, (J).stratumCoefficient (onMain p d) a) =
      ∑ i, g i * branch (∑ j, L i j) (b i) (paired L b i) (paired C b i) p :=
  SurfaceQuadratic.fivePoint_branch X (certified_two X) a p

/-- In a fixed two-edge tree each outer colour sums independently, leaving
one norm and one undecorated marked leg on the central vertex. -/
theorem fivePoint_fork (k : Fin 5) (j : Fin 3) :
    (J).stratumCoefficient (tree k j) a =
      ∑ i, g i * fork (b i) (paired L b i) k j :=
  SurfaceQuadratic.fivePoint_fork X (certified_two X) a k j

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
