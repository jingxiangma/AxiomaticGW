/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetHigher
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticContractionFactors

/-! # Quadratic coefficients of the submitted genus-two 2E packet

Use the quadratic part of the certified cubic loop in the full energy
quotient. Twice each ordered product suffices to clear the factorial of
two forgotten markings. Graph automorphism factors are separate.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedJetQuadratic

open EquivariantCoefficients (Coefficient)
open GiventalNovikovEdge (project rationalAlgebra Coefficients)
open GiventalNovikovGraphAction (factors coeffAt coeffAt_project coeffAtLinear)
open GiventalGraphAction (translation translation_zero translation_single_one translation_square)
open SurfaceQuadratic.QuadraticContraction (reciprocal edge_zero edge_one leg_two)
open PrimitiveNovikovWindow.QuadraticContraction (translated_pair)
open HirzebruchTwoMarkedContraction (monomial contract count colorSum)
open HirzebruchTwoWindow (double_mem)
open HodgeBoundarySquareRows (columns)
open GenusTwoClassicalQuadratic (profiles)
open Matrix

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "K" => Coefficients D Coefficient 2
local notation "π" => project D 2

local instance : Algebra ℚ K := rationalAlgebra D Coefficient 2

variable {g h u : Fin 4 → Series} {P Q η : Mat}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D 2 3 g h R T)

local notation "J" => factors jet
local notation "L" => SurfaceQuadratic.projectedLoop X 2 R
local notation "B" => SurfaceQuadratic.projectedCorrection X 2 R
local notation "Tr" => translation (fun n i ↦ π (T n i))

/-- Twice the ordered weight of each graph. The signed quadratic
correction includes the matrix square before coefficient extraction. -/
def twice (h : Fin 4 → Series) (R : ℕ → Mat) (T : ℕ → Fin 4 → Series)
    (a : Fin 4 → Series) (i j k : Fin 4) : Fin 17 → Series :=
  let l := R 1
  let b := R 2 - l * l
  let m := l *ᵥ a
  let n := b *ᵥ a
  ![h i * (2 * T 3 i + T 2 i ^ 2) * a i,
    h i * T 2 i ^ 2 * a i,
    -2 * h i * T 2 i * m i,
    -2 * h i * n i,
    2 * T 2 j * a j * l i j * h j,
    -2 * m j * l i j * h j,
    2 * a j * b j i * h i,
    2 * a j * l i j * l j k * h k,
    2 * T 2 i * a j * l i j * h j,
    2 * a j * b i j * h j,
    2 * T 2 i * a i * l i i * h i,
    2 * a i * b i i * h i,
    -2 * m i * l i i * h i,
    2 * a i * l j i * l i j * h j,
    2 * a j * l i i * l i j * h j,
    2 * a i * l i i * l i j * h j,
    2 * a i * l i i ^ 2 * h i]

include jet

private theorem order_two : GiventalNovikovJet.Certified D 2 2 g h R T where
  inverseMetric := jet.inverseMetric
  normalized := jet.normalized
  symplectic n := jet.symplectic n.castSucc
  flatUnit n := jet.flatUnit n.castSucc

private theorem norm (i : Fin 4) : π (g i) * π (h i) = 1 :=
  (mul_comm ..).trans (reciprocal X (order_two jet) i)

private theorem empty (i : Fin 4) (n : ℕ) :
    (J).vertex i n (Finsupp.single 1 0) = π (g i) * π (h i) ^ n := by
  simp only [Finsupp.single_zero, factors, translation_zero, mul_one]

private theorem one (i : Fin 4) (n : ℕ) :
    (J).vertex i n (Finsupp.single 1 1) = π (g i) * π (h i) ^ n * π (T 2 i) := by
  simp only [factors, translation_single_one]

private theorem kappa (i : Fin 4) :
    2 * (J).vertex i 2 (Finsupp.single 2 1) =
      π (h i) * (2 * π (T 3 i) + π (T 2 i) ^ 2) := by
  have e := translated_pair (1 : K) 1 (by ring) (fun n i ↦ π (T n i)) i
  have s := translation_square (fun n i ↦ π (T n i)) i
  change 2 * (π (g i) * π (h i) ^ 2 * Tr i (Finsupp.single 2 1)) = _
  rw [sq, ← mul_assoc (π (g i)), norm jet, one_mul]
  linear_combination 2 * π (h i) * e - π (h i) * s

private theorem square (i : Fin 4) :
    2 * (J).vertex i 2 (Finsupp.single 1 2) = π (h i) * π (T 2 i) ^ 2 := by
  change 2 * (π (g i) * π (h i) ^ 2 * Tr i (Finsupp.single 1 2)) = _
  rw [sq, ← mul_assoc (π (g i)), norm jet, one_mul, mul_left_comm, translation_square]

private theorem adjoint (i j : Fin 4) :
    L i j * π (h j) = L j i * π (h i) := by
  rw [← edge_zero X (order_two jet), ← edge_zero X (order_two jet)]
  exact (J).swap 0 0 (by decide) i j

private theorem twice_term (a : Fin 4 → Series) (i j k : Fin 4) (d : Fin 17) :
    2 * monomial (J).vertex (fun n t ↦ (J).leg n t a) (J).edge (Finsupp.single 1)
      (Finsupp.single 2 1) i j k d = π (twice h R T a i j k d) := by
  have h0 (p) : (J).vertex p 0 (Finsupp.single 1 0) = π (g p) := by
    rw [empty jet, pow_zero, mul_one]
  have h1 (p) : (J).vertex p 1 (Finsupp.single 1 0) = 1 := by
    rw [empty jet, pow_one, norm jet]
  have h2 (p) : (J).vertex p 2 (Finsupp.single 1 0) = π (h p) := by
    rw [empty jet, sq, ← mul_assoc, norm jet, one_mul]
  have v1 (p) : (J).vertex p 1 (Finsupp.single 1 1) = π (T 2 p) := by
    rw [one jet, pow_one, norm jet, one_mul]
  have v2 (p) : (J).vertex p 2 (Finsupp.single 1 1) = π (h p) * π (T 2 p) := by
    rw [one jet, sq, ← mul_assoc (π (g p)), norm jet, one_mul]
  have l0 (p) : (J).leg 0 p a = π (a p) := GiventalNovikovGraphAction.leg_zero jet p a
  have l1 (p) : (J).leg 1 p a = -π ((R 1 *ᵥ a) p) := by
    rw [GiventalUnitBoundary.leg_one jet (by decide)]
    simp only [mulVec, dotProduct, map_sum, map_mul]
  have l2 (p) : (J).leg 2 p a = -π (((R 2 - R 1 * R 1) *ᵥ a) p) := by
    have ht : (J).leg 2 p a = -(∑ t, B p t * π (a t)) := leg_two X (order_two jet) p a
    rw [ht]
    simp only [SurfaceQuadratic.projectedCorrection, SurfaceQuadratic.projectedLoop,
      mulVec, dotProduct, map_sum, map_mul, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.map_apply, map_sub]
  have e0 (p q) : (J).edge 0 0 p q = π (R 1 p q) * π (h q) :=
    edge_zero X (order_two jet) p q
  have e1 (p q) : (J).edge 1 0 p q = π ((R 2 - R 1 * R 1) p q) * π (h q) := by
    have ht : (J).edge 1 0 p q = B p q * π (h q) := edge_one X (order_two jet) p q
    rw [ht]
    simp only [SurfaceQuadratic.projectedCorrection, SurfaceQuadratic.projectedLoop,
      map_sum, map_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, map_sub]
  have e2 (p q) : (J).edge 0 1 p q = π ((R 2 - R 1 * R 1) q p) * π (h p) := by
    rw [(J).swap 0 1 (by decide), e1]
  fin_cases d <;>
    simp only [monomial, twice, Fin.reduceFinMk, Matrix.cons_val,
      h0, h1, h2, v1, v2, l0, l1, l2, e0, e1, e2, map_mul, map_add, map_neg, map_pow,
      map_ofNat, one_mul, mul_one]
  all_goals try ring1
  · rw [← mul_assoc, kappa jet]
  · rw [← mul_assoc, square jet]
  · linear_combination
      2 * π (a j) * π (R 1 i j) * π (R 1 j k) * π (h k) * norm jet j
  · have had : π (R 1 i j) * π (h j) = π (R 1 j i) * π (h i) := adjoint jet i j
    linear_combination 2 * π (g i) * π (a i) * π (R 1 i j) * π (h j) * had +
      2 * π (a i) * π (R 1 i j) * π (h j) * π (R 1 j i) * norm jet i
  · linear_combination 2 * π (a j) * π (R 1 i i) * π (R 1 i j) * π (h j) * norm jet i
  · linear_combination 2 * π (a i) * π (R 1 i i) * π (R 1 i j) * π (h j) * norm jet i
  · linear_combination 2 * π (a i) * π (R 1 i i)^2 * π (h i) * norm jet i

omit jet in
private theorem symmetry_pos (d : Fin 17) : 0 < (profiles d).symmetry := by
  fin_cases d <;> decide +kernel

/-- A basis entry uses the entire moving column. The row for the ruling
cannot enter a splitting of twice the exceptional curve. -/
def entry (P : Mat) (h : Fin 4 → Series) (R : ℕ → Mat) (T : ℕ → Fin 4 → Series)
    (t : Fin 4) (d : Fin 17) : Coefficient :=
  colorSum (count d) (fun i j k ↦ twice h R T (fun r ↦ P r t) i j k d β) /
    (2 * ((profiles d).symmetry : Coefficient))

local notation "out" => (coeffAtLinear (Subtype.mk β double_mem) : K →ₗ[Coefficient] Coefficient)

private theorem scaled (a : Fin 4 → Series) (d : Fin 17) :
    (2 * ((profiles d).symmetry : K)) *
        (J).stratumCoefficient (columns d) (fun _ ↦ a) =
      colorSum (count d) (fun i j k ↦ π (twice h R T a i j k d)) := by
  have hs : ((profiles d).symmetry : K) *
      algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ = 1 := by
    have hn : ((profiles d).symmetry : ℚ) ≠ 0 := by
      exact_mod_cast (symmetry_pos d).ne'
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ hn, map_one]
  rw [contract, ← mul_assoc, mul_assoc 2, hs, mul_one]
  unfold colorSum
  split
  · simp only [Finset.mul_sum, twice_term jet]
  split <;> simp only [Finset.mul_sum, twice_term jet]

/-- Kernel comparison between the surface action and the explicit
seventeen color sums, including every intermediate Novikov product. -/
theorem weight (t : Fin 4) (d : Fin 17) :
    frame.surfaceTermWeight jet β double_mem (columns d) (fun _ ↦ Pi.single t 1) =
      entry P h R T t d := by
  have hs := congrArg out (scaled jet (fun r ↦ P r t) d)
  have extract (z : Series) : out (π z) = z β := coeffAt_project _ _
  rw [mul_assoc, two_mul, map_add, ← two_mul, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, ← mul_assoc] at hs
  rw [GiventalNovikovFrame.Certified.surfaceTermWeight, entry, eq_div_iff]
  · rw [mul_comm]
    simp only [Matrix.mulVec_single_one]
    unfold colorSum at hs ⊢
    split_ifs at hs ⊢ <;> simp only [map_sum, extract] at hs <;> exact hs
  · have hn : ((profiles d).symmetry : Coefficient) ≠ 0 := by
      exact_mod_cast (symmetry_pos d).ne'
    exact mul_ne_zero two_ne_zero hn

end AxiomaticGW.GKM.HirzebruchTwoMarkedJetQuadratic
