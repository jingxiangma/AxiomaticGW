/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetHigher
public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
public import AxiomaticGW.GKM.GiventalQuadraticTranslation

/-! # Full Novikov products for the forty-nine cubic columns at 2E

The ordered products use the signed adjoint leg and both flag powers of
each edge. The translation includes every collision of up to three
forgotten markings. The 2E coefficient is taken after multiplication.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedJetCubic

open EquivariantCoefficients (Coefficient)
open GiventalNovikovEdge (project rationalAlgebra Coefficients)
open GiventalNovikovGraphAction (factors coeffAt_project coeffAtLinear)
open GiventalGraphAction (translation translation_zero translation_single_one translation_square)
open PrimitiveNovikovWindow.QuadraticContraction (translated_pair)
open UnmarkedGenusTwoFactors (cubic_coefficients)
open HirzebruchTwoMarkedContraction (colorSum)
open HirzebruchTwoMarkedCubicContraction (contract count monomial)
open HirzebruchTwoWindow (double_mem)
open GenusTwoClassicalCubicRows (columns profiles)
open DecoratedStableGraph (kappaVector kappaIndex)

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
local notation "Tr" => translation (fun n i ↦ π (T n i))

/-- Inverse symmetry constants in the coefficient ring. -/
def reciprocal (n : ℕ) : Series :=
  NovikovSeries.C D (algebraMap ℚ Coefficient (n : ℚ)⁻¹)

/-- The seven profiles that occur at total κ degree at most three.
The mixed term counts all three ways to join a pair of the three marks. -/
def shift (T : ℕ → Fin 4 → Series) (i : Fin 4) : ℕ → ℕ → ℕ → Series
  | 0, 0, 0 => 1
  | 1, 0, 0 => T 2 i
  | 2, 0, 0 => T 2 i ^ 2 * reciprocal 2
  | 0, 1, 0 => T 3 i + T 2 i ^ 2 * reciprocal 2
  | 3, 0, 0 => T 2 i ^ 3 * reciprocal 6
  | 1, 1, 0 => T 2 i * T 3 i + 3 * (T 2 i ^ 3 * reciprocal 6)
  | 0, 0, 1 => T 4 i + T 2 i * T 3 i + 2 * (T 2 i ^ 3 * reciprocal 6)
  | _, _, _ => 0

private theorem vector (m n p : ℕ) :
    kappaVector 4 ![m, n, p, 0] =
      Finsupp.single 1 m + Finsupp.single 2 n + Finsupp.single 3 p := by
  let f : ℕ+ →₀ ℕ := Finsupp.single 1 m + Finsupp.single 2 n + Finsupp.single 3 p
  have e : (fun j : Fin 4 ↦ f (kappaIndex 4 j)) = ![m, n, p, 0] := by
    funext j
    fin_cases j <;> simp +decide only [f, Finsupp.add_apply, Finsupp.single_apply, ite_true,
      ite_false, add_zero, zero_add, Matrix.cons_val, Fin.reduceFinMk]
  rw [← e]
  apply DecoratedStableGraph.kappaVector_truncate
  intro k hk
  have h₁ : k ≠ 1 := by rintro rfl; exact (by decide : ¬4 < (1 : ℕ+).val) hk
  have h₂ : k ≠ 2 := by rintro rfl; exact (by decide : ¬4 < (2 : ℕ+).val) hk
  have h₃ : k ≠ 3 := by rintro rfl; exact (by decide : ¬4 < (3 : ℕ+).val) hk
  simp only [f, Finsupp.add_apply, Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂,
    Finsupp.single_eq_of_ne h₃, add_zero]

private theorem project_shift (i : Fin 4) (m n p : ℕ) (hd : m + 2 * n + 3 * p ≤ 3) :
    Tr i (kappaVector 4 ![m, n, p, 0]) = π (shift T i m n p) := by
  have h₂ : π (reciprocal 2) = algebraMap ℚ K (2 : ℚ)⁻¹ := by
    change algebraMap ℚ K ((↑(2 : ℕ) : ℚ)⁻¹) = _
    rw [Nat.cast_ofNat]
  have h₆ : π (reciprocal 6) = algebraMap ℚ K (6 : ℚ)⁻¹ := by
    change algebraMap ℚ K ((↑(6 : ℕ) : ℚ)⁻¹) = _
    rw [Nat.cast_ofNat]
  have half : 2 * algebraMap ℚ K (2 : ℚ)⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  have sq := translation_square (fun n i ↦ π (T n i)) i
  have pair := translated_pair (1 : K) 1 (by ring) (fun n i ↦ π (T n i)) i
  have cube := cubic_coefficients (fun n i ↦ π (T n i)) i
  rw [vector]
  obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
      (m = 0 ∧ n = 0 ∧ p = 0) ∨ (m = 1 ∧ n = 0 ∧ p = 0) ∨
      (m = 2 ∧ n = 0 ∧ p = 0) ∨ (m = 0 ∧ n = 1 ∧ p = 0) ∨
      (m = 3 ∧ n = 0 ∧ p = 0) ∨ (m = 1 ∧ n = 1 ∧ p = 0) ∨
      (m = 0 ∧ n = 0 ∧ p = 1) := by omega
  all_goals simp only [Finsupp.single_zero, add_zero, zero_add, shift, map_one, map_add, map_mul,
    map_pow, map_ofNat, h₂, h₆, translation_zero, translation_single_one]
  · rw [← sq, mul_assoc, mul_comm (Tr i _), ← mul_assoc, half, one_mul]
  · rw [← sq]
    linear_combination pair - sq - Tr i (Finsupp.single 1 2) * half
  · exact cube.2.2
  · exact cube.2.1
  · exact cube.1

/-- Moving norms, including the contributions of every forgotten marking. -/
def vertex (g h : Fin 4 → Series) (T : ℕ → Fin 4 → Series)
    (i : Fin 4) (genus m n p : ℕ) : Series :=
  g i * h i ^ genus * shift T i m n p

/-- Apply the signed adjoint to the moving insertion before extracting a curve. -/
def leg (g h : Fin 4 → Series) (R : ℕ → Mat) (a : Fin 4 → Series) (p : ℕ) (i : Fin 4) :
    Series :=
  ∑ j, h i * ((-1)^p * R p j i) * g j * a j

/-- The ordered graph product with the complete moving metric and loop. -/
def product (g h : Fin 4 → Series) (R : ℕ → Mat) (T : ℕ → Fin 4 → Series)
    (a : Fin 4 → Series) (i j k : Fin 4) (d : Fin 49) : Series :=
  monomial (vertex g h T) (leg g h R a) (GiventalMetricEdge.edge g h R) i j k d

private theorem project_vertex (i : Fin 4) (genus m n p : ℕ) (hd : m + 2 * n + 3 * p ≤ 3) :
    HirzebruchTwoMarkedCubicContraction.vertex J i genus m n p =
      π (vertex g h T i genus m n p) := by
  simp only [HirzebruchTwoMarkedCubicContraction.vertex, factors, vertex, project_shift i m n p hd,
    map_mul, map_pow]

private theorem project_leg (a : Fin 4 → Series) (p : ℕ) (i : Fin 4) :
    (J).leg p i a = π (leg g h R a p i) := by
  simp only [factors, GiventalNovikovEdge.inverseLeg, leg, map_sum, map_mul, map_pow,
    map_neg, map_one]

private theorem project_edge (p q : ℕ) (i j : Fin 4) :
    (J).edge p q i j = π (GiventalMetricEdge.edge g h R p q i j) := by
  simp only [factors, GiventalNovikovEdge.edge, GiventalMetricEdge.edge,
    GiventalMetricEdge.numerator, map_sum, map_mul, map_pow, map_neg, map_one, map_sub,
    apply_ite π, map_zero, Matrix.map_apply]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
-- Project up to three vertices and three ordered edges for each of the 49 representatives.
private theorem project_product (a : Fin 4 → Series) (i j k : Fin 4) (d : Fin 49) :
    monomial (HirzebruchTwoMarkedCubicContraction.vertex J) (fun n t ↦ (J).leg n t a)
        (J).edge i j k d = π (product g h R T a i j k d) := by
  fin_cases d <;> simp (disch := decide) only [product, monomial, Fin.reduceFinMk, Matrix.cons_val,
    project_vertex jet, project_leg jet, project_edge jet, map_mul, map_one]

/-- Raw cubic coefficient in the flat basis. The graph order is divided out once. -/
def entry (P : Mat) (g h : Fin 4 → Series) (R : ℕ → Mat) (T : ℕ → Fin 4 → Series)
    (t : Fin 4) (d : Fin 49) : Coefficient :=
  colorSum (count d) (fun i j k ↦ product g h R T (fun r ↦ P r t) i j k d β) /
    ((profiles d).symmetry : Coefficient)

private theorem symmetry_pos (d : Fin 49) : 0 < (profiles d).symmetry := by
  fin_cases d <;> decide +kernel

local notation "out" => (coeffAtLinear (Subtype.mk β double_mem) : K →ₗ[Coefficient] Coefficient)

private theorem scaled (a : Fin 4 → Series) (d : Fin 49) :
    ((profiles d).symmetry : K) * (J).stratumCoefficient (columns d) (fun _ ↦ a) =
      colorSum (count d) (fun i j k ↦ π (product g h R T a i j k d)) := by
  have hs : ((profiles d).symmetry : K) *
      algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ = 1 := by
    have hn : ((profiles d).symmetry : ℚ) ≠ 0 := by
      exact_mod_cast (symmetry_pos d).ne'
    rw [← map_natCast (algebraMap ℚ K), ← map_mul, mul_inv_cancel₀ hn, map_one]
  rw [contract, ← mul_assoc, hs, one_mul]
  exact congrArg (colorSum (count d)) (by funext i j k; exact project_product jet a i j k d)

/-- The packet coefficient agrees with the explicit cubic color sum, retaining
every E+E convolution in the 2E coefficient. -/
theorem weight (t : Fin 4) (d : Fin 49) :
    frame.surfaceTermWeight jet β double_mem (columns d) (fun _ ↦ Pi.single t 1) =
      entry P g h R T t d := by
  have hs := congrArg out (scaled jet (fun r ↦ P r t) d)
  have extract (z : Series) : out (π z) = z β := coeffAt_project _ _
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul] at hs
  rw [GiventalNovikovFrame.Certified.surfaceTermWeight, entry, eq_div_iff]
  · rw [mul_comm]
    simp only [Matrix.mulVec_single_one]
    unfold colorSum at hs ⊢
    split_ifs at hs ⊢ <;> simp only [map_sum, extract] at hs <;> exact hs
  · exact_mod_cast (symmetry_pos d).ne'

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {A : ∀ genus S, [Fintype S] → StrataRealization C genus S}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {ψ : PsiClasses C}
    (L : GiventalKappaRealization.Laws A U S N ψ)

include L in
/-- Assemble all surviving columns before integration, under the realization
laws that remove only the thirteen decorations of excess local dimension. -/
theorem cubic (t : Fin 4) :
    HirzebruchTwoMarkedDegree.part 3
        (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single t 1)) =
      ∑ d : Fin 49, entry P g h R T t d •
        (A 2 (Fin 1)).map (StrataModule.basis (columns d)) := by
  rw [HirzebruchTwoMarkedJetHigher.cubic_basis frame jet L]
  simp only [weight frame jet]

end AxiomaticGW.GKM.HirzebruchTwoMarkedJetCubic
