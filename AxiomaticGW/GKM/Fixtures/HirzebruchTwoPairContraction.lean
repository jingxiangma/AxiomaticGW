/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticUnitIntegral
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.Fixtures.GeneratorProjection

/-! # Elliptic quadratic contraction along the exceptional wall

Keep both exceptional coefficients, so that products of two first-order
off-diagonal entries survive. After using the symplectic diagonal identity
the nineteen top strata depend on a single scalar on the wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairQuadraticTrace (contraction)
open GiventalNovikovGraphAction GiventalNovikovEdge

section Wall
variable {K : Type*} [CommRing K]

local notation "M" => Matrix (Fin 4) (Fin 4) K

/-- The exceptional edge joins vertices one and three. -/
def Supported (L : M) : Prop :=
  ∀ i j, i ≠ j → (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → L i j = 0

/-- Multiplier of the two differences across the wall. The last three
terms are the repeated direction and the two oriented return paths. -/
def obstruction (L Q : M) : K :=
  Q 1 3 + Q 3 1 + (12*L 1 1 - L 3 3)*L 1 3 + (12*L 3 3 - L 1 1)*L 3 1 +
    2*(L 1 3*L 1 3 + L 3 1*L 3 1) - 12*L 1 3*L 3 1

set_option maxHeartbeats 900000 in
-- Expand all four vertex sums and normalize the polynomial identity in the six wall entries.
/-- This calculation uses the symplectic diagonal identity before
extracting the curve, so it also retains the interior splitting. -/
theorem contraction_wall (L Q : M) (A B : Fin 4 → K)
    (hl : Supported L) (hq : Supported Q)
    (hd : ∀ i, 2 * (Q - L * L) i i + (L * L) i i = 0) :
    contraction L (Q - L * L) A B =
      obstruction L Q * ((A 1 - A 3) * (B 1 - B 3)) := by
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  unfold Supported at hl hq
  simp (disch := decide) only [contraction, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_four, hl, hq, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h0 h1 h2 h3 ⊢
  unfold obstruction
  linear_combination 12 * A 0 * B 0 * h0 + 12 * A 1 * B 1 * h1 +
    12 * A 2 * B 2 * h2 + 12 * A 3 * B 3 * h3

end Wall

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "S" => NovikovSeries D₁ Coefficient
local notation "B" => Coefficients D₁ Coefficient 2

/-- The exceptional coefficient of a product has two exterior terms
and one interior term. -/
theorem mul_double (a b : S) :
    (a*b) β = a 0 * b β + (a ε * b ε + a β * b 0) := by
  change NovikovSeries.coeff D₁ β (a*b) = _
  rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rfl

/-- Retain precisely the three classes on the exceptional ray through
energy two. In particular, the ruling is removed despite its energy. -/
def rayIdeal : Ideal S where
  carrier := {x | x 0 = 0 ∧ x ε = 0 ∧ x β = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨a₀,a₁,a₂⟩ ⟨b₀,b₁,b₂⟩
    exact ⟨show a 0 + b 0 = 0 by rw [a₀, b₀, add_zero],
      show a ε + b ε = 0 by rw [a₁, b₁, add_zero], show a β + b β = 0 by rw [a₂, b₂, add_zero]⟩
  smul_mem' := by
    rintro a b ⟨b₀,b₁,b₂⟩
    have he : SmallQuantumGeneratorComparison.generator X 0 = ε := by decide +kernel
    let p := GeneratorProjection.extract X Coefficient 0
    have h : p b = 0 := TrivSqZeroExt.ext b₀ (by
      change b (SmallQuantumGeneratorComparison.generator X 0) = 0
      rw [he, b₁])
    have z : p (a * b) = 0 := by rw [map_mul, h, mul_zero]
    refine ⟨congrArg TrivSqZeroExt.fst z, ?_, ?_⟩
    · change (a*b) ε = 0
      rw [← he]
      exact congrArg TrivSqZeroExt.snd z
    · change (a*b) β = 0
      rw [mul_double, b₀, b₁, b₂, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

local notation "ρ" => Ideal.Quotient.mk rayIdeal
local notation "π" => project D₁ 2

/-- Projection of the entire truncated coefficient ring, before taking
the graph contraction. -/
def rayMap : B →+* (S ⧸ rayIdeal) :=
  Ideal.Quotient.lift _ ρ fun _ hf ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
    ⟨hf _ zero_mem, hf _ exceptional_mem, hf _ double_mem⟩

theorem rayMap_project (a : S) : rayMap (π a) = ρ a := rfl

theorem rayMap_vanish (a : B) (h : rayMap a = 0) : coeffAt ⟨β, double_mem⟩ a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  change coeffAt ⟨β, double_mem⟩ (π a) = 0
  rw [coeffAt_project]
  exact (show a ∈ rayIdeal from Ideal.Quotient.eq_zero_iff_mem.mp h).2.2

section Map

variable {K R : Type*} [CommRing K] [CommRing R] (p : K →+* R)
    (L Q : Matrix (Fin 4) (Fin 4) K)

private theorem map_contraction (A V : Fin 4 → K) :
    p (contraction L Q A V) =
      contraction (L.map p) (Q.map p) (p ∘ A) (p ∘ V) := by
  simp only [contraction, Matrix.map_apply, Function.comp_apply,
    map_sum, map_mul, map_add, map_neg, map_pow, map_ofNat]

private theorem map_obstruction :
    p (obstruction L Q) = obstruction (L.map p) (Q.map p) := by
  simp only [obstruction, Matrix.map_apply, map_add, map_mul, map_sub, map_ofNat]

private theorem map_square (i j : Fin 4) :
    p ((L * L) i j) = (L.map p * L.map p) i j := by
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply]

end Map

local notation "Mat" => Matrix (Fin 4) (Fin 4) S

/-- Data needed from the two loop coefficients on the exceptional ray. -/
structure WallTest (R : ℕ → Mat) : Prop where
  linear : Supported ((R 1).map ρ)
  quadratic : Supported ((R 2).map ρ)
  vanish : obstruction (R 1) (R 2) ∈ rayIdeal

open SurfaceQuadratic (projectedLoop projectedCorrection)

variable {g h : Fin 4 → S} {R : ℕ → Mat} {T : ℕ → Fin 4 → S}
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T) (test : WallTest R)

include jet test in
/-- The unweighted contraction vanishes on this entire ray up to 2E.
The two columns may themselves depend on the curve. -/
theorem contraction_zero (A V : Fin 4 → B) :
    coeffAt ⟨β, double_mem⟩
      (contraction (projectedLoop X 2 R) (projectedCorrection X 2 R) A V) = 0 := by
  apply rayMap_vanish
  let L := (R 1).map ρ
  let Q := (R 2).map ρ
  have linear : (projectedLoop X 2 R).map rayMap = L := rfl
  have correction : (projectedCorrection X 2 R).map rayMap = Q - L * L := by
    funext i j
    rw [Matrix.map_apply, projectedCorrection, Matrix.sub_apply, map_sub, map_square, linear]
    rfl
  have diag (i : Fin 4) : 2 * (Q - L * L) i i + (L * L) i i = 0 := by
    have ha := congrArg rayMap (SurfaceQuadratic.projectedCorrection_diagonal X jet i)
    have e : rayMap (projectedCorrection X 2 R i i) = (Q - L * L) i i :=
      congrFun (congrFun correction i) i
    rw [map_add, map_mul, map_ofNat, e, map_square, linear,
      map_zero] at ha
    exact ha
  have hz : obstruction L Q = 0 := by
    rw [show obstruction L Q = ρ (obstruction (R 1) (R 2)) from (map_obstruction ..).symm]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr test.vanish
  rw [map_contraction, linear, correction, contraction_wall L Q _ _ test.linear test.quadratic diag,
    hz, zero_mul]

/-- Coefficients of the first two orders used to test the wall
polynomial on an exact input packet. -/
theorem mul_first (a b : S) :
    (a*b) ε = a 0 * b ε + a ε * b 0 := by
  rw [← show SmallQuantumGeneratorComparison.generator X 0 = ε by decide +kernel,
    ← GeneratorProjection.snd_extract X Coefficient 0 (a * b), map_mul,
    TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
  rw [mul_comm (GeneratorProjection.extract X Coefficient 0 b).fst]
  rfl

theorem mul_constant (a b : S) : (a*b) 0 = a 0 * b 0 :=
  map_mul (GiventalNovikovClassical.augmentation D₁) a b

theorem mul_twelve (a : S) (b : (X).Curve) : (12 * a) b = 12 * a b := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat, NovikovSeries.coeff_apply] using
    map_nsmul (NovikovSeries.coeff D₁ b) 12 a

theorem mul_two (a : S) (b : (X).Curve) : (2 * a) b = 2 * a b := by
  rw [two_mul, two_mul]
  rfl

theorem add_coeff (a b : S) (c : (X).Curve) : (a + b) c = a c + b c := rfl
theorem sub_coeff (a b : S) (c : (X).Curve) : (a - b) c = a c - b c := rfl

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
