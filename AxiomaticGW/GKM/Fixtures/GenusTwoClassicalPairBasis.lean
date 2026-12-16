/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairGeometry
public import AxiomaticGW.GKM.Fixtures.GenusTwoPairHodgeMoments
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticHigher
public import AxiomaticGW.GKM.RegularSpecialization
public import AxiomaticGW.GW.Descendants.DegreeZeroComparison

/-! # Ordinary specialization of two-marked genus-two constant maps

Multiplication by the tangent Chern classes absorbs the Euler denominators
in the fixed-point sum. The complete metric and product in the toric basis
then specialize to the ordinary surface metric and cup product.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoClassicalPairBasis
open Matrix EquivariantCoefficients EquivariantCalibrationReplay
open GenusTwoPairHodgeMoments (coefficient tangentFactor weight reduced_eq_weight)
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (tangent tangent_frame tangent_ne_zero)
open PrimitiveElliptic (eulerState eulerState_correct)

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]

/-- Multiply a state by one basis insertion using the given product coefficients. -/
def multiplyBasis (m : ι → ι → ι → K) (v : ι → K) (a : ι) : ι → K :=
  ∑ i, v i • m i a

/-- The four Hodge sectors use respectively the negative first Chern class, its
square, the negative mixed Chern product, and the square of the Euler class. -/
def chernPairing (g : Matrix ι ι K) (m : ι → ι → ι → K) (c e : ι → K)
    (a b : ι) (d : ℕ) : K :=
  let pair (u v : ι → K) := u ⬝ᵥ (g *ᵥ v)
  match d with
  | 2 => -pair (Pi.single a 1) (multiplyBasis m c b)
  | 3 => pair (multiplyBasis m c a) (multiplyBasis m c b)
  | 4 => -pair (multiplyBasis m c a) (multiplyBasis m e b)
  | 5 => pair (multiplyBasis m e a) (multiplyBasis m e b)
  | _ => 0

variable (X : SurfaceTarget)

private theorem restrict_product (v : Index X → Coefficient) (a : Index X) :
    (request X).restrictions *ᵥ multiplyBasis (tables X).products v a =
      ((request X).restrictions *ᵥ v) * (request X).restrictions.col a := by
  have h := accepted X
  rw [← h.restrictions_eq]
  simp only [multiplyBasis, mulVec_sum, mulVec_smul, h.products_eq]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Matrix.col_apply,
    mulVec_apply_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem metric_pair (u v : Index X → Coefficient) :
    u ⬝ᵥ ((tables X).metric *ᵥ v) =
      ∑ i, ((request X).restrictions *ᵥ u) i * ((request X).restrictions *ᵥ v) i /
        (request X).euler i := by
  have h := accepted X
  rw [h.metric_eq, h.restrictions_eq, h.euler_eq, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

/-- The complete fixed-point sum for two ordered toric basis insertions, before specialization. -/
def value (a b : Index X) (p q : ℕ) : Coefficient :=
  ∑ i, ((request X).restrictions i a * (request X).restrictions i b) *
    weight p q (tangent X i 0) (tangent X i 1)

/-- Outside the four Hodge sectors the full equivariant function vanishes. -/
theorem value_zero (a b : Index X) (p q : ℕ) (h : p + q < 2 ∨ 5 < p + q) :
    value X a b p q = 0 := by
  simp only [value, GenusTwoPairHodgeMoments.weight_zero p q _ _ h, mul_zero,
    Finset.sum_const_zero]

/-- Reassemble the fixed-point denominators in the transported metric before specialization. -/
theorem value_eq_chern (a b : Index X) (p q : ℕ) :
    value X a b p q = (coefficient p q : Coefficient) *
      chernPairing (tables X).metric (tables X).products (tables X).c1
        (eulerState X) a b (p + q) := by
  have hc := (accepted X).c1_eq
  rw [(accepted X).restrictions_eq] at hc
  unfold value
  simp only [GenusTwoPairHodgeMoments.weight, mul_left_comm _ (coefficient _ _ : Coefficient),
    ← Finset.mul_sum]
  congr 1
  generalize p + q = d
  rcases d with _ | _ | _ | _ | _ | _ | d
  all_goals simp only [chernPairing, tangentFactor, metric_pair, restrict_product, hc,
    eulerState_correct, mulVec_single_one, Pi.mul_apply, Matrix.col_apply, ← Finset.sum_neg_distrib,
    mul_zero, Finset.sum_const_zero]
  all_goals apply Finset.sum_congr rfl
  all_goals intro i _
  all_goals simp only [(tangent_frame X i).1, (tangent_frame X i).2]
  all_goals field_simp [tangent_ne_zero X i 0, tangent_ne_zero X i 1] <;> ring

private theorem rational_regular (s : ℚ) : Specializes (s : Coefficient) s := by
  simpa only [embed_C, atZero, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using
    specializes_of_eq_polynomial (MvPolynomial.C s) rfl

private theorem neg_regular {f : Coefficient} {v : ℚ} (h : Specializes f v) :
    Specializes (-f) (-v) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul] using (rational_regular (-1)).mul h

private theorem basis_regular (i j : Index X) :
    Specializes ((Pi.single i 1 : Index X → Coefficient) j) ((Pi.single i 1 : Index X → ℚ) j) := by
  by_cases h : j = i
  · subst j
    simpa only [Pi.single_eq_same, Rat.cast_one] using rational_regular 1
  · simpa only [Pi.single_eq_of_ne h, Rat.cast_zero] using rational_regular 0

private theorem product_regular (v : Index X → Coefficient) (z : Index X → ℚ)
    (hv : ∀ i, Specializes (v i) (z i)) (a j : Index X) :
    Specializes (multiplyBasis (tables X).products v a j)
      (multiplyBasis (request X).ordinaryProducts z a j) := by
  simp only [multiplyBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Specializes.sum _ _ _ fun i _ ↦ (hv i).mul ((accepted X).products_specialize i a j)

private theorem pair_regular (u v : Index X → Coefficient) (z t : Index X → ℚ)
    (hu : ∀ i, Specializes (u i) (z i)) (hv : ∀ i, Specializes (v i) (t i)) :
    Specializes (u ⬝ᵥ ((tables X).metric *ᵥ v)) (z ⬝ᵥ ((request X).ordinaryMetric *ᵥ t)) := by
  exact Specializes.sum Finset.univ _ _ fun i _ ↦ (hu i).mul
    (Specializes.sum Finset.univ _ _ fun j _ ↦ ((accepted X).metric_specializes i j).mul (hv j))

/-- Ordinary Euler class in the original basis, equal to the Euler characteristic times a point. -/
def ordinaryEuler : Index X → ℚ := Pi.single (Fin.last (X.blowups + 2)) (X.blowups + 3 : ℚ)

private theorem euler_regular (i : Index X) :
    Specializes (eulerState X i) (ordinaryEuler X i) := by
  have regular (P : Polynomial) (v : ℚ) (h : atZero P = v) : Specializes (embed P) v :=
    h ▸ specializes_of_eq_polynomial P rfl
  have two : (2 : Coefficient) = embed 2 := (map_ofNat embed 2).symm
  have three : (3 : Coefficient) = embed 3 := (map_ofNat embed 3).symm
  have four : (4 : Coefficient) = embed 4 := (map_ofNat embed 4).symm
  have five : (5 : Coefficient) = embed 5 := (map_ofNat embed 5).symm
  cases X <;> fin_cases i <;>
    norm_num [eulerState, ordinaryEuler, Pi.single_apply, Fin.last, SurfaceTarget.blowups,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;>
    simp only [← embed_X_zero, ← embed_X_one, two, three, four, five, ← map_neg,
      ← map_add, ← map_sub, ← map_pow, ← map_mul] <;>
    apply regular <;> norm_num [atZero, map_ofNat]

private theorem sector_regular (a b : Index X) (d : ℕ) :
    Specializes (chernPairing (tables X).metric (tables X).products (tables X).c1
      (eulerState X) a b d) (chernPairing (request X).ordinaryMetric (request X).ordinaryProducts
      (request X).ordinaryC1 (ordinaryEuler X) a b d) := by
  have hc := product_regular X _ _ (accepted X).c1_specializes
  have he := product_regular X _ _ (euler_regular X)
  rcases d with _ | _ | _ | _ | _ | _ | d
  all_goals first
    | exact neg_regular (pair_regular X _ _ _ _ (basis_regular X a) (hc b))
    | exact pair_regular X _ _ _ _ (hc a) (hc b)
    | exact neg_regular (pair_regular X _ _ _ _ (hc a) (he b))
    | exact pair_regular X _ _ _ _ (he a) (he b)
    | simpa only [chernPairing, Rat.cast_zero] using rational_regular 0

/-- Intersection with the anticanonical class when the insertion is a divisor. -/
def divisorDegree {Y : SurfaceTarget} : SurfaceBasisLabel Y → ℚ
  | .hyperplane => 3
  | .exceptional _ => 1
  | _ => 0

/-- The ordinary Chern pairing for a fixed total cotangent power. -/
def ordinarySector (a b : Index X) (d : ℕ) : ℚ :=
  let i := SmallQuantumGeneratorComparison.state X a
  let j := SmallQuantumGeneratorComparison.state X b
  match d with
  | 2 => -((if i = .unit then divisorDegree j else 0) +
             (if j = .unit then divisorDegree i else 0))
  | 3 => if i = .unit ∧ j = .unit then 9 - (X.blowups : ℚ) else 0
  | _ => 0

/-- Ordinary genus-two constant-map value with the full ordered basis and cotangent powers. -/
def ordinary (a b : Index X) (p q : ℕ) : ℚ := coefficient p q * ordinarySector X a b (p + q)

private theorem evaluate_ordinary (a b : Index X) (d : ℕ) :
    chernPairing (request X).ordinaryMetric (request X).ordinaryProducts
      (request X).ordinaryC1 (ordinaryEuler X) a b d = ordinarySector X a b d := by
  have h (Y : SurfaceTarget) : ∀ (a b : Index Y) (s : Fin 6),
      chernPairing (request Y).ordinaryMetric (request Y).ordinaryProducts
        (request Y).ordinaryC1 (ordinaryEuler Y) a b s.val = ordinarySector Y a b s.val := by
    cases Y <;> decide +kernel
  by_cases hd : d < 6
  · exact h X a b ⟨d, hd⟩
  · obtain ⟨n, rfl⟩ : ∃ n, d = n+6 := ⟨d-6, by omega⟩
    rfl

/-- Every toric basis pair has a regular specialization at every pair of cotangent powers. -/
theorem specializes (a b : Index X) (p q : ℕ) : Specializes (value X a b p q)
    (ordinary X a b p q) := by
  rw [value_eq_chern, ordinary, ← evaluate_ordinary]
  exact (rational_regular _).mul (sector_regular X a b (p + q))

open GenusTwoLocalizationClass GenusTwoClassicalPairGeometry

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} {C : StableCurveCohomology Coefficient} {P : PsiClasses C}
    {I : StableCurveIntegration C}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (B : MarkedBaseChange PQ IQ P I 2) (R : CurveGeometry PQ IQ D)
    (hclass : RealizesClass X B Ω D)
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

include R hclass in
/-- The actual stable-map descendant equals the full fixed-point function under
the unintegrated constant-map identity and rational-tail comparison. -/
theorem geometric (K : RationalTailIntersection G T P) (a b : Index X) (p q : ℕ) :
    M.invariant I 2 (Fin 2) (stable 2) 0 ![p, q] ![Pi.single a 1, Pi.single b 1] =
      value X a b p q := by
  rw [K.invariant_zero_class, GenusTwoClassicalPairGeometry.ancestor X B Ω R hclass]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mulVec_single_one, col_apply,
    reduced_eq_weight, value]

include R hclass in
/-- The ordinary value of the stable-map descendant for every ordered basis pair. -/
theorem descendant_specializes (K : RationalTailIntersection G T P) (a b : Index X) (p q : ℕ) :
    Specializes (M.invariant I 2 (Fin 2) (stable 2) 0 ![p, q] ![Pi.single a 1, Pi.single b 1])
      (ordinary X a b p q) := by
  rw [geometric X Ω B R hclass K]
  exact specializes X a b p q

end AxiomaticGW.GKM.GenusTwoClassicalPairBasis
