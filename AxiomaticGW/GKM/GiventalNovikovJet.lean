/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalJet
public import AxiomaticGW.Coefficients.Novikov
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Positive Novikov jets in a split idempotent basis

Rows and columns use ordered unnormalized idempotents whose sum is the unit.
The diagonal metric norms `g` and inverse norms `h` may both vary with the
effective curve class. A packet contains each full class through energy `E`,
the loop through power `N`, and its translation through power `N + 1`.
Products convolve along actual effective splittings.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNovikovJet

open Matrix
open GiventalJet (matrixCoeff vectorCoeff)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
variable (D : EffectiveCurveMonoid B) [Fintype ι] [DecidableEq ι]

/-- Multiplication at a full effective class. -/
noncomputable def productCoeff (f g : NovikovSeries D K) (β : B) : K :=
  ∑ s ∈ D.splittings β, f s.1 * g s.2

/-- Two effective splittings distribute the class between the left loop, moving norm,
and right loop. The opposite parameter occurs only in the transposed left factor. -/
noncomputable def gramCoeff (g : ι → NovikovSeries D K)
    (R : ℕ → Matrix ι ι (NovikovSeries D K)) (n : ℕ) (β : B) (i j : ι) : K :=
  ∑ a ∈ Finset.range (n + 1), ∑ k, (-1 : K)^a *
    ∑ s ∈ D.splittings β, productCoeff D (R a k i) (g k) s.1 * R (n - a) k j s.2

/-- The coefficient of the translated unit under the submitted loop. -/
noncomputable def translationCoeff (R : ℕ → Matrix ι ι (NovikovSeries D K))
    (T : ℕ → ι → NovikovSeries D K) (n : ℕ) (β : B) (i : ι) : K :=
  ∑ a ∈ Finset.range (n + 1), ∑ j, productCoeff D (R a i j) (T (n - a) j) β

/-- The right side of the translated-unit equation in the curve monomial basis. -/
noncomputable def translationRhs (R : ℕ → Matrix ι ι (NovikovSeries D K)) :
    ℕ → B → ι → K
  | 0, _, _ => 0
  | n + 1, β, i => (∑ j, R n i j β) - if n = 0 ∧ β = 0 then 1 else 0

/-- Finite, class-preserving conditions in the supplied moving diagonal frame. -/
structure Certified (E N : ℕ) (g h : ι → NovikovSeries D K)
    (R : ℕ → Matrix ι ι (NovikovSeries D K)) (T : ℕ → ι → NovikovSeries D K) : Prop where
  /-- The two submitted metric weights are reciprocal through the energy bound. -/
  inverseMetric : ∀ β ∈ D.bounded E, ∀ i, productCoeff D (g i) (h i) β =
    if β = 0 then 1 else 0
  /-- At loop power zero the only coefficient is the identity at curve class zero. -/
  normalized : ∀ β ∈ D.bounded E, ∀ i j, R 0 i j β = if β = 0 ∧ i = j then 1 else 0
  /-- The opposite-parameter metric product recovers the moving norm. -/
  symplectic : ∀ n : Fin (N + 1), ∀ β ∈ D.bounded E, ∀ i j, gramCoeff D g R n β i j =
    if n.val = 0 ∧ i = j then g i β else 0
  /-- All submitted translation coefficients satisfy the flat-unit equation. -/
  flatUnit : ∀ n : Fin (N + 2), ∀ β ∈ D.bounded E, ∀ i,
    translationCoeff D R T n β i = translationRhs D R n β i

/-- The ideal of Novikov series invisible through the specified energy. -/
def energyIdeal (E : ℕ) : Ideal (NovikovSeries D K) where
  carrier := {f | ∀ β ∈ D.bounded E, f β = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' {f g} hf hg β hβ := by
    change f β + g β = 0
    rw [hf β hβ, hg β hβ, add_zero]
  smul_mem' r f hf β hβ := by
    change NovikovSeries.coeff D β (r * f) = 0
    rw [NovikovSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro s hs
    have hs' := congrArg D.energy ((D.mem_splittings s.1 s.2 β).mp hs)
    rw [map_add] at hs'
    have hβ' := (D.mem_bounded E β).mp hβ
    rw [NovikovSeries.coeff_apply, NovikovSeries.coeff_apply,
      hf s.2 ((D.mem_bounded _ _).mpr (by omega)), mul_zero]

omit [DecidableEq B] in
/-- Projection to the finite-energy quotient identifies exactly the coefficients in the packet. -/
theorem quotient_eq_iff (E : ℕ) (f g : NovikovSeries D K) :
    Ideal.Quotient.mk (energyIdeal D E) f = Ideal.Quotient.mk (energyIdeal D E) g ↔
      ∀ β ∈ D.bounded E, f β = g β := by
  rw [Ideal.Quotient.eq]
  change (∀ β ∈ D.bounded E, f β - g β = 0) ↔ _
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ sub_eq_zero

omit [DecidableEq B] in
theorem productCoeff_eq (f g : NovikovSeries D K) (β : B) :
    productCoeff D f g β = NovikovSeries.coeff D β (f * g) := rfl

/-- The Novikov identity is supported exactly at the zero curve class. -/
theorem coeff_one (β : B) : (1 : NovikovSeries D K) β = if β = 0 then 1 else 0 := by
  by_cases hβ : β = 0
  · subst β
    exact (NovikovSeries.coeff_C_zero D 1).trans (if_pos rfl).symm
  · exact (NovikovSeries.coeff_C_ne D hβ 1).trans (if_neg hβ).symm

/-- The exported metric and its inverse are actual units in the finite-energy quotient. -/
noncomputable def Certified.inverseMetricUnit {E N : ℕ} {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E N g h R T) (i : ι) : (NovikovSeries D K ⧸ energyIdeal (K := K) D E)ˣ :=
  Units.mkOfMulEqOne (Ideal.Quotient.mk _ (h i)) (Ideal.Quotient.mk _ (g i)) (by
    rw [mul_comm, ← map_mul, ← map_one (Ideal.Quotient.mk _), quotient_eq_iff]
    intro β hβ
    exact (c.inverseMetric β hβ i).trans (coeff_one D β).symm)

/-- The moving metric as a constant in the loop parameter, retaining every Novikov coefficient. -/
noncomputable def metric (g : ι → NovikovSeries D K) :
    Matrix ι ι (PowerSeries (NovikovSeries D K)) :=
  Matrix.diagonal (fun i ↦ PowerSeries.C (g i))

omit [DecidableEq B] in
theorem coeff_gram (g : ι → NovikovSeries D K) (F : Matrix ι ι (PowerSeries (NovikovSeries D K)))
    (n : ℕ) (β : B) (i j : ι) :
    NovikovSeries.coeff D β (PowerSeries.coeff n
      (((F.map PowerSeries.evalNegHom).transpose * metric D g * F) i j)) =
      gramCoeff D g (matrixCoeff F) n β i j := by
  rw [metric, GiventalJet.coeff_gram_diagonal, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hs : (-1 : NovikovSeries D K)^a = NovikovSeries.C D ((-1 : K)^a) := by
    rw [map_pow, map_neg, map_one]
  rw [hs, mul_assoc, mul_assoc, ← mul_assoc (matrixCoeff F a k i),
    show NovikovSeries.C D ((-1 : K)^a) = NovikovSeries.monomial D 0 ((-1 : K)^a) from rfl,
    NovikovSeries.coeff_monomial_zero_mul, NovikovSeries.coeff_mul]
  rfl

omit [DecidableEq B] [DecidableEq ι] in
theorem coeff_translation (F : Matrix ι ι (PowerSeries (NovikovSeries D K)))
    (t : ι → PowerSeries (NovikovSeries D K)) (n : ℕ) (β : B) (i : ι) :
    NovikovSeries.coeff D β (PowerSeries.coeff n ((F *ᵥ t) i)) =
      translationCoeff D (matrixCoeff F) (vectorCoeff t) n β i := by
  rw [GiventalJet.coeff_translation, GiventalJet.translationCoeff, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  rfl

omit [DecidableEq ι] in
theorem coeff_translationRhs (F : Matrix ι ι (PowerSeries (NovikovSeries D K)))
    (n : ℕ) (β : B) (i : ι) :
    NovikovSeries.coeff D β (PowerSeries.coeff n (PowerSeries.X * ((F *ᵥ 1) i - 1))) =
      translationRhs D (matrixCoeff F) n β i := by
  rw [GiventalJet.coeff_translationRhs]
  cases n with
  | zero => exact map_zero _
  | succ n =>
    simp only [GiventalJet.translationRhs, map_sub, map_sum, translationRhs]
    by_cases hn : n = 0 <;>
      simp only [hn, true_and, if_true, false_and, if_false, map_zero, NovikovSeries.coeff_apply,
        coeff_one]

omit [DecidableEq B] in
/-- The ordinary polynomial loop truncation over the finite-energy quotient ring. -/
noncomputable def projectedTrunc (E m : ℕ) (f : PowerSeries (NovikovSeries D K)) :=
  PowerSeries.trunc m (PowerSeries.map (Ideal.Quotient.mk (energyIdeal D E)) f)

omit [DecidableEq B] in
private theorem projectedTrunc_eq_iff (E m : ℕ) (f g : PowerSeries (NovikovSeries D K)) :
    projectedTrunc D E m f = projectedTrunc D E m g ↔
      ∀ n : Fin m, ∀ β ∈ D.bounded E, NovikovSeries.coeff D β (PowerSeries.coeff n f) =
        NovikovSeries.coeff D β (PowerSeries.coeff n g) := by
  constructor
  · intro h n
    apply (quotient_eq_iff D E (PowerSeries.coeff n f) (PowerSeries.coeff n g)).mp
    simpa only [projectedTrunc, PowerSeries.coeff_trunc, if_pos n.isLt, PowerSeries.coeff_map]
      using congrArg (Polynomial.coeff · n.val) h
  · intro h
    ext n
    by_cases hn : n < m
    · simpa only [projectedTrunc, PowerSeries.coeff_trunc, if_pos hn, PowerSeries.coeff_map]
        using (quotient_eq_iff D E (PowerSeries.coeff n f) (PowerSeries.coeff n g)).mpr (h ⟨n, hn⟩)
    · simp only [projectedTrunc, PowerSeries.coeff_trunc, if_neg hn]

omit [Fintype ι] in
private theorem coeff_identity (β : B) (i j : ι) :
    (1 : Matrix ι ι (NovikovSeries D K)) i j β = if β = 0 ∧ i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [Matrix.one_apply_eq, and_true, coeff_one]
  · simp only [Matrix.one_apply_ne hij, hij, and_false, if_false]
    rfl

omit [DecidableEq B] [Fintype ι] in
private theorem coeff_metric (g : ι → NovikovSeries D K) (n : ℕ) (β : B) (i j : ι) :
    NovikovSeries.coeff D β (PowerSeries.coeff n (metric D g i j)) =
      if n = 0 ∧ i = j then g i β else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [metric, diagonal_apply_eq, PowerSeries.coeff_C, and_true]
    split <;> rfl
  · simp only [metric, diagonal_apply_ne _ hij, map_zero, hij, and_false, if_false]

/-- The scalar packet tests are exactly metric invertibility, normalization and the two
standard loop equations over the finite-energy quotient, at the stated Taylor orders. -/
theorem certified_iff_quotient (E N : ℕ) (g h : ι → NovikovSeries D K)
    (F : Matrix ι ι (PowerSeries (NovikovSeries D K))) (t : ι → PowerSeries (NovikovSeries D K)) :
    Certified D E N g h (matrixCoeff F) (vectorCoeff t) ↔
      (∀ i, Ideal.Quotient.mk (energyIdeal D E) (g i * h i) = 1) ∧
      (∀ i j, Ideal.Quotient.mk (energyIdeal D E) (matrixCoeff F 0 i j) =
        Ideal.Quotient.mk (energyIdeal D E) ((1 : Matrix ι ι (NovikovSeries D K)) i j)) ∧
      (∀ i j, projectedTrunc D E (N + 1)
        (((F.map PowerSeries.evalNegHom).transpose * metric D g * F) i j) =
        projectedTrunc D E (N + 1) (metric D g i j)) ∧
      (∀ i, projectedTrunc D E (N + 2) ((F *ᵥ t) i) =
        projectedTrunc D E (N + 2) (PowerSeries.X * ((F *ᵥ 1) i - 1))) := by
  have hmetric (i : ι) : Ideal.Quotient.mk (energyIdeal D E) (g i * h i) = 1 ↔
      ∀ β ∈ D.bounded E, productCoeff D (g i) (h i) β = if β = 0 then 1 else 0 := by
    rw [← map_one (Ideal.Quotient.mk (energyIdeal (K := K) D E)), quotient_eq_iff]
    simp only [coeff_one]
    rfl
  simp only [hmetric, quotient_eq_iff, coeff_identity, projectedTrunc_eq_iff, coeff_gram,
    coeff_metric, coeff_translation, coeff_translationRhs]
  constructor
  · intro c
    exact ⟨fun i β hβ ↦ c.inverseMetric β hβ i, fun i j β hβ ↦ c.normalized β hβ i j,
      fun i j n β hβ ↦ c.symplectic n β hβ i j, fun i n β hβ ↦ c.flatUnit n β hβ i⟩
  · rintro ⟨hi, hn, hs, ht⟩
    exact ⟨fun β hβ i ↦ hi i β hβ, fun β hβ i j ↦ hn i j β hβ,
      fun n β hβ i j ↦ hs i j n β hβ, fun n β hβ i ↦ ht i n β hβ⟩

/-- Certifying every finite energy and loop order recovers the two exact global
Novikov-valued matrix equations and the full inverse pairing. -/
theorem all_orders_iff (g h : ι → NovikovSeries D K)
    (F : Matrix ι ι (PowerSeries (NovikovSeries D K))) (t : ι → PowerSeries (NovikovSeries D K)) :
    (∀ E N, Certified D E N g h (matrixCoeff F) (vectorCoeff t)) ↔
      (∀ i, g i * h i = 1) ∧ matrixCoeff F 0 = 1 ∧
      (F.map PowerSeries.evalNegHom).transpose * metric D g * F = metric D g ∧
      (∀ i, (F *ᵥ t) i = PowerSeries.X * ((F *ᵥ 1) i - 1)) := by
  constructor
  · intro c
    have hb (β : B) : β ∈ D.bounded (D.energy β) := (D.mem_bounded _ _).mpr le_rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      apply NovikovSeries.ext D
      intro β
      exact ((c _ 0).inverseMetric β (hb β) i).trans (coeff_one D β).symm
    · funext i j β
      exact ((c _ 0).normalized β (hb β) i j).trans (coeff_identity D β i j).symm
    · funext i j
      apply PowerSeries.ext
      intro n
      apply NovikovSeries.ext D
      intro β
      rw [coeff_gram, coeff_metric]
      exact (c _ n).symplectic ⟨n, by omega⟩ β (hb β) i j
    · intro i
      apply PowerSeries.ext
      intro n
      apply NovikovSeries.ext D
      intro β
      rw [coeff_translation, coeff_translationRhs]
      exact (c _ n).flatUnit ⟨n, by omega⟩ β (hb β) i
  · rintro ⟨hi, hn, hs, ht⟩ E N
    apply (certified_iff_quotient D E N g h F t).mpr
    exact ⟨fun i ↦ by rw [hi i, map_one], fun i j ↦ by rw [hn],
      fun i j ↦ by rw [hs], fun i ↦ by rw [ht i]⟩

/-- The curve-class-zero slice is the same localized-field gate used by version one.
Every positive certified packet therefore certifies its own classical slice. -/
theorem Certified.classical {K : Type*} [Field K] {E N : ℕ} {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E N g h R T) :
    GiventalJet.Certified N (fun i ↦ h i 0) (fun n i j ↦ R n i j 0) (fun n i ↦ T n i 0) := by
  have hzero : 0 ∈ D.bounded E := (D.mem_bounded _ _).mpr (by rw [map_zero]; exact Nat.zero_le _)
  have hinv (i : ι) : g i 0 * h i 0 = 1 := by
    simpa only [productCoeff, D.splittings_zero, Finset.sum_singleton, if_true]
      using c.inverseMetric 0 hzero i
  have he (i : ι) : h i 0 ≠ 0 := by
    intro h0
    simpa only [h0, mul_zero, zero_ne_one] using hinv i
  have hg (i : ι) : g i 0 = (h i 0)⁻¹ := by
    rw [eq_comm, inv_eq_of_mul_eq_one_left (hinv i)]
  refine ⟨he, ?_, ?_, ?_⟩
  · funext i j
    simpa only [Matrix.one_apply, true_and] using c.normalized 0 hzero i j
  · intro n i j
    simpa only [GiventalJet.gramCoeff, gramCoeff, D.splittings_zero, Finset.sum_singleton,
      productCoeff, hg, mul_assoc] using c.symplectic n 0 hzero i j
  · intro n i
    have hc := c.flatUnit n 0 hzero i
    cases hn : n.val with
    | zero =>
      simpa only [hn, translationRhs, GiventalJet.translationRhs, translationCoeff,
        GiventalJet.translationCoeff, productCoeff, D.splittings_zero, Finset.sum_singleton]
        using hc
    | succ m =>
      simpa only [hn, translationRhs, GiventalJet.translationRhs, translationCoeff,
        GiventalJet.translationCoeff, productCoeff, D.splittings_zero, Finset.sum_singleton,
        and_true] using hc

end AxiomaticGW.GKM.GiventalNovikovJet
