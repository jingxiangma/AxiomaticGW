/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketTails
public import AxiomaticGW.Surfaces.LowGenusAncestorDimension
import AxiomaticGW.GKM.Fixtures.EllipticClassicalReplay

/-! # Ordinary specialization of every higher primitive elliptic descendant

The fixed-point gap acts on a raised toric column by the anticanonical
commutator. This proves regularity after summing the fixed loci. The ordinary
column obeys precisely the rational-tail recursion for the same curve. At one
elliptic marking only the primary and first cotangent ancestors survive.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveEllipticAllPowers

open EquivariantCoefficients EquivariantCalibrationReplay Matrix SurfaceDescendant
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator state)
open PrimitivePacketTails (stateEquiv)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) (d : Direction X)

set_option maxHeartbeats 1000000 in
-- The two polynomial dictionaries expand at all sixteen pairs of toric basis indices.
/-- The first inverse-loop coefficient for the ruling lies beyond the
first Novikov window of the one-point blowup. -/
private theorem ruling_first (i j : Index .hirzebruchOne) :
    Specializes (column .hirzebruchOne 1 0 j i)
      (firstCalibrationMatrix .hirzebruchOne (generator .hirzebruchOne 1)
        (state .hirzebruchOne i) (state .hirzebruchOne j)) := by
  let R {K : Type} [CommRing K] (u : K) : Matrix (Fin 4) (Fin 4) K :=
    !![0,1,1,u; 0,0,0,1; 0,0,0,-1; 0,0,0,0]
  have h : column .hirzebruchOne 1 0 j i = R x i j := by
    have ht : toric .hirzebruchOne 1 0 = paired .hirzebruchOne 0 1 :=
      toric_native .hirzebruchOne 1 0
    rw [column, ht, CalibrationSewing.metric_eq]
    change (CalibrationSewingData.OneBlowup.inverseMetric x y *
      EquivariantCalibrationData.OneBlowup.paired x y 0 1) i j = R x i j
    -- Reduce the two finite native dictionaries at every ordered pair of basis indices.
    fin_cases i <;> fin_cases j <;>
      simp +decide [R, Matrix.mul_apply, Fin.sum_univ_four,
        CalibrationSewingData.OneBlowup.inverseMetric, CalibrationSewingData.OneBlowup.metricIndex,
        CalibrationSewingData.OneBlowup.value, EquivariantCalibrationData.OneBlowup.paired,
        EquivariantCalibrationData.OneBlowup.poly, Matrix.cons_val_two, Matrix.cons_val_three]
  have h₀ : ∀ i j, R (0 : ℚ) i j =
      firstCalibrationMatrix .hirzebruchOne (generator .hirzebruchOne 1)
        (state .hirzebruchOne i) (state .hirzebruchOne j) := by decide +kernel
  rw [h, ← h₀]
  have hz : atZero (MvPolynomial.X 0) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have hsp := specializes_of_eq_polynomial (R (MvPolynomial.X 0 : Polynomial) i j) rfl
  fin_cases i <;> fin_cases j <;> simpa +decide [R, hz, embed_X_zero] using hsp

open PrimitiveNovikovWindow in
private theorem first (i j : Index X) :
    Specializes (column X d 0 j i)
      (firstCalibrationMatrix X (generator X d) (state X i) (state X j)) := by
  have h (X : SurfaceTarget) (r : Fin (count X)) (i j : Index X) :
      Specializes (column X (direction X r) 0 j i)
        (firstCalibrationMatrix X (curve X r) (state X i) (state X j)) := by
    have hb : curve X r ∈ X.effective.bounded (bound X) := by
      rw [bounded_frame]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    have hp := PrimitivePacketTails.first_specializes X _ hb (curve_ne_zero X r) i j
    rwa [PrimitivePacketTails.calibration_column] at hp
  match X, d with
  | .plane, k => exact h .plane k i j
  | .hirzebruchOne, 0 => exact h .hirzebruchOne ⟨0, by decide⟩ i j
  | .hirzebruchOne, 1 => exact ruling_first i j
  | .blowupTwo, k => exact h .blowupTwo k i j

private def cupAt {R : Type*} [CommRing R] (u v : R) :
    (X : SurfaceTarget) → Matrix (Index X) (Index X) R
  | .plane => EquivariantCalibrationData.Plane.cup u v
  | .hirzebruchOne => EquivariantCalibrationData.OneBlowup.cup u v
  | .blowupTwo => EquivariantCalibrationData.TwoBlowups.cup u v

private theorem cup_map {R : Type*} [CommRing R] (f : Polynomial →+* R)
    (u v : Polynomial) (i j : Index X) :
    f (cupAt u v X i j) = cupAt (f u) (f v) X i j := by
  -- The archived cup matrices use different polynomial dictionaries on the three fans.
  cases X <;> fin_cases i <;> fin_cases j <;>
    simp +decide [cupAt, EquivariantCalibrationData.Plane.cup,
      EquivariantCalibrationData.OneBlowup.cup, EquivariantCalibrationData.TwoBlowups.cup,
      EquivariantCalibrationData.Plane.poly, EquivariantCalibrationData.OneBlowup.poly,
      EquivariantCalibrationData.TwoBlowups.poly, map_ofNat]

/-- Entrywise ordinary limit of cup product by the anticanonical divisor,
with both indices in the ordered surface basis. -/
theorem cup_specializes (i j : Index X) :
    Specializes (cup X i j) (anticanonicalCupMatrix X (state X i) (state X j)) := by
  have h₀ : ∀ i j, cupAt (0 : ℚ) 0 X i j =
      anticanonicalCupMatrix X (state X i) (state X j) := by cases X <;> decide +kernel
  have hz (k : Fin 2) : atZero (MvPolynomial.X k) = 0 := MvPolynomial.eval₂Hom_X' _ _ _
  have he : cupAt x y X = cup X := by cases X <;> rfl
  have h := specializes_of_eq_polynomial (cupAt (MvPolynomial.X 0) (MvPolynomial.X 1) X i j) rfl
  rwa [cup_map, embed_X_zero, embed_X_one, he, cup_map, hz, hz, h₀] at h

/-- The fixed-point eigenvalue gaps become the toric anticanonical commutator
after raising the attaching index. This holds before ordinary specialization. -/
theorem column_recurrence (m : ℕ) (j i : Index X) :
    column X d (m+1) j i = (energy X d : Coefficient)⁻¹ *
      ((∑ k, cup X i k * column X d m j k) - ∑ k, column X d m k i * cup X k j) := by
  let P := (request X).restrictions
  let D := Matrix.diagonal (request X).tangentSum
  let F := fun m ↦ Matrix.diagonal (request X).euler * fixedMatrix X d m
  let A := fun m ↦ Matrix.of fun i j ↦ column X d m j i
  have hP (m : ℕ) : P * A m = F m * P := by
    funext i j
    exact congrFun (restrict_column X d m j) i
  have hF : (energy X d : Coefficient) • F (m+1) = D * F m - F m * D := by
    funext i j
    have hn : (energy X d : Coefficient) ≠ 0 := by exact_mod_cast (energy_pos X d).ne'
    simp only [F, D, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, diagonal_mul,
      mul_diagonal, fixedMatrix_entry, pow_succ, SemisimpleCalibration.gap]
    field_simp
  have hD : P * cup X = D * P := (cup_restrict X).1
  have hA : (energy X d : Coefficient) • A (m+1) = cup X * A m - A m * cup X := by
    have hV : (tables X).inverse * P = 1 := by
      rw [show P = (tables X).restrictions from (accepted X).restrictions_eq.symm,
        (accepted X).inverse_restrictions]
    have h : P * ((energy X d : Coefficient) • A (m+1)) =
        P * (cup X * A m - A m * cup X) := by
      rw [Matrix.mul_smul, hP, ← Matrix.smul_mul, hF, sub_mul, mul_sub,
        ← Matrix.mul_assoc P, hD, Matrix.mul_assoc D P, hP, ← Matrix.mul_assoc P,
        hP, Matrix.mul_assoc (F m) P, hD, Matrix.mul_assoc D, Matrix.mul_assoc (F m)]
    simpa only [← Matrix.mul_assoc, hV, one_mul] using
      congrArg (fun M ↦ (tables X).inverse * M) h
  have hn : (energy X d : Coefficient) ≠ 0 := by exact_mod_cast (energy_pos X d).ne'
  have h : (energy X d : Coefficient) * column X d (m+1) j i =
      (∑ k, cup X i k * column X d m j k) - ∑ k, column X d m k i * cup X k j :=
    congrFun (congrFun hA i) j
  rw [← h, inv_mul_cancel_left₀ hn]

/-- Rational scalars are regular and specialize to themselves. -/
theorem const_specializes (q : ℚ) : Specializes (q : Coefficient) q := by
  simpa only [embed_C, atZero, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using
    specializes_of_eq_polynomial (MvPolynomial.C q) rfl

/-- Specialization commutes with subtraction of two regular coefficients. -/
theorem specialize_sub {f g : Coefficient} {a b : ℚ}
    (hf : Specializes f a) (hg : Specializes g b) : Specializes (f - g) (a - b) := by
  simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul, sub_eq_add_neg] using
    hf.add ((const_specializes (-1)).mul hg)

/-- Each generator has positive anticanonical energy, hence is a nonzero class. -/
theorem generator_ne_zero : generator X d ≠ 0 := by
  intro h
  have hpos := energy_pos X d
  rw [energy_correct, h, map_zero] at hpos
  exact (Nat.lt_irrefl 0) hpos

/-- In every primitive direction the entire attaching column specializes to
the corresponding coefficient of the reconstructed ordinary inverse loop. -/
theorem column_specializes (m : ℕ) (j i : Index X) :
    Specializes (column X d m j i)
      (reconstructedCalibrationMatrix X (m+1) (generator X d) (state X i) (state X j)) := by
  induction m generalizing i j with
  | zero =>
    rw [reconstructedCalibrationMatrix]
    exact first X d i j
  | succ m ih =>
    have hs : Specializes (energy X d : Coefficient)⁻¹ (energy X d : ℚ)⁻¹ := by
      simpa only [Rat.cast_inv, Rat.cast_natCast] using
        const_specializes (energy X d : ℚ)⁻¹
    rw [column_recurrence, reconstructedCalibrationMatrix, if_neg (generator_ne_zero X d),
      SurfaceTarget.positiveTailSplittings_eq, PrimitiveElliptic.tail_splittings,
      Finset.sum_singleton, anticanonicalPrimaryMatrix, if_pos rfl, ← energy_correct,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← (stateEquiv X).sum_comp, ← (stateEquiv X).sum_comp]
    apply hs.mul
    exact specialize_sub
      (Specializes.sum _ _ _ fun k _ ↦ (cup_specializes X i k).mul (ih j k))
      (Specializes.sum _ _ _ fun k _ ↦ (ih k i).mul (cup_specializes X k j))

/-- The one-marked genus-one ancestor left after transferring the descendant
power. The residual curve may be zero or any effective class. -/
def terminal (b : X.Curve) (e : Fin 1 → ℕ) (a : Fin 1 → SurfaceBasisLabel X) :
    RationalTerms (SurfaceAncestorKey X) :=
  RationalTerms.term 1 {SurfaceAncestorKey.ofLabels 1 (Fin 1) stableArity b e a}

/-- Once two powers have reached the base, every remaining summand vanishes,
including every term in which a rational tail carries the rest. -/
theorem transfer_zero (m : ℕ) (b : X.Curve) (a : Fin 1 → SurfaceBasisLabel X)
    (e : Fin 1 → ℕ) (he : 1 < e 0) :
    RationalTerms.eval (SurfaceGenusOne.ancestorValue X) (transferMark 0 (terminal X) m b e a) =
      0 := by
  have hz (e : Fin 1 → ℕ) (he : 1 < e 0) (b : X.Curve) (a : Fin 1 → SurfaceBasisLabel X) :
      RationalTerms.eval (SurfaceGenusOne.ancestorValue X) (terminal X b e a) = 0 := by
    rw [terminal, RationalTerms.eval_term, map_one, Multiset.map_singleton,
      Multiset.prod_singleton, one_mul]
    apply SurfaceGenusOne.ancestorValue_zero_of_cotangent_bound _ rfl
    rw [SurfaceAncestorKey.totalPsi_ofLabels]
    simpa only [SurfaceAncestorKey.ofLabels, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_one] using he
  induction m generalizing e with
  | zero => exact hz e he b a
  | succ m ih =>
    rw [transferMark, RationalTerms.eval_add, ih _ (by rw [Function.update_self]; omega)]
    simp only [RationalTerms.eval_sum, RationalTerms.eval_scale, hz e he, mul_zero,
      Finset.sum_const_zero, add_zero]

/-- Degree-zero one-marked ancestor evaluated in the original surface basis. -/
def ordinaryAncestor (p : ℕ) (i : Index X) : ℚ :=
  SurfaceGenusOne.ancestorValue X
    (SurfaceAncestorKey.ofLabels 1 (Fin 1) stableArity 0 (fun _ ↦ p) (fun _ ↦ state X i))

/-- The two surviving ordinary ancestors with their reconstructed calibration columns. -/
def ordinaryValue (m : ℕ) (j : Index X) : ℚ :=
  let c := fun k i ↦
    reconstructedCalibrationMatrix X (k+1) (generator X d) (state X i) (state X j)
  (∑ i, c m i * ordinaryAncestor X 1 i) + ∑ i, c (m+1) i * ordinaryAncestor X 0 i

/-- A direct reduction of the independent ordinary evaluator, using the
unique positive tail splitting of the chosen full primitive class. -/
theorem query_ordinaryValue (m : ℕ) (j : Index X) :
    SurfaceGenusOne.queryValue? ⟨1, generator X d, [⟨state X j, m+2⟩]⟩ =
      some (ordinaryValue X d m j) := by
  have mixed (k : Fin 1 → ℕ) (a : Fin 1 → SurfaceBasisLabel X) :
      mixedAncestorTerms 1 (Fin 1) stableArity (List.finRange 1) (generator X d) k 0 a =
        transferMark 0 (terminal X) (k 0) (generator X d) 0 (fun _ ↦ a 0) := by
    have h : a = fun _ ↦ a 0 := by funext i; fin_cases i; rfl
    conv_lhs => rw [h]
    rfl
  change some (RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
      (mixedAncestorTerms 1 (Fin 1) stableArity (List.finRange 1) (generator X d) _ 0 _)) = _
  rw [mixed]
  change some (RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
      (transferMark 0 (terminal X) (m+2) (generator X d) 0 (fun _ ↦ state X j))) = _
  rw [transferMark, transferMark, RationalTerms.eval_add, RationalTerms.eval_add,
    transfer_zero X m _ _ _ (by decide), zero_add, SurfaceTarget.positiveTailSplittings_eq,
    PrimitiveElliptic.tail_splittings]
  simp only [Finset.sum_singleton, RationalTerms.eval_sum, RationalTerms.eval_scale,
    terminal, RationalTerms.eval_term, map_one, Multiset.map_singleton,
    Multiset.prod_singleton, one_mul]
  rw [← (stateEquiv X).sum_comp, ← (stateEquiv X).sum_comp, ordinaryValue]
  have hu {α : Type} (f : Fin 1 → α) (v : α) :
      Function.update f 0 v = (fun _ ↦ v) := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  simp only [hu]
  rfl

open EllipticClassicalReplay in
private theorem classical_specializes (i : Index X) :
    Specializes (cotangent X ((request X).restrictions.col i)) (ordinaryAncestor X 1 i) ∧
    Specializes (primary X ((request X).restrictions.col i)) (ordinaryAncestor X 0 i) := by
  cases X
  · have h : ∀ p : Fin 2, ∀ i, ordinaryAncestor .plane p.val i =
        EllipticClassicalReplay.Plane.ordinary p i := by decide +kernel
    rw [EllipticClassicalReplay.Plane.cotangent_accepted,
      EllipticClassicalReplay.Plane.primary_accepted]
    exact ⟨(h 1 i).symm ▸ EllipticClassicalReplay.Plane.specializes 1 i,
      (h 0 i).symm ▸ EllipticClassicalReplay.Plane.specializes 0 i⟩
  · have h : ∀ p : Fin 2, ∀ i, ordinaryAncestor .hirzebruchOne p.val i =
        EllipticClassicalReplay.OneBlowup.ordinary p i := by decide +kernel
    rw [EllipticClassicalReplay.OneBlowup.cotangent_accepted,
      EllipticClassicalReplay.OneBlowup.primary_accepted]
    exact ⟨(h 1 i).symm ▸ EllipticClassicalReplay.OneBlowup.specializes 1 i,
      (h 0 i).symm ▸ EllipticClassicalReplay.OneBlowup.specializes 0 i⟩
  · have h : ∀ p : Fin 2, ∀ i, ordinaryAncestor .blowupTwo p.val i =
        EllipticClassicalReplay.TwoBlowups.ordinary p i := by decide +kernel
    rw [EllipticClassicalReplay.TwoBlowups.cotangent_accepted,
      EllipticClassicalReplay.TwoBlowups.primary_accepted]
    exact ⟨(h 1 i).symm ▸ EllipticClassicalReplay.TwoBlowups.specializes 1 i,
      (h 0 i).symm ▸ EllipticClassicalReplay.TwoBlowups.specializes 0 i⟩

private theorem trace_linear (a : Index X → Coefficient) :
    EllipticClassicalReplay.cotangent X ((request X).restrictions *ᵥ a) =
      ∑ i, a i * EllipticClassicalReplay.cotangent X ((request X).restrictions.col i) := by
  simp only [EllipticClassicalReplay.cotangent, Matrix.mulVec, dotProduct, Matrix.col_apply,
    div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem primary_linear (a : Index X → Coefficient) :
    EllipticClassicalReplay.primary X ((request X).restrictions *ᵥ a) =
      ∑ i, a i * EllipticClassicalReplay.primary X ((request X).restrictions.col i) := by
  simp only [EllipticClassicalReplay.primary, Matrix.mulVec, dotProduct, Matrix.col_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The two traces of consecutive columns have the ordinary genus-one limit. -/
theorem specializes_value (m : ℕ) (j : Index X) :
    Specializes (value X d m j) (ordinaryValue X d m j) := by
  rw [value, trace_linear, primary_linear, ordinaryValue]
  exact (Specializes.sum _ _ _ fun i _ ↦
      (column_specializes X d m j i).mul (classical_specializes X i).1).add
    (Specializes.sum _ _ _ fun i _ ↦
      (column_specializes X d (m+1) j i).mul (classical_specializes X i).2)

/-- The regular limit is bound to the requested genus, full curve, power and state. -/
theorem specializes_query (m : ℕ) (j : Index X) :
    ∃ c, Specializes (value X d m j) c ∧
      SurfaceGenusOne.queryValue? ⟨1, generator X d, [⟨state X j, m+2⟩]⟩ = some c :=
  ⟨ordinaryValue X d m j, specializes_value X d m j, query_ordinaryValue X d m j⟩

/-- The sixth ordinary coefficient vanishes on the full basis. The single-splitting
commutator then propagates the zero matrix at every subsequent power. -/
private theorem calibration_zero (m : ℕ) :
    reconstructedCalibrationMatrix X (m+6) (generator X d) = 0 := by
  induction m with
  | zero =>
    funext i j
    revert d i j
    cases X <;> decide +kernel
  | succ m ih =>
    rw [show m.succ+6 = m+5+2 by omega, reconstructedCalibrationMatrix,
      if_neg (generator_ne_zero X d),
      SurfaceTarget.positiveTailSplittings_eq, PrimitiveElliptic.tail_splittings,
      Finset.sum_singleton, show m+5+1 = m+6 by omega, ih, mul_zero, zero_mul, sub_zero,
      smul_zero]

/-- Starting at power four the only nonzero ordinary descendant is the
unit insertion with cotangent power four in the plane line class. -/
theorem ordinaryValue_high (m : ℕ) (j : Index X) :
    ordinaryValue X d (m+2) j = if X = .plane ∧ m = 0 ∧ j.val = 0 then -1/4 else 0 := by
  by_cases h : m < 3
  · let r : Fin 3 := ⟨m, h⟩
    have hs : ∀ d (r : Fin 3) j, ordinaryValue X d (r.val+2) j =
        if X = .plane ∧ r.val = 0 ∧ j.val = 0 then -1/4 else 0 := by
      cases X <;> decide +kernel
    exact hs d r j
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    rw [if_neg (by rintro ⟨_, e, _⟩; omega)]
    simp only [ordinaryValue, show m+2+1 = n+6 by omega, show n+6+1 = n.succ+6 by omega,
      calibration_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]

end AxiomaticGW.GKM.PrimitiveEllipticAllPowers
