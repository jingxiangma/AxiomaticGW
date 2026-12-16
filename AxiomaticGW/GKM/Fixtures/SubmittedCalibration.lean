/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationTripleGeometry
public import AxiomaticGW.GKM.Fixtures.OrdinarySmallQuantumGenerators
public import AxiomaticGW.GKM.SurfaceFlatPairing

/-! # A single localized two-point calibration in each submitted basis

Use the accepted Euler pairing. The finite table stores one lowered matrix
per full curve and inverse-loop power. Overlaps with the triple calculation
are checked separately. Extending by zero off this table only defines a
finite representative. The sewing conclusions concern specified coefficients
whose two-sided cuts are covered, with no claim about other orders.
-/

public noncomputable section
namespace AxiomaticGW.GKM.SubmittedCalibration
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open CalibrationSewing (rowCount row endpoint)

variable (X : SurfaceTarget)

/-- The accepted Euler pairing in toric coordinates acts by the received metric. -/
theorem metric (i : Index X) (a : Index X → Coefficient) :
    (accepted X).flatPairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i := by
  have hb (j : Index X) :
      (accepted X).flatPairing.form (Pi.single i 1) (Pi.single j 1) = (tables X).metric i j := by
    simpa only [LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply] using
      congrFun (congrFun (accepted X).flatPairing_gram i) j
  have ha : ∑ j, a j • Pi.single j 1 = a := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      (Pi.basisFun Coefficient (Index X)).sum_repr a
  conv_lhs => rw [← ha, map_sum]
  simp only [map_smul, hb, smul_eq_mul, Matrix.mulVec, dotProduct, mul_comm]

private abbrev extra : SurfaceTarget → ℕ
  | .blowupTwo => 7
  | _ => 0

/-- Triple rows not already covered by a generator or a two-generator row. -/
private def other : Fin 7 → Fin 15 := ![3, 4, 5, 6, 12, 13, 14]

private abbrev Entry := (Fin 3 × Direction X) ⊕ Fin (rowCount X) ⊕ Fin (extra X)

private def otherKey : (Y : SurfaceTarget) → Fin (extra Y) → ℕ × Y.Curve
  | .plane, i => Fin.elim0 i
  | .hirzebruchOne, i => Fin.elim0 i
  | .blowupTwo, i => ((CalibrationTriple.key (other i)).2.1, (CalibrationTriple.key (other i)).1)

private def key : Entry X → ℕ × X.Curve
  | .inl (m, d) => (m.val + 1, generator X d)
  | .inr (.inl r) => ((row X r).power.val, (row X r).beta)
  | .inr (.inr i) => otherKey X i

private def otherMatrix : (Y : SurfaceTarget) → Fin (extra Y) →
    Matrix (Index Y) (Index Y) Coefficient
  | .plane, i => Fin.elim0 i
  | .hirzebruchOne, i => Fin.elim0 i
  | .blowupTwo, i => CalibrationTriple.paired (other i)

private def matrix : Entry X → Matrix (Index X) (Index X) Coefficient
  | .inl (m, d) => paired X m d
  | .inr (.inl r) => endpoint X r
  | .inr (.inr i) => otherMatrix X i

private theorem positive : ∀ i, (key X i).1 ≠ 0 ∧ (key X i).2 ≠ 0 := by
  cases X <;> decide +kernel

private theorem distinct : ∀ i j, key X i = key X j → i = j := by
  cases X <;> decide +kernel

/-- The identity at the origin and a finite family of raised operators elsewhere. -/
def calibration : TwoPointCalibration X.effective (accepted X).flatPairing where
  coefficient p d :=
    if (p, d) = (0, 0) then LinearMap.id
    else if h : ∃ i, key X i = (p, d) then
      ((tables X).inverseMetric * matrix X h.choose).mulVecLin
    else 0
  coefficient_zero := by simp only [↓reduceIte]

theorem inactive (p : ℕ) (d : X.Curve) (h : ¬ (p = 0 ↔ d = 0)) :
    (calibration X).coefficient p d = 0 := by
  have h0 : (p, d) ≠ (0, 0) := by
    rintro he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hn : ¬ ∃ i, key X i = (p, d) := by
    rintro ⟨i, hi⟩
    have hp := positive X i
    rw [hi] at hp
    exact h (iff_of_false hp.1 hp.2)
  simp only [calibration, if_neg h0, dif_neg hn]

private theorem at_key (i : Entry X) :
    (calibration X).coefficient (key X i).1 (key X i).2 =
      ((tables X).inverseMetric * matrix X i).mulVecLin := by
  have h0 : key X i ≠ (0, 0) := fun h ↦ (positive X i).1 (congrArg Prod.fst h)
  have he : ∃ j, key X j = key X i := ⟨i, rfl⟩
  simp only [calibration, Prod.mk.eta, if_neg h0, dif_pos he, distinct X _ _ he.choose_spec]

private theorem at_key_lowered (r : Entry X) (i j : Index X) :
    (accepted X).flatPairing.form (Pi.single i 1)
      ((calibration X).coefficient (key X r).1 (key X r).2 (Pi.single j 1)) =
        matrix X r i j := by
  rw [metric, at_key, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc,
    (accepted X).metric_mul_inverse, Matrix.one_mul, mulVec_single_one, col_apply]

/-- Every retained primitive column belongs to this one calibration. -/
theorem primitive (m : Fin 3) (d : Direction X) :
    (calibration X).coefficient (m.val + 1) (generator X d) =
      (IncomingCalibrationOperators.operator X m d).mulVecLin := by
  rw [IncomingCalibrationOperators.operator_eq]
  exact at_key X (.inl (m, d))

/-- At an indecomposable curve, the only surviving terms are the two
identity cuts. The opposite loop sign acts on the first leg. -/
theorem primitive_sewing (m : Fin 3) (d : Direction X) (a c : Index X → Coefficient) :
    (calibration X).symplecticCoefficient (m.val + 1) (generator X d) a c = 0 := by
  apply CalibrationSewing.zero_of_basis
  intro i j
  have hd : generator X d ≠ 0 := (positive X (.inl (m, d))).2
  have hn : (0, generator X d) ≠ (generator X d, 0) := fun h ↦ hd (Prod.mk.inj h).2
  have hz (p : ℕ) (hp : p ≠ 0) : (calibration X).coefficient p 0 = 0 :=
    inactive X p 0 (fun h ↦ hp (h.mpr rfl))
  rw [TwoPointCalibration.symplecticCoefficient, ← X.splittings_eq,
    OrdinarySmallQuantumGenerators.ordered_splittings]
  simp only [Finset.sum_pair hn, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single_of_mem (0, m.val + 1)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)) ?_,
    Finset.sum_eq_single_of_mem (m.val + 1, 0)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)) ?_]
  · rw [(calibration X).coefficient_zero, LinearMap.id_apply, LinearMap.id_apply, pow_zero,
      one_mul, (accepted X).flatPairing.isSymm.eq _ (Pi.single j 1), primitive, metric, metric,
      mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
      mulVec_single_one, col_apply, col_apply, add_comm]
    exact congrFun (congrFun (IncomingCalibrationOperators.primitive_sewing X m d) i) j
  · rintro ⟨p, q⟩ hpq hne
    have hs : p + q = m.val + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hq : q ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext hs rfl)
    rw [hz q hq, LinearMap.zero_apply, map_zero, mul_zero]
  · rintro ⟨p, q⟩ hpq hne
    have hs : p + q = m.val + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have hp : p ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl ((zero_add q).symm.trans hs))
    rw [hz p hp, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, mul_zero]

/-- All retained nonlinear coefficients at sums of two generators vanish. -/
theorem composite_sewing (r : Fin (rowCount X)) (a c : Index X → Coefficient) :
    (calibration X).symplecticCoefficient (row X r).power.val (row X r).beta a c = 0 :=
  CalibrationSewing.localized_symplecticCoefficient (calibration X) (metric X)
    (fun m d ↦ at_key_lowered X (.inl (m, d))) (inactive X) r
    (at_key_lowered X (.inr (.inl r))) a c

private def tripleEntry : Fin 15 → Entry .blowupTwo :=
  ![.inl (0, 0), .inl (0, 1), .inl (0, 2), .inr (.inr 0), .inr (.inr 1),
    .inr (.inr 2), .inr (.inr 3), .inl (1, 0), .inl (1, 1), .inl (1, 2),
    .inr (.inl 0), .inr (.inl 2), .inr (.inr 4), .inr (.inr 5), .inr (.inr 6)]

private theorem tripleKey (r : Fin 15) :
    key .blowupTwo (tripleEntry r) =
      ((CalibrationTriple.key r).2.1, (CalibrationTriple.key r).1) := by
  revert r
  decide +kernel

private theorem tripleMatrix (r : Fin 15) :
    matrix .blowupTwo (tripleEntry r) = CalibrationTriple.paired r := by
  fin_cases r <;> first | rfl | skip
  all_goals
    funext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- All fifteen triple rows use the same operator as the other calculations,
including the repeated primitive rows and the two ruling coefficients. -/
theorem triple_lowered (r : Fin 15) (i j : Fin 5) :
    (accepted .blowupTwo).flatPairing.form (Pi.single i 1)
      ((calibration .blowupTwo).coefficient (CalibrationTriple.key r).2.1
        (CalibrationTriple.key r).1 (Pi.single j 1)) = CalibrationTriple.paired r i j := by
  have h := at_key_lowered .blowupTwo (tripleEntry r) i j
  rw [tripleKey, tripleMatrix] at h
  exact h

/-- The raised operators agree at every occurrence of a triple row. -/
theorem triple_operator (r : Fin 15) :
    (calibration .blowupTwo).coefficient (CalibrationTriple.key r).2.1
      (CalibrationTriple.key r).1 = (CalibrationTriple.operator r).mulVecLin := by
  have h := at_key .blowupTwo (tripleEntry r)
  rw [tripleKey, tripleMatrix, ← CalibrationTriple.raised] at h
  exact h

/-- The same calibration satisfies both three-generator equations. -/
theorem triple_sewing (b : Bool) (a c : Fin 5 → Coefficient) :
    (calibration .blowupTwo).symplecticCoefficient
      (CalibrationTriple.power b) CalibrationTriple.beta a c = 0 :=
  CalibrationTriple.localized_symplecticCoefficient (calibration .blowupTwo) b
    (metric .blowupTwo) (inactive .blowupTwo) (fun r _ ↦ triple_lowered r) a c

end AxiomaticGW.GKM.SubmittedCalibration
