/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.CalibrationSewingGeometry
public import AxiomaticGW.GKM.Fixtures.CalibrationTriple

/-! # Geometric sewing at the sum of the three generators on the two-point blowup

Use the ordered two-point invariants only at the selected endpoint and
its positive cuts. At E₁ + E₂ the localization input is a finite sum over
connected supports. The edge table rules out every term, including at
inverse-loop order two where no archived measurement is available.
The calibration is ungraded over the localized character field. We
require the two unstable zero conventions and the true metric. No
ordinary virtual-dimension rule is imposed on the localized states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.CalibrationTriple
open EquivariantCoefficients Matrix
open EquivariantCalibrationReplay (tables accepted)

/-- The rows needed by the selected coefficient, with both sides of every cut. -/
def Used (b : Bool) (r : Fin 15) : Prop :=
  r = endpoint b ∨ ∃ p ∈ cuts b, r = p.1 ∨ r = p.2

variable {η : SymmetricPerfectPairing Coefficient (Fin 5 → Coefficient)}
    (S : TwoPointCalibration X.effective η)

/-- Lower the node of the operator at the inverse-loop order determined
by the retained ψ exponent. Rows are nodes and columns are inputs. -/
def twoPoint (r : Fin 15) (i j : Fin 5) : Coefficient :=
  η.form (Pi.single i 1)
    (S.coefficient ((key r).2.2 + 1) (key r).1 (Pi.single j 1))

/-- A virtual localization formula before testing the possible connected
graphs. The contribution of a locus records all ordered basis pairs. -/
structure Localization (r : Fin 15) where
  /-- Index type of the fixed loci. -/
  Index : Type
  /-- The finite set of contributing loci. -/
  loci : Finset Index
  /-- The connected graph underlying each locus has the specified full degree. -/
  graph : ∀ l ∈ loci, FixedGraphSupport.AtDegree CurveReplay.TwoBlowups.tables (key r).1
  /-- Weighted two-point contributions in the original basis. -/
  term : Index → Mat
  /-- The geometric pushforward at the indicated cotangent power. -/
  pushforward : ∀ i j, twoPoint S r i j = (∑ l ∈ loci, term l) i j

variable (b : Bool)
    (hmetric : ∀ i a, η.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (htwo : ∀ r, Used b r → r ≠ 5 → r ≠ 12 → ∀ i j,
      twoPoint S r i j = paired r i j)
    (hmixed : ∀ r, Used b r → r = 5 ∨ r = 12 → Localization S r)

include htwo hmixed in
/-- The lowered calibration agrees with every needed matrix. For either
mixed exceptional row the vanishing follows from connected support. -/
theorem lowered (r : Fin 15) (hr : Used b r) (i j : Fin 5) :
    η.form (Pi.single i 1)
      (S.coefficient (key r).2.1 (key r).1 (Pi.single j 1)) = paired r i j := by
  rw [key_power, ← twoPoint]
  by_cases h : r = 5 ∨ r = 12
  · let L := hmixed r hr h
    have hz : ∑ l ∈ L.loci, L.term l = 0 := by
      apply BlowupTwoExceptionalGraphSupport.class_sum_zero 1 1 (by decide) (by decide) L.loci
      intro l hl
      rw [← mixed_key r h]
      exact ⟨L.graph l hl⟩
    rw [L.pushforward, hz, (mixed_zero r h).1]
  · exact htwo r hr (fun he ↦ h (.inl he)) (fun he ↦ h (.inr he)) i j

/-- Ordered powers and ordered effective classes in a calibration product. -/
abbrev Split := (ℕ × ℕ) × X.Curve × X.Curve

/-- Read the two full degrees and positive powers from their original keys. -/
def splitOf (p : Fin 15 × Fin 15) : Split :=
  (((key p.1).2.1, (key p.2).2.1), (key p.1).1, (key p.2).1)

/-- The two endpoint contributions followed by the ordered positive cuts. -/
def splits : List Split :=
  ((0, power b), 0, beta) :: ((power b, 0), beta, 0) :: (cuts b).map splitOf

/-- Only the identity operator can appear at zero power or at zero curve. -/
def active (s : Split) : Bool :=
  decide ((s.1.1 = 0 ↔ s.2.1 = 0) ∧ (s.1.2 = 0 ↔ s.2.2 = 0))

/-- Both curve orders and all positive powers occur exactly once, including
the terms supported on the disconnected exceptional sum. -/
theorem split_binding :
    (splits b).Nodup ∧ (splits b).toFinset =
      ((Finset.HasAntidiagonal.antidiagonal (power b)) ×ˢ X.splittings beta).filter
        (fun s ↦ active s = true) := by
  cases b <;> decide +kernel

private def contribution (i j : Fin 5) (s : Split) : Coefficient :=
  (-1 : Coefficient)^s.1.1 * η.form
    (S.coefficient s.1.1 s.2.1 (Pi.single i 1))
    (S.coefficient s.1.2 s.2.2 (Pi.single j 1))

variable (hzero : ∀ p d, ¬ (p = 0 ↔ d = 0) → S.coefficient p d = 0)

include hzero in
private theorem selected_sum (i j : Fin 5) :
    S.symplecticCoefficient (power b) beta (Pi.single i 1) (Pi.single j 1) =
      ((splits b).map (contribution S i j)).sum := by
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (power b),
    ∑ c ∈ X.effective.splittings beta, contribution S i j (p, c)) = _
  rw [← X.splittings_eq, ← Finset.sum_product, ← List.sum_toFinset _ (split_binding b).1,
    (split_binding b).2]
  symm
  apply Finset.sum_filter_of_ne
  intro s _ hn
  apply decide_eq_true
  constructor
  · by_contra h
    exact hn (by rw [contribution, hzero _ _ h, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, mul_zero])
  · by_contra h
    exact hn (by rw [contribution, hzero _ _ h, LinearMap.zero_apply, map_zero, mul_zero])

section
variable (hrows : ∀ r, Used b r → ∀ i j, η.form (Pi.single i 1)
    (S.coefficient (key r).2.1 (key r).1 (Pi.single j 1)) = paired r i j)

include hmetric hrows

/-- Raising a geometrically identified row determines the entire operator column. -/
theorem calibration_column (r : Fin 15) (hr : Used b r) (j : Fin 5) :
    S.coefficient (key r).2.1 (key r).1 (Pi.single j 1) = (operator r).col j := by
  apply mulVec_injective_of_isUnit (IsUnit.of_mul_eq_one _ (accepted X).metric_mul_inverse)
  rw [← mulVec_single_one, mulVec_mulVec, raised, ← Matrix.mul_assoc,
    (accepted X).metric_mul_inverse, one_mul, mulVec_single_one]
  exact funext fun i ↦ (hmetric i _).symm.trans (hrows r hr i j)

private theorem cut_value (i j : Fin 5) (p : Fin 15 × Fin 15) (hp : p ∈ cuts b) :
    contribution S i j (splitOf p) = weight p i j := by
  have hl : Used b p.1 := .inr ⟨p, hp, .inl rfl⟩
  have hr : Used b p.2 := .inr ⟨p, hp, .inr rfl⟩
  have repr : (operator p.2).col j = ∑ k, operator p.2 k j • Pi.single k 1 := by
    symm
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply, col_apply] using
      (Pi.basisFun Coefficient (Fin 5)).sum_repr ((operator p.2).col j)
  rw [contribution, splitOf, weight, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    calibration_column S b hmetric hrows p.2 hr, repr, map_sum]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, η.isSymm.eq _ (Pi.single k 1),
    hrows p.1 hl, Matrix.transpose_apply, smul_eq_mul, mul_comm]

private theorem interior_sum (i j : Fin 5) (l : List (Fin 15 × Fin 15))
    (h : ∀ p ∈ l, p ∈ cuts b) :
    ((l.map splitOf).map (contribution S i j)).sum = (l.map weight).sum i j := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply,
      cut_value S b hmetric hrows i j p (h p List.mem_cons_self),
      ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq))]

include hzero

/-- The geometric symplectic coefficient at the full triple curve vanishes
on every ordered basis pair at the selected inverse-loop power. -/
theorem localized_symplecticCoefficient_basis (i j : Fin 5) :
    S.symplecticCoefficient (power b) beta (Pi.single i 1) (Pi.single j 1) =
      0 := by
  have hrow (s t : Fin 5) :
      η.form (Pi.single s 1)
        (S.coefficient (power b) beta (Pi.single t 1)) = paired (endpoint b) s t := by
    rw [← (endpoint_key b).1, ← (endpoint_key b).2]
    exact hrows _ (.inl rfl) s t
  rw [selected_sum S b hzero, splits]
  simp only [List.map_cons, List.sum_cons,
    interior_sum S b hmetric hrows i j (cuts b) (fun _ h ↦ h)]
  change (-1 : Coefficient)^0 * η.form (S.coefficient 0 0 (Pi.single i 1))
      (S.coefficient (power b) beta (Pi.single j 1)) +
    ((-1 : Coefficient)^power b * η.form
      (S.coefficient (power b) beta (Pi.single i 1))
      (S.coefficient 0 0 (Pi.single j 1)) + _) = _
  rw [S.coefficient_zero, LinearMap.id_apply, LinearMap.id_apply, hrow,
    η.isSymm.eq _ (Pi.single j 1), hrow, pow_zero, one_mul, ← add_assoc]
  exact congrFun (congrFun (sewing b) i) j

/-- The two nonlinear sewing equations hold on arbitrary equivariant states
for the identified metric and the lowered entries at the used rows. -/
theorem localized_symplecticCoefficient (a c : Fin 5 → Coefficient) :
    S.symplecticCoefficient (power b) beta a c = 0 :=
  CalibrationSewing.zero_of_basis S _ _
    (localized_symplecticCoefficient_basis S b hmetric hzero hrows) a c

end

include hmetric htwo hmixed hzero in
/-- For a geometric calibration, the two mixed exceptional rows follow
from virtual localization and the absence of connected supports. -/
theorem descendant_symplecticCoefficient (a c : Fin 5 → Coefficient) :
    S.symplecticCoefficient (power b) beta a c = 0 :=
  localized_symplecticCoefficient S b hmetric hzero (lowered S b htwo hmixed) a c

end AxiomaticGW.GKM.CalibrationTriple
