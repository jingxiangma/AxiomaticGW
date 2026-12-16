/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovClassical
public import AxiomaticGW.GKM.Fixtures.PrimitiveNovikovFrame
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliJet

/-! # The classical graph of the first positive Novikov window

At zero curve degree the primitive projector norms, linear calibration and
surface frame recover the toric Euler classes, tangent-character Bernoulli
loop and labelled restriction matrix. Hence in dimensions at most one the
checked packet realizes the complete classical graph in surface coordinates. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients EquivariantCalibrationReplay Matrix GiventalNovikovClassical
open BlowupQuantumIdempotents (Index)
open GiventalNovikovJet (linearLoop linearTranslation)

variable (X : SurfaceTarget)

/-- The zero curve coefficient of the primitive-window representative is its constant part. -/
theorem representative_zero (a : FirstOrderFixedPoints.Scalars Coefficient
    (BlowupQuantumIdempotents.Direction X)) : representative X Coefficient a 0 = a.fst := by
  change (if (0 : X.Curve) = 0 then a.fst else _) = a.fst
  exact if_pos rfl

/-- The actual Novikov forward matrix at zero is the accepted toric restriction
matrix, with the original surface basis as columns. -/
theorem forward_classical :
    Matrix.map (forwardSeries X) (augmentation X.effective) = (request X).restrictions := by
  funext i j
  change representative X Coefficient ((forward X).col j i) 0 = _
  rw [representative_zero, forward_col, GenusTwoPrimitiveQuartic.toricBasis_apply]
  rfl

theorem euler_classical :
    (fun i ↦ seriesInverseNorm X i 0) = (request X).euler := by
  funext i
  rw [seriesInverseNorm, representative_zero]
  change (SemisimpleCalibration.presentation X).request.euler i = _
  rw [SemisimpleCalibration.request_eq]

theorem loop_classical (n : ℕ) (hn : n ≤ 1) :
    (fun i j ↦ linearLoop X.effective (seriesLoop X) n i j 0) =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ((certified X).classical X.effective).normalized.trans
      (ClassicalBernoulliLoop.certifiedJet X 1).normalized.symm
  · funext i j
    change representative X Coefficient (PrimitiveElliptic.linearMatrix X 0 i j) 0 = _
    rw [representative_zero, PrimitiveElliptic.linear_constant]
    by_cases h : i = j
    · subst j
      simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_eq,
        ClassicalBernoulliLoop.linear_entry]
    · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_ne _ h,
        map_zero]

variable {S : Type} [Fintype S] {g : ℕ} {C : StableCurveCohomology Coefficient}

/-- Equality of metrics and the specified loop entries suffices at the retained
dimension. The flat-unit equations force the remaining translation entries. -/
theorem graphClass_of_loop_agree (st : StableArity g S) {m : ℕ}
    (hd : StableArity.dimension g S ≤ m) (Z : StrataRealization C g S)
    {e e' : Index X → Coefficient} {R R' : ℕ → Matrix (Index X) (Index X) Coefficient}
    {T T' : ℕ → Index X → Coefficient} (J : GiventalJet.Certified m e R T)
    (J' : GiventalJet.Certified m e' R' T')
    (J'' : GiventalJet.Certified (StableArity.dimension g S) e' R' T')
    (he : e = e') (hR : ∀ n ≤ m, R n = R' n) (b : S → Index X → Coefficient) :
    GiventalGraphAction.graphClass J g Z b = GiventalGraphAction.graphClass J'' g Z b := by
  subst e'
  have same : GiventalJet.Certified m e R' T :=
    J.of_agree (fun k hk ↦ (hR k hk).symm) (fun _ _ ↦ rfl)
  apply GiventalGraphAction.graphClass_independent J J'' st hd (le_refl _) _ _ Z b
  · exact fun k hk ↦ hR k (hk.trans hd)
  · exact fun k hk ↦ same.translation_unique J' ⟨k, by omega⟩

/-- In moduli dimension at most one, the primitive packet's zero curve class
in surface coordinates is the canonical Bernoulli field graph. Novikov-valued
insertions contribute their constant coefficient in the native toric basis. -/
theorem surfaceClass_zero_eq_bernoulli (st : StableArity g S) (hd : StableArity.dimension g S ≤ 1)
    (Z : StrataRealization C g S)
    (a : S → Index X → NovikovSeries X.effective Coefficient) :
    (frame X).surfaceClass (certified X) 0 (by rw [bounded_frame]; exact Finset.mem_insert_self ..)
        g Z a = GiventalGraphAction.graphClass
        (ClassicalBernoulliLoop.certifiedJet X (StableArity.dimension g S)) g Z
        (fun s ↦ (request X).restrictions *ᵥ fun j ↦ a s j 0) := by
  rw [surfaceClass_zero, forward_classical]
  let canonical := ClassicalBernoulliLoop.certifiedJet X 1
  exact graphClass_of_loop_agree X st hd Z ((certified X).classical X.effective) canonical _
    (euler_classical X) (loop_classical X) _

end AxiomaticGW.GKM.PrimitiveNovikovWindow
