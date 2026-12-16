/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovFrame
public import AxiomaticGW.GKM.GiventalThreePoint

/-! # Three-point flat-unit normalization in the original surface basis

The quantum projectors and diagonal norms may both vary with the curve class.
Inserting the flat unit recovers the surface metric after the complete graph sum.
For a constant surface metric its positive curve coefficients therefore vanish.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame
open Matrix GiventalNovikovEdge GiventalNovikovJet
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q eta : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K}

/-- The complete graph tensor with the surface unit and two surface basis insertions
gives the corresponding coefficient of the original surface metric. -/
theorem Certified.surface_threePoint (F : Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T) (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 3)) (i j : ι) :
    F.surfaceClass J β hb 0 Z ![u, Pi.single i 1, Pi.single j 1] =
      eta i j β • Z.map (StrataModule.basis
        (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [Certified.surfaceClass, GiventalNovikovGraphAction.threePoint]
  apply congrArg (· • _)
  apply (quotient_eq_iff D E _ _).mp _ β hb
  have hu (k : ι) : project D E ((P *ᵥ u) k) = 1 :=
    congrFun ((F.restrict_project u).trans F.unit_eq) k
  have hm := congrFun (congrFun F.metric_eq i) j
  rw [Matrix.mul_apply] at hm
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply] at hm
  change project D E _ = project D E (eta i j)
  simp only [Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.mulVec_single_one, Matrix.col_apply,
    map_sum, map_mul, hu, one_mul]
  rw [← hm]
  exact Finset.sum_congr rfl (fun k _ ↦ by ring)

/-- For a constant surface metric and a normalized fundamental realization, this is the
CohFT three-point unit axiom coefficient by coefficient, including every positive class. -/
theorem Certified.surface_normalization (F : Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T) (β : B) (hb : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 3))
    (hZ : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) = 1)
    (m : Matrix ι ι K) (hm : eta = m.map (NovikovSeries.C D)) (i j : ι) :
    F.surfaceClass J β hb 0 Z ![u, Pi.single i 1, Pi.single j 1] =
      if β = 0 then algebraMap K (C.H 0 (Fin 3)) (m i j) else 0 := by
  rw [F.surface_threePoint J, hZ, hm]
  by_cases h0 : β = 0
  · subst β
    have hz : NovikovSeries.C D (m i j) 0 = m i j := NovikovSeries.coeff_C_zero D _
    rw [if_pos rfl, Matrix.map_apply, hz, Algebra.smul_def, mul_one]
  · have hp : NovikovSeries.C D (m i j) β = 0 := NovikovSeries.coeff_C_ne D h0 _
    rw [if_neg h0, Matrix.map_apply, hp, zero_smul]

end AxiomaticGW.GKM.GiventalNovikovFrame
