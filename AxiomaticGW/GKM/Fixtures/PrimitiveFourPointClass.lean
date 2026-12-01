/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointRealization
public import AxiomaticGW.GKM.Fixtures.PrimitiveFourPointWeights
public import AxiomaticGW.Tautological.FourPointDivisors

/-! # The full codimension-one primitive four-point correction

Under the primitive universal-curve and gluing laws, all eight columns of the graph
action represent the same normalized point class. This identifies their sum in
cohomology, and gives the flat-unit cancellation before integration.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveFourPoint
open EquivariantCoefficients PsiBoundaryExpansion
open BlowupQuantumIdempotents (Index Direction)
noncomputable section

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
  {F : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
  (Q : ForgetfulSquareCompatibility F S) (N : NonseparatingPushforward C I)
  (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K S N)
  (H : TailForgetCompatible C)
  (X : SurfaceTarget) (d : Direction X) (u : Index X → Coefficient)
  (v : Fin 4 → Index X → Coefficient)

include Q N K hK H

/-- The four-point class is the degree from the complete graph action times kappa one.
The equality is in stable-curve cohomology and uses no injectivity of integration. -/
theorem classValue_eq_smul_kappa :
    classValue P F S X d u v = degree X d u v • P.kappa F 0 (Fin 4) WDVV.stableArity 1 := by
  have hcol (k : Fin 8) : columnClass P F S k = P.kappa F 0 (Fin 4) WDVV.stableArity 1 := by
    fin_cases k
    · rfl
    all_goals first
      | exact (FourPointDivisors.kappa_eq_psi Q N P K hK H _).symm
      | exact (FourPointDivisors.kappa_eq_boundary Q N P K hK H _).symm
  simp only [classValue, hcol, ← Finset.sum_smul, degree, expression, map_sum,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one]

/-- A flat-unit input kills the class correction itself in every primitive direction. -/
theorem classValue_unit (k : Fin 4) (hk : v k = 1) : classValue P F S X d u v = 0 := by
  rw [classValue_eq_smul_kappa Q N P K hK H, unit_degree X d u v k hk, zero_smul]

/-- The native three-point tensor supplies the full divisor class with an anticanonical mark. -/
theorem classValue_anticanonical (i j k : Index X) :
    let r := EquivariantCalibrationReplay.request X
    classValue P F S X d u ![r.tangentSum, r.restrictions.col i,
      r.restrictions.col j, r.restrictions.col k] =
      ((EquivariantCalibrationReplay.energy X d : Coefficient) *
        SmallQuantumGeneratorComparison.tensor x y X d i j k) •
        P.kappa F 0 (Fin 4) WDVV.stableArity 1 := by
  dsimp only
  rw [classValue_eq_smul_kappa Q N P K hK H, anticanonical_basis_degree]

end
end AxiomaticGW.GKM.PrimitiveFourPoint
