/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSubmitted
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCalibration

/-! # Third descendants with an independently supplied two-point operator

Use the degree-zero metric of the submitted frame to lower the attaching
index. The three resulting matrices determine all the tail columns, before
applying the curve-zero tensor or pairing with a cotangent monomial.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicNativeTails

open EquivariantCoefficients PrimitiveNovikovWindow Matrix
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open EquivariantCalibrationReplay (paired tables)

variable (X : SurfaceTarget) (d : Fin (count X))
variable {η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    (hη : ∀ i j b, b ∈ X.effective.bounded (bound X) → η i j b = surfaceMetric X i j b)

/-- The classical coefficient of the submitted flat metric. -/
def metric (η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)) :
    Matrix (Index X) (Index X) Coefficient :=
  of fun i j ↦ η i j 0

include hη in
theorem metric_eq : metric X η = (tables X).metric := by
  ext i j
  rw [metric, of_apply, hη i j 0 (GeneratorProjection.zero_mem_window X),
    surfaceMetric, NovikovSeries.coeff_C_zero]

include hη in
/-- The attaching node is the row index. The test checks every column, even
when the final query uses only one of them. -/
theorem operator_iff (m : Fin 3) (S : Matrix (Index X) (Index X) Coefficient) :
    S.mulVecLin = PrimitivePacketTails.calibration X (m.val+1) (curve X d) ↔
      metric X η * S = paired X m (direction X d) := by
  rw [PrimitiveCubicCalibration.calibration_eq_iff, metric_eq X hη,
    PrimitiveEllipticAllPowers.toric_native]
  simp only [mulVecLin_apply, mulVec_single_one]
  constructor
  · intro h
    exact Matrix.ext h
  · intro h i j
    exact congrFun (congrFun h i) j

variable (j : Index X)
    {g h u : Index X → (NovikovSeries X.effective Coefficient)}
    {M Q : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → (NovikovSeries X.effective Coefficient)}
    (frame : GiventalNovikovFrame.Certified X.effective (bound X) g M Q η u)
    (jet : GiventalNovikovJet.Certified X.effective (bound X) 3 g h R T)
    {C : StableCurveCohomology Coefficient} (P : PsiClasses C) (I : StableCurveIntegration C)
    (Z : StrataRealization C 2 (Fin 1)) (S : Fin 3 → Matrix (Index X) (Index X) Coefficient)

/-- The marking has power three on the source. In order, the curve-zero
ancestors are paired with powers two, one and zero. -/
def value : Coefficient :=
  let trace := I.integrate 2 (Fin 1) (stable 1)
  let test := P.monomial 2 (Fin 1) (stable 1)
  trace (frame.flatTensor jet (curve X d) (curve_mem X d) 2 Z (fun _ ↦ Pi.single j 1) *
    test (fun _ ↦ 3)) +
    ∑ m : Fin 3,
      trace (frame.flatTensor jet 0 (GeneratorProjection.zero_mem_window X) 2 Z
        (fun _ ↦ (S m).col j) * test (fun _ ↦ 2 - m.val))

include hη in
/-- Replace all three calibrated columns by the supplied operators.
This equality uses neither a specialization nor a geometric localization hypothesis. -/
theorem value_eq
    (hS : ∀ m, metric X η * S m = paired X m (direction X d)) :
    PrimitiveCubicSubmitted.value X d j frame jet P I Z 3 =
      value X d j frame jet P I Z S := by
  unfold PrimitiveCubicSubmitted.value value
  dsimp only
  rw [show 3 - 5 = (0 : ℕ) by decide, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [← (operator_iff X d hη m (S m)).mpr (hS m), mulVecLin_apply, mulVec_single_one]

end AxiomaticGW.GKM.PrimitiveCubicNativeTails
