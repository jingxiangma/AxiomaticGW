/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalTranslation
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticGraphs
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeNormalizedPacket

/-! # Genus-two quadratic graph action and the native tangent Hodge class

All nine original ordered character coefficients enter the comparison. The raw
degree-two relation identifies the mixed ordered pair with twice the second
Hodge packet. The geometric conclusion uses the existing class realizations.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusTwoClassicalDivisor (coefficients coefficients_first)
open AdmcyclesHodgeStrataCandidates TensorProduct
open AdmcyclesHodgeStrataNormalization (rawComponent)
noncomputable section

variable (X : SurfaceTarget) (i : Index X)

private theorem ordered_quadratic (c : Fin 3 → Fin 3 → Coefficient) (u v : Coefficient)
    (he : u * v ≠ 0)
    (hc : ∀ r s, c r s = HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient u v r s) :
    (c 0 2 + c 2 0 + 2*c 1 1) * c 0 0 = (c 0 1 + c 1 0)^2 := by
  norm_num [hc, HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient]
  field_simp [left_ne_zero_of_mul he, right_ne_zero_of_mul he]
  ring

/-- Character identity for the native Chern factors, checked before using a Hodge
class identity or any comparison with the reconstructed graph action. -/
theorem coefficients_quadratic :
    coefficients X i 0 2 + coefficients X i 2 0 + 2*coefficients X i 1 1 =
      (request X).tangentSum i^2 / (request X).euler i := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  have constant : coefficients X i 0 0 = (request X).euler i := by
    cases X
    · exact (HodgeDegreeZeroFullCoefficientReplay.Plane.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.Plane.coefficient00_eq_requestEuler i)
    · exact (HodgeDegreeZeroFullCoefficientReplay.OneBlowup.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.OneBlowup.coefficient00_eq_requestEuler i)
    · exact (HodgeDegreeZeroFullCoefficientReplay.TwoBlowups.coefficients_zero_zero i).trans
        (HodgeDegreeZeroCoefficientReplay.TwoBlowups.coefficient00_eq_requestEuler i)
  apply (eq_div_iff he).mpr
  rw [← constant, ← neg_sq ((request X).tangentSum i), ← coefficients_first]
  cases X
  · exact ordered_quadratic _ _ _
      (HodgeDegreeZeroCoefficientFormula.Plane.tangentProduct_ne_zero i)
      (HodgeDegreeZeroCoefficientFormula.Plane.coefficients_eq_orderedChern i)
  · exact ordered_quadratic _ _ _
      (HodgeDegreeZeroCoefficientFormula.OneBlowup.tangentProduct_ne_zero i)
      (HodgeDegreeZeroCoefficientFormula.OneBlowup.coefficients_eq_orderedChern i)
  · exact ordered_quadratic _ _ _
      (HodgeDegreeZeroCoefficientFormula.TwoBlowups.tangentProduct_ne_zero i)
      (HodgeDegreeZeroCoefficientFormula.TwoBlowups.coefficients_eq_orderedChern i)

private theorem raw_two (r s : Fin 3) :
    rawComponent r s 2 = if r.val + s.val = 2 then
      if r = 1 then (2 : ℚ) • raw02Degree2 else raw02Degree2 else 0 := by
  fin_cases r <;> fin_cases s <;> first | rfl | exact HodgeDegreeTwoRawRelation.raw_degree_two_equal

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The original native Hodge candidate at a fixed point, in stable-curve codimension two. -/
def archive (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ] ev (rawComponent r s 2)

theorem graph_tangent (a : Index X → Coefficient) :
    graph X i ev a = (a i * ((request X).tangentSum i ^ 2 / (request X).euler i)) ⊗ₜ[ℚ]
      ev raw02Degree2 := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [graph_eq_packet]
  congr 1
  unfold EllipticClassicalDiagonal.diagonal
  field_simp [he]
  ring

/-- Equality in the entire formal graph frame, valid before realization. -/
theorem graph_eq_archive (a : Index X → Coefficient) : graph X i ev a = archive X i ev a := by
  rw [graph_tangent, ← coefficients_quadratic, archive]
  norm_num only [Fin.sum_univ_three, raw_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    if_true, if_false, map_zero, map_smul, TensorProduct.tmul_zero, add_zero, zero_add]
  simp only [if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 1)]
  have twice (c : Coefficient) (v : V) : c ⊗ₜ[ℚ] ((2 : ℚ) • v) = (2*c) ⊗ₜ[ℚ] v := by
    rw [show (2 : ℚ) = 1+1 by norm_num, add_smul, one_smul, TensorProduct.tmul_add,
      ← TensorProduct.add_tmul, two_mul]
  rw [twice, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
  congr 1
  ring

/-- In the free strata module the same result is half of the original twenty-eight-term
packet with Hodge indices (1,1). Multiplicativity of a realization is unnecessary here. -/
theorem graph_eq_square_packet (a : Index X → Coefficient) :
    graph X i ev a =
      (72 * (request X).euler i * EllipticClassicalDiagonal.diagonal X i ^ 2 * a i) ⊗ₜ[ℚ]
        ev raw11Degree2 := by
  rw [graph_eq_packet, HodgeDegreeTwoRawRelation.raw_degree_two_equal, map_smul,
    show (2 : ℚ) = 1+1 by norm_num, add_smul, one_smul, TensorProduct.tmul_add,
    ← TensorProduct.add_tmul]
  congr 1
  ring

/-- Reconstruct the entire codimension-two localization archive from the original
classical PPZ vertex, leg and edge weights on every decorated graph isomorphism class. -/
theorem reconstruction (a : Index X → Coefficient) :
    (∑ s ∈ (TautologicalStratum.boundedStrata (Fin 1) 2 2).filter (fun s ↦ s.codimension = 2),
      (stratumWeight ((request X).euler i) (EllipticClassicalDiagonal.diagonal X i) (a i) s)
        ⊗ₜ[ℚ] ev (StrataModule.basis s)) = archive X i ev a :=
  (sum_over_strata X i ev a).trans (graph_eq_archive X i ev a)

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {D : GenusTwoLocalizationClass.HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- The realized graph is the degree-two Hodge term of the two tangent factors. -/
theorem realized (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (a : Index X → Coefficient) :
    graph X i (A 2 (Fin 1)).map a =
      (a i * (request X).euler i * ((EllipticClassicalDiagonal.tangent X i 0)⁻¹ +
        (EllipticClassicalDiagonal.tangent X i 1)⁻¹)^2) ⊗ₜ[ℚ]
          (D.second 1 : C.H 2 (Fin 1)) := by
  rw [graph_tangent, S.second, (EllipticClassicalDiagonal.tangent_frame X i).1,
    (EllipticClassicalDiagonal.tangent_frame X i).2]
  congr 1
  field_simp [EllipticClassicalDiagonal.tangent_ne_zero X i 0,
    EllipticClassicalDiagonal.tangent_ne_zero X i 1]
  ring

/-- The previously proved normalized Hodge square identifies the same graph with
half a square under the original Picard, normalization and second-packet inputs. -/
theorem realized_square (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : GenusTwoHodgeNormalization.Normalization D N)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (a : Index X → Coefficient) :
    graph X i (A 2 (Fin 1)).map a =
      (a i * ((request X).tangentSum i ^ 2 / (request X).euler i) / 2) ⊗ₜ[ℚ]
        ((D.first 1 : C.H 2 (Fin 1)) ^ 2) := by
  rw [graph_tangent, ← S.second, GenusTwoHodgeNormalizedPacket.square B E S, two_mul,
    TensorProduct.tmul_add, ← TensorProduct.add_tmul]
  congr 1
  ring

end
end AxiomaticGW.GKM.GenusTwoClassicalQuadratic
