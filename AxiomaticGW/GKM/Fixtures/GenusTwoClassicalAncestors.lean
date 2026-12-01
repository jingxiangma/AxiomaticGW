/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalUnit
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgeGeometricVertex

/-! # All one-marked genus-two cotangent integrals of the classical surface graph -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalAncestors
open EquivariantCoefficients TensorProduct GenusTwoLocalizationClass
open GenusTwoClassicalComparison
open EllipticClassicalDiagonal (tangent tangent_ne_zero)
open BlowupQuantumIdempotents (Index)
noncomputable section

/-- The five fixed-point contributions in order of external cotangent power.
Both Chern characters are the signed tangent weights at the original projector. -/
def weight (X : SurfaceTarget) (i : Index X) (k : ℕ) : Coefficient :=
  let u := tangent X i 0
  let v := tangent X i 1
  match k with
  | 1 => -(u⁻¹ + v⁻¹) / 2880
  | 2 => 7 * (u*v) * (u⁻¹ + v⁻¹)^2 / 5760
  | 3 => -(u+v) / 480
  | 4 => u*v / 1152
  | _ => 0

/-- The full localized ancestor for any fixed-point insertion. -/
def value (X : SurfaceTarget) (a : Index X → Coefficient) (k : ℕ) : Coefficient :=
  ∑ i, a i * weight X i k

/-- The primary vanishes, since the top Hodge square is zero. -/
theorem value_zero (X : SurfaceTarget) (a : Index X → Coefficient) : value X a 0 = 0 := by
  simp only [value, weight, mul_zero, Finset.sum_const_zero]

/-- All higher cotangent powers vanish for every insertion. -/
theorem value_above (X : SurfaceTarget) (a : Index X → Coefficient) {k : ℕ} (hk : 4 < k) :
    value X a k = 0 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
  rw [show k = n + 5 by omega]
  simp only [value, weight, mul_zero, Finset.sum_const_zero]

/-- For the unit insertion every pole in the cotangent-square integral cancels.
The common formula uses the already checked sum of the ordered native tangent coefficients. -/
theorem unit_second (X : SurfaceTarget) :
    value X (fun _ ↦ 1) 2 = 7 * (9 - (X.blowups : Coefficient)) / 5760 := by
  let f := GenusTwoClassicalDivisor.coefficients X
  have hw (i : Index X) : weight X i 2 =
      (f i 0 2 + f i 2 0 + 2 * f i 1 1) * (7 / 5760) := by
    change _ = (GenusTwoClassicalDivisor.coefficients X i 0 2 +
      GenusTwoClassicalDivisor.coefficients X i 2 0 +
      2 * GenusTwoClassicalDivisor.coefficients X i 1 1) * _
    rw [GenusTwoClassicalQuadratic.coefficients_quadratic,
      (EllipticClassicalDiagonal.tangent_frame X i).1,
      (EllipticClassicalDiagonal.tangent_frame X i).2]
    have factor (u v : Coefficient) (hu : u ≠ 0) (hv : v ≠ 0) :
        7 * (u*v) * (u⁻¹+v⁻¹)^2 / 5760 = (u+v)^2 / (u*v) * (7/5760) := by
      field_simp [hu, hv]
      ring
    exact factor _ _ (tangent_ne_zero X i 0) (tangent_ne_zero X i 1)
  simp only [value, one_mul, hw, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [f]
  cases X
  all_goals simp only [GenusTwoClassicalDivisor.coefficients]
  all_goals first
    | rw [← Finset.sum_add_distrib, HodgeDegreeZeroRegularity.Plane.sum_lambda2,
        HodgeDegreeZeroRegularity.Plane.sum_lambda1Squared]
    | rw [← Finset.sum_add_distrib, HodgeDegreeZeroRegularity.OneBlowup.sum_lambda2,
        HodgeDegreeZeroRegularity.OneBlowup.sum_lambda1Squared]
    | rw [← Finset.sum_add_distrib, HodgeDegreeZeroRegularity.TwoBlowups.sum_lambda2,
        HodgeDegreeZeroRegularity.TwoBlowups.sum_lambda1Squared]
  all_goals norm_num [SurfaceTarget.blowups]

variable {C : StableCurveCohomology ℚ}

/-- Integrate the realized curve class against the indicated one-marked cotangent
monomial, extending the rational functional along the fixed torus coefficient factor. -/
def pairing (P : PsiClasses C) (I : StableCurveIntegration C) (k : ℕ) :
    Coefficient ⊗[ℚ] (C.H 2 (Fin 1)) →ₗ[ℚ] Coefficient :=
  (TensorProduct.rid ℚ Coefficient).toLinearMap.comp
    (((I.integrate 2 (Fin 1) (stable 1)).comp
      (LinearMap.mulRight ℚ (P.monomial 2 (Fin 1) (stable 1) [k].get))).lTensor Coefficient)

theorem pairing_tmul (P : PsiClasses C) (I : StableCurveIntegration C) (k : ℕ)
    (c : Coefficient) (v : C.H 2 (Fin 1)) :
    pairing P I k (c ⊗ₜ[ℚ] v) = c *
      (I.integrate 2 (Fin 1) (stable 1) (v * P.monomial 2 _ (stable 1) [k].get) : Coefficient) := by
  unfold pairing
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, LinearMap.mulRight_apply, mul_comm c]
  exact ratCast_smul_eq ℚ Coefficient _ _

private theorem pairing_coefficient (D : HodgeClasses C) (P : PsiClasses C)
    (I : StableCurveIntegration C) (k : ℕ) (i j : Fin 3) (c : Coefficient) :
    pairing P I k (c ⊗ₜ[ℚ] ((D.coefficient 1 i : C.H 2 (Fin 1)) * D.coefficient 1 j)) =
      c * (moment D P I i j [k] : Coefficient) := pairing_tmul _ _ _ _ _

private theorem moment_support (D : HodgeClasses C) (P : PsiClasses C)
    (I : StableCurveIntegration C) (i j : Fin 3) (k n : ℕ) (hs : n + i.val + j.val = 4) (v : ℚ)
    (h : moment D P I i j [n] = v) : moment D P I i j [k] = if k = n then v else 0 := by
  split_ifs with hk
  · simpa only [hk] using h
  · apply moment_off_degree
    simp only [List.sum_cons, List.sum_nil, add_zero, List.length_cons, List.length_nil]
    omega

variable {I : StableCurveIntegration C} {D : HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- Integration of a single weighted pair of actual Hodge Euler factors recovers
the fixed-point table. The four nonzero Hodge moments come from the original DVV,
Picard and boundary rows. All off-degree moments vanish by the integration grading. -/
theorem pairing_factors (P : PsiClasses C) (H : D.Natural)
    (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : GenusTwoHodgeNormalization.Normalization D N)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (dvv : PointTarget.DVVRecursion P I)
    (zero : PointTarget.DVVCalculation.value P I 0 [0, 0, 0] = 1)
    (one : PointTarget.DVVCalculation.value P I 1 [1] = 1 / 24)
    (X : SurfaceTarget) (i : Index X) (a : Coefficient) (k : ℕ) :
    pairing P I k (mapFactors (RingHom.id Coefficient)
      (weightedFactors D a (tangent X i 0) (tangent X i 1))) = a * weight X i k := by
  have sq := GenusTwoHodgeNormalizedPacket.square B E S
  have pure : moment D P I 0 0 [4] = 1/1152 :=
    GenusTwoHodgeDVV.pure_moments P I dvv zero one 0
  have first := GenusTwoHodgePicardMoments.first_cube P F N B dvv zero one
  have second := GenusTwoHodgeNormalization.second_square P F N E B sq dvv zero one
  have mixed := GenusTwoHodgeNormalization.first_second_marked P F N E B dvv zero one
  have h₀ := moment_support D P I 0 0 k 4 (by decide) _ pure
  have h₁ := moment_support D P I 0 1 k 3 (by decide) _ first
  have h₂ := moment_support D P I 0 2 k 2 (by decide) _ second
  have h₃ := moment_support D P I 1 2 k 1 (by decide) _ mixed
  have t₀ := pairing_coefficient D P I k 0 0
  have t₁ := pairing_coefficient D P I k 0 1
  have t₂ := pairing_coefficient D P I k 0 2
  have t₃ := pairing_coefficient D P I k 1 2
  simp only [HodgeClasses.coefficient, one_mul] at t₀ t₁ t₂ t₃
  rw [weightedFactors_eq D H sq _ _ _ (tangent_ne_zero X i 0) (tangent_ne_zero X i 1)]
  simp only [map_add, mapFactors_tmul, RingHom.id_apply, t₀, t₁, t₂, t₃, h₀, h₁, h₂, h₃]
  by_cases hk : k ≤ 4
  · interval_cases k <;> norm_num [weight] <;> ring
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
    have h : k = n + 5 := by omega
    rw [if_neg (show k ≠ 4 by omega), if_neg (show k ≠ 3 by omega),
      if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 1 by omega),
      show weight X i k = 0 by rw [h]; rfl]
    simp only [Rat.cast_zero, mul_zero, add_zero]

/-- Pairing the original finite graph with every cotangent power gives its numerical
ancestor for an arbitrary insertion on each surface. The genus-zero volume and
original elliptic cotangent row normalize the four surviving genus-two moments. -/
theorem integrate_graph (P : PsiClasses C) (H : D.Natural)
    (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (E : GenusTwoHodgeNormalization.Normalization D N)
    (S : GenusTwoHodgeNormalizedPacket.SecondRealization D F N A)
    (hb : GenusTwoHodgeNormalization.bothRefinements.Compatible A F N)
    (hr : ∀ j, GenusTwoClassicalCubicRows.boundaryWitness.weights j ≠ 0 →
      (A 2 (Fin 1)).map (RelationCertificate.interpret GenusTwoClassicalCubicRows.columns
        (GenusTwoClassicalCubicRows.rows j)) = 0)
    (R : PacketRelations (A 2 (Fin 1)).map)
    (hu : (A 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) AdmcyclesHodgeStrataNormalization.stable)) = 1)
    (dvv : PointTarget.DVVRecursion P I) (ell : GenusTwoHodgeGeometricVertex.EllipticPsi P F N A)
    (vol : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (X : SurfaceTarget) (a : Index X → Coefficient) (k : ℕ) :
    pairing P I k (graph (A 2 (Fin 1)).map X a) = value X a k := by
  have zero := PointTarget.DVVCalculation.initial_zero P I
    (by decide : Fintype.card (Option Bool) = 3) PsiBoundaryExpansion.tailStable vol
  have one := PointTarget.DVVCalculation.initial_one P I
    (GenusTwoHodgeGeometricVertex.elliptic_integral P ell vol)
  rw [graph_eq_tangent X B E S H hb hr R hu, map_sum, value]
  exact Finset.sum_congr rfl fun i _ ↦ pairing_factors P H B E S dvv zero one X i (a i) k

end
end AxiomaticGW.GKM.GenusTwoClassicalAncestors
