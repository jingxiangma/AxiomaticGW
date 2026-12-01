/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDiagonal
public import AxiomaticGW.GKM.Fixtures.GenusTwoHodgePicardMoments
public import AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroCoefficientFormula

/-! # The classical diagonal on the one-marked genus-two divisor graphs

The inverse-loop leg, unit translation, and three raw boundary occurrences retain
the five original admcycles columns. The loop's two branches can be exchanged.
The marked separating tree has trivial automorphism group and occurs in both orders.
The base field of the Hodge realization is rational. Extending it by tensor product
keeps the torus characters of each fixed point until after the graph comparison.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalDivisor
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open HodgeDegreeOneRealization AdmcyclesHodgeStrataCandidates
open TensorProduct
noncomputable section

/-- The leg, translation, and three raw gluing operations in the incoming order. -/
def columns : Fin 5 → TautologicalStratum 2 (Fin 1) :=
  ![(TautologicalStratum.fundamental 2 (Fin 1) stable).addLegPsi (fun _ ↦ 1),
    TautologicalStratum.kappaGenerator 2 (Fin 1) stable 1, loop.stratum,
    separatingMarkedLeft.stratum, separatingMarkedRight.stratum]

theorem columns_eq : columns = raw01Degree1Columns := by
  rw [columns, raw01Degree1Columns, rawGraph1_eq_psi, rawGraph2_eq_kappa, rawGraph3_eq_loop,
    rawGraph4_eq_left, rawGraph5_eq_right]

/-- Only the loop has a symmetry after fixing the external marking. -/
theorem automorphisms : loop.graph.automorphismCount = 2 ∧
    separatingMarkedLeft.graph.automorphismCount = 1 ∧
    separatingMarkedRight.graph.automorphismCount = 1 := by decide +kernel

variable (X : SurfaceTarget)

/-- Fixed-point summand of the canonical TFT at a vertex with insertion product `z`. -/
def vertex (g : ℕ) (i : Index X) (z : Coefficient) : Coefficient :=
  ((request X).euler i)⁻¹ * (request X).euler i ^ g * z

theorem tft_one_marking (g : ℕ) (a : Index X → Coefficient) :
    (FixedPointAlgebra.algebra (accepted X).eulerUnits).correlator g (Fin 1) (fun _ ↦ a) =
      ∑ i, vertex X g i (a i) := by
  rw [FixedPointTFT.correlator_eq]
  simp only [vertex, StateSpaceCertificate.Accepts.eulerUnits, Units.val_inv_eq_inv_val,
    Units.val_mk0, (accepted X).euler_eq, Fin.prod_univ_one]

private theorem euler_ne_zero (i : Index X) : (request X).euler i ≠ 0 := by
  rw [← (accepted X).euler_eq]
  exact (accepted X).euler_ne_zero i

/-- Raw graph coefficients. The separating tree is written in both orders, so each
occurrence receives half of the unoriented contraction. -/
def weight (b a : Index X → Coefficient) (i : Index X) : Fin 5 → Coefficient :=
  let flag := EllipticClassicalDiagonal.edge X b i
  ![vertex X 2 i (-(b i * a i)), vertex X 2 i (a i * b i),
    vertex X 1 i (a i * flag) / (loop.graph.automorphismCount : Coefficient),
    vertex X 1 i (a i) * vertex X 1 i 1 * flag /
      (2 * (separatingMarkedLeft.graph.automorphismCount : Coefficient)),
    vertex X 1 i 1 * vertex X 1 i (a i) * flag /
      (2 * (separatingMarkedRight.graph.automorphismCount : Coefficient))]

/-- Every individual graph, before identifying the two isomorphic separating strata. -/
theorem weight_eq (b a : Index X → Coefficient) (i : Index X) (j : Fin 5) :
    weight X b a i j =
      raw01Degree1Coordinates j • (12 * b i * (request X).euler i * a i) := by
  have scalar (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z := by
    exact ratCast_smul_eq ℚ Coefficient q z
  rw [scalar]
  have he := euler_ne_zero X i
  fin_cases j <;>
    norm_num [weight, vertex, EllipticClassicalDiagonal.edge, raw01Degree1Coordinates,
      automorphisms.1, automorphisms.2.1, automorphisms.2.2, he]
    <;> field_simp <;> ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- All five graph contributions at one fixed point, with the prescribed realization. -/
def graph (b a : Index X → Coefficient) (i : Index X) : Coefficient ⊗[ℚ] V :=
  ∑ j, (weight X b a i j) ⊗ₜ[ℚ] ev (StrataModule.basis (columns j))

/-- The contraction is twelve times the weighted TFT acting on the original Hodge packet. -/
theorem graph_eq_packet (b a : Index X → Coefficient) (i : Index X) :
    graph X ev b a i = (12 * b i * (request X).euler i * a i) ⊗ₜ[ℚ] ev raw01Degree1 := by
  simp only [graph, columns_eq, weight_eq, raw01Degree1, RelationCertificate.interpret_apply,
    map_sum, map_smul, TensorProduct.tmul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact TensorProduct.smul_tmul (R := ℚ) (raw01Degree1Coordinates j)
    (12 * b i * (request X).euler i * a i) (ev (StrataModule.basis (raw01Degree1Columns j)))

/-- At the classical diagonal the Euler denominator cancels before summing fixed points. -/
theorem graph_diagonal (a : Index X → Coefficient) (i : Index X) :
    graph X ev (EllipticClassicalDiagonal.diagonal X) a i =
      (-(a i * (request X).tangentSum i)) ⊗ₜ[ℚ] ev raw01Degree1 := by
  rw [graph_eq_packet]
  congr 1
  unfold EllipticClassicalDiagonal.diagonal
  field_simp [euler_ne_zero X i]

/-- Actual ordered Hodge coefficients from the native degree-zero GKM archive. -/
def coefficients : (Y : SurfaceTarget) → Index Y → Fin 3 → Fin 3 → Coefficient
  | .plane => HodgeDegreeZeroFullCoefficientReplay.Plane.coefficients
  | .hirzebruchOne => HodgeDegreeZeroFullCoefficientReplay.OneBlowup.coefficients
  | .blowupTwo => HodgeDegreeZeroFullCoefficientReplay.TwoBlowups.coefficients

private theorem ordered_first (u v : Coefficient) (h : u * v ≠ 0) :
    HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient u v 0 1 +
      HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient u v 1 0 = -(u + v) := by
  norm_num [HodgeDegreeZeroCoefficientFormula.orderedChernCoefficient]
  field_simp [left_ne_zero_of_mul h, right_ne_zero_of_mul h]
  ring

open CurveConventionCertificate (character)

private theorem tangent_sum {u v z w : Fin 2 → ℤ}
    (h : (u = z ∧ v = w) ∨ (u = w ∧ v = z)) :
    character u + character v = character z + character w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

/-- Each fixed point retains both native ordered coefficients, including a possible
exchange of the two tangent branches between the fan and the serialized packet. -/
theorem coefficients_first (i : Index X) :
    coefficients X i 0 1 + coefficients X i 1 0 = -(request X).tangentSum i := by
  cases X
  case plane =>
    rw [coefficients, HodgeDegreeZeroCoefficientFormula.Plane.coefficients_eq_orderedChern,
      HodgeDegreeZeroCoefficientFormula.Plane.coefficients_eq_orderedChern,
      ordered_first _ _ (HodgeDegreeZeroCoefficientFormula.Plane.tangentProduct_ne_zero i)]
    unfold HodgeDegreeZeroCoefficientFormula.Plane.tangentWeight
    rw [HodgeDegreeZeroCoefficientReplay.Plane.tangent_eq_replay,
      tangent_sum (CurveReplay.Plane.accepted.tangent_eq i)]
    exact congrArg Neg.neg (CurveReplay.Plane.accepted.state_tangentSum i).symm
  case hirzebruchOne =>
    rw [coefficients, HodgeDegreeZeroCoefficientFormula.OneBlowup.coefficients_eq_orderedChern,
      HodgeDegreeZeroCoefficientFormula.OneBlowup.coefficients_eq_orderedChern,
      ordered_first _ _ (HodgeDegreeZeroCoefficientFormula.OneBlowup.tangentProduct_ne_zero i)]
    unfold HodgeDegreeZeroCoefficientFormula.OneBlowup.tangentWeight
    rw [HodgeDegreeZeroCoefficientReplay.OneBlowup.tangent_eq_replay,
      tangent_sum (CurveReplay.OneBlowup.accepted.tangent_eq i)]
    exact congrArg Neg.neg (CurveReplay.OneBlowup.accepted.state_tangentSum i).symm
  case blowupTwo =>
    rw [coefficients, HodgeDegreeZeroCoefficientFormula.TwoBlowups.coefficients_eq_orderedChern,
      HodgeDegreeZeroCoefficientFormula.TwoBlowups.coefficients_eq_orderedChern,
      ordered_first _ _ (HodgeDegreeZeroCoefficientFormula.TwoBlowups.tangentProduct_ne_zero i)]
    unfold HodgeDegreeZeroCoefficientFormula.TwoBlowups.tangentWeight
    rw [HodgeDegreeZeroCoefficientReplay.TwoBlowups.tangent_eq_replay,
      tangent_sum (CurveReplay.TwoBlowups.accepted.tangent_eq i)]
    exact congrArg Neg.neg (CurveReplay.TwoBlowups.accepted.state_tangentSum i).symm

open AdmcyclesHodgeStrataNormalization (rawComponent)

private theorem raw_degree_one (r s : Fin 3) :
    rawComponent r s 1 = if r.val + s.val = 1 then raw01Degree1 else 0 := by
  fin_cases r <;> fin_cases s <;> rfl

/-- All nine ordered Hodge components of codimension one in the surface packet. -/
def archive (a : Index X → Coefficient) (i : Index X) : Coefficient ⊗[ℚ] V :=
  ∑ r, ∑ s, (a i * coefficients X i r s) ⊗ₜ[ℚ] ev (rawComponent r s 1)

/-- Exact equality at each fixed point for an arbitrary input state and linear realization. -/
theorem graph_eq_archive (a : Index X → Coefficient) (i : Index X) :
    graph X ev (EllipticClassicalDiagonal.diagonal X) a i = archive X ev a i := by
  rw [graph_diagonal, archive]
  norm_num only [Fin.sum_univ_three, raw_degree_one, Fin.val_zero, Fin.val_one, Fin.val_two,
    if_true, if_false, map_zero, TensorProduct.tmul_zero, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, ← mul_add, coefficients_first, mul_neg]

variable {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {D : GenusTwoLocalizationClass.HodgeClasses C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}

/-- Realize the five operations as the marked cotangent line, forgetful kappa
pushforward, self-gluing, and the two ordered separating pushforwards. -/
theorem graph_eq_operations (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (hbase : (A 2 (Fin 1)).LegPsiCompatible P stable)
    (hfund : (A 2 (Fin 1)).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) stable)) = 1)
    (hnew : (A 2 (Option (Fin 1))).LegPsiCompatible P stable.option)
    (hvol : (A 2 (Option (Fin 1))).map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Option (Fin 1)) stable.option)) = 1)
    (hκ : (A 2 (Fin 1)).KappaForgetfulCompatible (A 2 (Option (Fin 1))) U stable 1)
    (hn : loop.Compatible A F N) (hl : separatingMarkedLeft.Compatible A F N)
    (hr : separatingMarkedRight.Compatible A F N) (b a : Index X → Coefficient) (i : Index X) :
    graph X (A 2 (Fin 1)).map b a i =
      (12 * b i * (request X).euler i * a i) ⊗ₜ[ℚ]
        ((-1 / 12 : ℚ) • P.psi 2 (Fin 1) stable 0 + (1 / 12 : ℚ) • P.kappa U 2 (Fin 1) stable 1 +
          (1 / 24 : ℚ) • loop.classValue F N + (1 / 24 : ℚ) • separatingMarkedLeft.classValue F N +
          (1 / 24 : ℚ) • separatingMarkedRight.classValue F N) := by
  rw [graph_eq_packet, map_raw_degree_one A U F N P hbase hfund hnew hvol hκ hn hl hr]

/-- Under the existing Picard realization this is the actual first Chern class times
the negative weighted tangent sum, in rational cohomology extended by both characters. -/
theorem realized (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (a : Index X → Coefficient) :
    (∑ i, graph X (A 2 (Fin 1)).map (EllipticClassicalDiagonal.diagonal X) a i) =
      (-(∑ i, a i * (request X).tangentSum i)) ⊗ₜ[ℚ] (D.first 1 : C.H 2 (Fin 1)) := by
  rw [B.first, ← Finset.sum_neg_distrib, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun i _ ↦ graph_diagonal X _ a i

/-- The original genus-two Picard row puts the same graph in the normalized discriminant
boundary frame, with half of the raw loop and twice the marked separating divisor. -/
theorem picard (B : GenusTwoHodgePicardMoments.PicardRealization D F N A)
    (a : Index X → Coefficient) (i : Index X) :
    graph X (A 2 (Fin 1)).map (EllipticClassicalDiagonal.diagonal X) a i =
      (-(a i * (request X).tangentSum i)) ⊗ₜ[ℚ] ((1 / 10 : ℚ) •
        ((1 / 2 : ℚ) • loop.classValue F N + (2 : ℚ) • separatingMarkedLeft.classValue F N)) := by
  rw [graph_diagonal, HodgeGenusTwoPicard.map_degree_one _ B.row,
    HodgeGenusTwoPicard.map_boundary A F N B.loopMap B.separatingMap]

end
end AxiomaticGW.GKM.GenusTwoClassicalDivisor
