/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDegrees
public import AxiomaticGW.GKM.Fixtures.EllipticClassicalDiagonal
public import AxiomaticGW.GKM.RegularSpecialization

/-! # Integration and ordinary specialization of the classical elliptic graph

The potentially singular summands of a genus-one primary combine to the pairing
with the first Chern class. Both the metric and the Chern coordinates specialize
regularly in the held toric frame. This recovers the genus-one divisor seeds.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticClassicalReplay
open Matrix EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)
noncomputable section

variable (X : SurfaceTarget)
variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Both native functionals are the integrals of the same classical graph class. -/
theorem degrees_of_graph (a : Index X → Coefficient)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    let c := EllipticClassicalDiagonal.classValue X U N P
      (EllipticClassicalDiagonal.diagonal X) a
    I.integrate 1 (Fin 1) stableArity c = primary X a ∧
    I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0 * c) = cotangent X a := by
  constructor
  · rw [EllipticClassicalDiagonal.integrate_classValue X U N P _ _ hk vol, primary]
    have hv : (∑ i, a i * EllipticClassicalDiagonal.diagonal X i) =
        (∑ i, a i * ((request X).tangentSum i / (request X).euler i)) * (-1 / 12) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold EllipticClassicalDiagonal.diagonal
      ring
    rw [hv]
    ring
  · exact EllipticClassicalDiagonal.integrate_psi_classValue X U N P _ a hk hp vol

/-- Reassemble the complete localized primary before specializing any Euler denominator. -/
theorem primary_eq_chern_pairing (j : Index X) :
    primary X ((request X).restrictions.col j) =
      -((tables X).metric *ᵥ (tables X).c1) j / 24 := by
  have h := accepted X
  rw [h.metric_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.c1_eq,
    h.restrictions_eq, h.euler_eq]
  unfold primary
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (request X).restrictions i j * ((request X).tangentSum i / (request X).euler i) =
      (request X).restrictions i j * ((Matrix.diagonal (fun k ↦ ((request X).euler k)⁻¹) *ᵥ
        (request X).tangentSum) i)
    rw [Matrix.mulVec_diagonal, div_eq_inv_mul]

/-- The original metric and first Chern tables give a regular ordinary value even
when individual toric summands have poles. -/
theorem primary_specializes (j : Index X) :
    Specializes (primary X ((request X).restrictions.col j))
      (-((request X).ordinaryMetric *ᵥ (request X).ordinaryC1) j / 24) := by
  have h := accepted X
  have hsum := Specializes.sum Finset.univ
    (fun k ↦ (tables X).metric j k * (tables X).c1 k)
    (fun k ↦ (request X).ordinaryMetric j k * (request X).ordinaryC1 k)
    (fun k _ ↦ (h.metric_specializes j k).mul (h.c1_specializes k))
  have hconst : Specializes (-1 / 24 : Coefficient) (-1 / 24) := by
    convert! specializes_of_eq_polynomial (MvPolynomial.C (-1 / 24)) rfl using 1 <;>
      norm_num [embed_C, atZero]
  rw [primary_eq_chern_pairing]
  convert! hsum.mul hconst using 1 <;> unfold Matrix.mulVec dotProduct <;> ring

/-- The ordinary Chern pairing is the audited hyperplane or exceptional divisor seed.
The unit and point primaries vanish in every fixed target. -/
theorem primary_ordinary (j : Index X) :
    Specializes (primary X ((request X).restrictions.col j))
      (match SmallQuantumGeneratorComparison.state X j with
        | .hyperplane => (SurfaceSeed.genusOneHyperplane : SurfaceSeed X).value
        | .exceptional e => (SurfaceSeed.genusOneExceptional e : SurfaceSeed X).value
        | _ => 0) := by
  convert! primary_specializes X j using 1
  revert j
  cases X <;> decide +kernel

/-- The flat unit's cotangent degree is the audited Euler-characteristic seed. -/
theorem cotangent_unit :
    cotangent X ((request X).restrictions.col (request X).unitIndex) =
      ((SurfaceSeed.genusOneUnit : SurfaceSeed X).value : Coefficient) := by
  have hu := (accepted X).unit_eq
  rw [(accepted X).restrictions_eq] at hu
  rw [hu, cotangent]
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, SurfaceSeed.value, SurfaceTarget.genusOneDilaton, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat]

/-- Any ordinary one-point theory obtained by regular specialization of the
integrated classical graph has the actual hyperplane, exceptional and unit seeds.
The hypothesis is uniform in the insertion and gives no numerical seed values. -/
theorem genus_one_seeds_of_specialization (ev : SurfaceQuery X → ℚ)
    (hk : P.kappa U 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1)
    (hsp : ∀ j (p : Fin 2), Specializes
      (I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0 ^ p.val *
        EllipticClassicalDiagonal.classValue X U N P (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j)))
      (ev ⟨1, 0, [⟨SmallQuantumGeneratorComparison.state X j, p.val⟩]⟩)) :
    ev SurfaceSeed.genusOneHyperplane.query = (-1 / 8) ∧
      (∀ e, ev (SurfaceSeed.genusOneExceptional e).query = (-1 / 24)) ∧
      ev SurfaceSeed.genusOneUnit.query = X.genusOneDilaton := by
  have primaryRow (j : Index X) := hsp j 0
  have label (s : SurfaceBasisLabel X) : ∃ j, SmallQuantumGeneratorComparison.state X j = s := by
    revert s
    cases X <;> decide +kernel
  have identify (j : Index X) := degrees_of_graph X U N P ((request X).restrictions.col j) hk hp vol
  simp only [Fin.val_zero, pow_zero, one_mul, (identify _).1] at primaryRow
  obtain ⟨j, hj⟩ := label .hyperplane
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hj, SurfaceSeed.query, SurfaceSeed.value] using
      (primaryRow j).unique (primary_ordinary X j)
  · intro e
    obtain ⟨k, he⟩ := label (.exceptional e)
    simpa only [he, SurfaceSeed.query, SurfaceSeed.value] using
      (primaryRow k).unique (primary_ordinary X k)
  · have hu := hsp (request X).unitIndex 1
    have labelUnit : SmallQuantumGeneratorComparison.state X (request X).unitIndex = .unit := by
      cases X <;> rfl
    simp only [Fin.val_one', Nat.mod_succ, pow_one, (identify _).2, cotangent_unit, labelUnit] at hu
    have hc : Specializes (((SurfaceSeed.genusOneUnit : SurfaceSeed X).value : ℚ) : Coefficient)
        (SurfaceSeed.genusOneUnit : SurfaceSeed X).value := by
      simpa only [embed_C, atZero, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using
        specializes_of_eq_polynomial
          (MvPolynomial.C (SurfaceSeed.genusOneUnit : SurfaceSeed X).value) rfl
    exact hu.unique hc

end
end AxiomaticGW.GKM.EllipticClassicalReplay
