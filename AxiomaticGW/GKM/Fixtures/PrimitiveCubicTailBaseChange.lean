/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDescendant

/-! # Specializing a regular tail at the one-marked genus-two vertex

A tail column may be nonconstant in the torus characters. Specialize its
coordinates in the flat surface basis and use linearity of the one-marked
virtual pushforward. The regularity argument concerns the complete class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients

namespace GenusTwoClassSpecialization

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    {L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I}

/-- Regular coefficients act on regular curve classes before and after specialization. -/
theorem Regular.smul {x : C.H 2 (Fin 1)} {v : CQ.H 2 (Fin 1)} {c : Coefficient} {q : ℚ}
    (hx : Regular L x v) (hc : Specializes c q) : Regular L (c • x) (q • v) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  induction hx with
  | term ha w =>
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, smul_smul]
    exact Regular.term (hc.mul ha) w
  | add _ _ hx hy =>
    rw [smul_add, smul_add]
    exact hx.add hy

/-- A finite sum of regular classes specializes term by term. -/
theorem Regular.sum {ι : Type*} (s : Finset ι) (x : ι → C.H 2 (Fin 1))
    (v : ι → CQ.H 2 (Fin 1)) (h : ∀ i ∈ s, Regular L (x i) (v i)) :
    Regular L (∑ i ∈ s, x i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, TensorProduct.tmul_zero, map_zero, smul_zero] using
      Regular.term (B := L) (PrimitiveEllipticAllPowers.const_specializes 1) (0 : CQ.H 2 (Fin 1))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end GenusTwoClassSpecialization

namespace PrimitiveCubicTailBaseChange

open PrimitiveNovikovWindow (count)
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassSpecialization (Regular)
open PrimitivePacketTails (coordinates)

open SmallQuantumGeneratorComparison (state)

/-- The complete virtual pushforward at a fixed class specializes on
moving states as soon as it does on the flat basis and each coordinate
of the state specializes. No regularity of individual loci is needed. -/
theorem of_basis (X : SurfaceTarget) (β : X.Curve)
    {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective CQ)
    (hbase : ∀ i, Regular L (F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ Pi.single i 1))
      (Ω.omega 2 (Fin 1) (stable 1) β (fun _ ↦ (state X i).value)))
    (u : Index X → Coefficient) (a : SurfaceCohomology X.blowups)
    (h : ∀ i, Specializes (u i) (coordinates X a i)) :
    Regular L (F.omega 2 (Fin 1) (stable 1) β (fun _ ↦ u))
      (Ω.omega 2 (Fin 1) (stable 1) β (fun _ ↦ a)) := by
  let E := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm
    (F.omega 2 (Fin 1) (stable 1) β)
  let A := (MultilinearMap.ofSubsingleton ℚ _ _ (0 : Fin 1)).symm
    (Ω.omega 2 (Fin 1) (stable 1) β)
  let Q := A.comp (coordinates X).symm.toLinearMap
  have basis (i : Index X) : Regular L (E (Pi.single i 1)) (Q (Pi.single i 1)) := by
    rw [show Q (Pi.single i 1) = A (state X i).value from
      congrArg A (PrimitivePacketTails.coordinates_symm_single X i)]
    exact hbase i
  have ha : Q (coordinates X a) = A a := by
    simp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change Regular L (E u) (A a)
  rw [← ha, ← Finset.univ_sum_single u, ← Finset.univ_sum_single (coordinates X a),
    map_sum, map_sum]
  apply Regular.sum
  intro i _
  simpa only [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one] using (basis i).smul (h i)

/-- Extend the zero-curve comparison on rational lifts to any regular state
specializing to the prescribed ordinary surface class. -/
theorem zero (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective G.single.curves}
    (B : PrimitiveCubicDescendant.BaseChange X d j F P I G Ω)
    (u : Index X → Coefficient) (a : SurfaceCohomology X.blowups)
    (h : ∀ i, Specializes (u i) (coordinates X a i)) :
    Regular G.single.L (F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ u))
      (Ω.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ a)) := by
  refine of_basis X 0 G.single.L F Ω ?_ u a h
  intro i
  have b := B.zero ((coordinates X).symm (Pi.single i 1))
  have lift : (fun t ↦ ((Pi.single i 1 : Index X → ℚ) t : Coefficient)) = Pi.single i 1 := by
    funext t
    simp only [Pi.single_apply]
    split <;> simp only [Rat.cast_one, Rat.cast_zero]
  rw [LinearEquiv.apply_symm_apply, lift] at b
  rw [PrimitivePacketTails.coordinates_symm_single] at b
  exact b

end PrimitiveCubicTailBaseChange
end AxiomaticGW.GKM
