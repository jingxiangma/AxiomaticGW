/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoCotangentBaseChange
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization

/-! # Ordinary specialization on the one-point genus-two curve space

The complete pushed-forward class may have a regular expansion even when
individual fixed-locus summands have poles. The relation below uses the
coefficient extension of the rational curve space. It imposes no virtual
dimension grading on states over the localized character field.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoClassSpecialization

open EquivariantCoefficients TensorProduct
open GenusTwoLocalizationClass (stable)
open GenusTwoCotangentBaseChange (Comparison)
open PrimitiveEllipticAllPowers (const_specializes)

variable {CQ : StableCurveCohomology ℚ} {C : StableCurveCohomology Coefficient}
    {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (B : Comparison PQ IQ P I)

/-- Finite sums of rational curve classes with coefficients regular at zero.
A witness is required only after summing the complete equivariant class. -/
inductive Regular : C.H 2 (Fin 1) → CQ.H 2 (Fin 1) → Prop
  | term {c : Coefficient} {q : ℚ} (hc : Specializes c q) (v : CQ.H 2 (Fin 1)) :
      Regular (B.lift (c ⊗ₜ[ℚ] v)) (q • v)
  | add {x y a b} (hx : Regular x a) (hy : Regular y b) : Regular (x + y) (a + b)

variable {B} {x : C.H 2 (Fin 1)} {v : CQ.H 2 (Fin 1)}

/-- Proper pushforward specializes after multiplication by any rational test class. -/
theorem Regular.test (h : Regular B x v) (w : CQ.H 2 (Fin 1)) :
    Specializes (I.integrate 2 _ (stable 1) (x * B.lift (1 ⊗ₜ[ℚ] w)))
      (IQ.integrate 2 _ (stable 1) (v * w)) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  induction h with
  | term hc z =>
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, B.trace_tmul,
      smul_mul_assoc, map_smul, smul_eq_mul]
    exact hc.mul (const_specializes _)
  | add _ _ hx hy =>
    rw [add_mul, add_mul, map_add, map_add]
    exact hx.add hy

/-- In particular the primary integrals specialize. -/
theorem Regular.primary (h : Regular B x v) :
    Specializes (I.integrate 2 _ (stable 1) x) (IQ.integrate 2 _ (stable 1) v) := by
  induction h with
  | term hc z =>
    rw [B.trace_tmul, map_smul, smul_eq_mul]
    exact hc.mul (const_specializes _)
  | add _ _ hx hy =>
    rw [map_add, map_add]
    exact hx.add hy

/-- A first ancestor uses the same marked cotangent class on the two sides. -/
theorem Regular.first (h : Regular B x v) :
    Specializes (I.integrate 2 _ (stable 1) (x * P.psi 2 _ (stable 1) 0))
      (IQ.integrate 2 _ (stable 1) (v * PQ.psi 2 _ (stable 1) 0)) := by
  rw [← B.psi]
  exact h.test _

end AxiomaticGW.GKM.GenusTwoClassSpecialization
