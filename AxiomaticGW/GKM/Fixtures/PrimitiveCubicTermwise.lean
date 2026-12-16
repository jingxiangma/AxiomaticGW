/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgePairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCarriedPairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicForgottenPairing
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPieces
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicRealization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMomentReplay

/-! # Matching individual fixed loci with the native first-moment archive

Compare the cotangent pairing of each stabilized source with its own
nonzero rational function. Both the choice of marked end and the genus
at that end are retained through this comparison. Restrict the state
only after the unweighted comparison, so a zero restriction cannot hide
an error at an incident wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicTermwise

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (stable)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCalibrationEdges (Active)
open PrimitiveCubicWall (point)
open PrimitiveCubicLocalization (locus ratio)
open PrimitiveCubicPieces (source signed characters term decomposition)
open PrimitiveCubicMomentReplay (fraction slot term_eq term_ne)
open PrimitiveCubicRealization (Geometry)

variable {X : SurfaceTarget} {C : StableCurveCohomology Coefficient}
    {F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (G : Geometry X F P I) (d : Direction X)

local notation "U" => G.elliptic.forget
local notation "S" => G.elliptic.sep
local notation "p" => P.psi 2 (Fin 1) (stable 1) 0

/-- The three source ratios in order of the genus at the marked end. -/
theorem source_pairing (t : Fin 3) (h : Active X d t) (b : Bool) (g : Fin 3) :
    I.integrate 2 _ (stable 1) (p *
      source X F P I U S (point X t b) (point X t (!b)) (signed X t b) g) = ratio g := by
  obtain ⟨hi, hj⟩ := characters X d t h b
  have hg : g = 0 ∨ g = 1 ∨ g = 2 := by omega
  rcases hg with rfl | rfl | rfl <;>
    simp only [source, ratio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_smul_comm, map_smul, smul_eq_mul]
  · exact PrimitiveCubicCarriedPairing.pairing X F P I G.moments _ (-signed X t b)
      (by rw [Units.val_neg]; exact hj)
  · exact PrimitiveCubicBridgePairing.pairing X F P I S G.moments _ _ _ hi hj
  · exact PrimitiveCubicForgottenPairing.pairing X F P I U S G.moments G.elliptic.irr
      G.elliptic.curves.K G.elliptic.curves.hK _ _ hi (G.projector.pullback _) G.dilaton

/-- Compare each complete fixed locus to its exact signed archive slot. -/
theorem pairing (t : Fin 3) (h : Active X d t) (b : Bool) (g : Fin 3) :
    I.integrate 2 _ (stable 1) (p * term X d F P I U S t h b g) =
      fraction (slot X t b g) := by
  rw [term, mul_smul_comm, map_smul, smul_eq_mul, source_pairing G d t h,
    PrimitiveCubicClassComparison.deformationFactor_eq, term_eq X d t h, locus]

/-- The indicated state uses exactly these classes. Each unweighted integral
agrees with a nonzero entry before multiplication by the restriction. -/
theorem resolution (a : Index X → Coefficient) :
    G.localized d a =
      (∑ t, if h : Active X d t then
        ∑ b, ∑ g, ((request X).restrictions *ᵥ a) (point X t b) • term X d F P I U S t h b g
      else 0) ∧
    ∀ (t : Fin 3) (h : Active X d t) (b : Bool) (g : Fin 3),
      I.integrate 2 _ (stable 1) (p * term X d F P I U S t h b g) =
        fraction (slot X t b g) ∧ fraction (slot X t b g) ≠ 0 :=
  ⟨decomposition X d F P I U S _, fun t h b g ↦
    ⟨pairing G d t h b g, term_ne X d t h b g⟩⟩

/-- The comparison after summing follows by linearity, without an evaluation
of either total or any cancellation between genus assignments. -/
theorem integrated (a : Index X → Coefficient) :
    I.integrate 2 _ (stable 1) (p * G.localized d a) =
      PrimitiveCubicLocalization.value X d ((request X).restrictions *ᵥ a) := by
  rw [(resolution G d a).1, PrimitiveCubicLocalization.value, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : Active X d t
  · simp only [dif_pos h, if_pos h, Finset.mul_sum, map_sum, mul_smul_comm, map_smul,
      smul_eq_mul, pairing G d t h, term_eq X d t h]
  rw [dif_neg h, if_neg h, mul_zero, map_zero]

end AxiomaticGW.GKM.PrimitiveCubicTermwise
