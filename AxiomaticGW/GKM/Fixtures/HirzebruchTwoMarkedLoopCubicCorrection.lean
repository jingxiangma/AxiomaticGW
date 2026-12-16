/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopCubicWeights
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorComparison

/-! # Restoring the raw cubic graph coefficients of the elliptic loop

The geometric Hodge numerator is linear, while the degree-zero Bernoulli
action on the normalization includes a quadratic graph expression. Its
pushforward is nonzero in the free graph frame. A certificate in the
original marked cubic rows lets us restore it after realization without
adding any new geometric assumption.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubicCorrection

open EquivariantCoefficients (Coefficient)
open GenusTwoClassicalCubicRows (columns rows cubicWitness boundaryWitness)
open RelationCertificate
open HirzebruchTwoWindow (wallWeight transverse)
open HirzebruchTwoMarkedLoopCubicWeights (coeff)
open StrataModule (basis)
open scoped TensorProduct

/-- Quadratic correction on the three-marked elliptic component after
closing the two branches, divided by the square of the diagonal coefficient.
The entries follow the original full-stable column order. -/
def residual : Coordinates 49 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1/2, -2, -1, 1, 1, 2, 1/2, 2, -3, 1, -1, -1/2, 1, 1, -2, -1, -1/2, -1/2, 2, 1,
    1/2, -3/2, -1/2, 3/2, 1, 1]

/-- Rational coordinates in the archived PPZ rows. -/
def witness : Certificate 45 := ⟨
  ![0, 0, 0, 0, 0, 0, 0, 0, 7/15, -7/15, -7/15, -119/75, 119/75, 7/15, 0,
    1/15, -1/15, 1/15, 17/75, -4/25, -1/15, -1/15, -119/360, -17/72, -413/1800,
    -59/360, 7/72, 5/72, 833/1800, 119/360, 0, 48/25, 4/5, 1/15, -11/75, 14/75,
    -8/25, 0, -8/25, 179/3600, 17/720, -17/105, 71/525, 2/21, 184/525]⟩

/-- The certificate is tied to all 49 specified graph coefficients. -/
theorem checked : check rows residual witness = true := by decide +kernel

/-- The two existing realization inputs jointly cover every archived row. -/
theorem covered : ∀ j, cubicWitness.weights j ≠ 0 ∨ boundaryWitness.weights j ≠ 0 := by
  decide +kernel

variable {X : SurfaceTarget} {C : StableCurveCohomology Coefficient}
    {F : CurveClassCohFT Coefficient (BlowupQuantumIdempotents.Index X → Coefficient)
      X.Curve X.effective C}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (G : PrimitiveCubicRealization.Geometry X F P I)

include G in
/-- Transfer any checked cubic relation through the existing coefficient
extension, using compatibility only on the marked cubic columns. -/
theorem transfer {Z : StrataRealization C 2 (Fin 1)}
    (hA : MarkedProjectorComparison.Compatible G Z) (v : Coordinates 49) (w : Certificate 45)
    (h : check rows v w = true) :
    ∑ j, (v j : Coefficient) • Z.map (basis (columns j)) = 0 := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  have hr := evaluation_eq_zero columns rows v w h G.single.Z.map (fun j ↦
    (covered j).elim (G.single.hZ.cubic j) (G.single.boundary j))
  have hv : G.single.L.lift (1 ⊗ₜ[ℚ] G.single.Z.map (interpret columns v)) = 0 := by
    rw [hr, TensorProduct.tmul_zero, map_zero]
  rw [← hv]
  simp only [interpret_apply, map_sum, map_smul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hq : v j • (1 : Coefficient) = (v j : Coefficient) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact map_ratCast _ (v j)
  rw [← TensorProduct.smul_tmul, hq]
  exact (MarkedClassicalWeights.lift_basis G.single.L G.single.Z Z hA (columns j)
    (MarkedCubicFrame.columns_codimension j).le _).symm

/-- Restore the raw Bernoulli contribution in slot 13. Slot 14 has a
trivalent rational center and therefore no quadratic Hodge correction. -/
def fullCoeff (r : Bool) (i : Fin 2) (j : Fin 49) : Coefficient :=
  let b := -(transverse (!r) / ((wallWeight r : Coefficient) * transverse r)) / 12
  coeff r i j + (if i = 0 then b ^ 2 else 0) * (residual j : Coefficient)

/-- The two realized loop layers have the full raw coefficients in the
original graph frame, before imposing the packet's scalar identities. -/
theorem cubic {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1))) (r : Bool) (i : Fin 2) :
    HirzebruchTwoMarkedBoundaryHigher.layers P G.elliptic.forget G.elliptic.sep G.elliptic.irr
        r 2 (i.natAdd 6) =
      ∑ j, fullCoeff r i j • (A 2 (Fin 1)).map (basis (columns j)) := by
  rw [HirzebruchTwoMarkedLoopCubicWeights.cubic L G.elliptic.curves]
  simp only [fullCoeff, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    transfer G hA residual witness checked, smul_zero, add_zero]

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoopCubicCorrection
