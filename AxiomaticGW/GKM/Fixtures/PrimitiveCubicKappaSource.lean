/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicActionRows
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedPrecision

/-! # The forgotten marking as a kappa insertion

The extra projector is pulled back from the one-marked vertex. Projection
then replaces its cotangent power by the corresponding logarithmic kappa
class. Its degree controls the truncation of the classical graph sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicKappaSource

open EquivariantCoefficients
open PrimitiveNovikovWindow (count)
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open PrimitiveCubicAction (vertex)
open PrimitiveCubicActionRows (forgotten)
open PrimitiveCubicVertexVariation (row)
open PrimitiveCubicMarkedStrata (classicalPart)
open PrimitiveCubicMarkedPrecision (full multiply_of_top)

variable (X : SurfaceTarget) (d : Fin (count X))
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C) (U : ForgetfulPushforward C I)
    (i : Index X) (Z : StrataRealization C 2 (Fin 1))

local notation "κ" => P.kappa U 2 (Fin 1) (stable 1)

/-- A positive kappa insertion leaves only the complementary classical
orders through codimension three. -/
def truncated : C.H 2 (Fin 1) :=
  ∑ m : Fin 3, row X d i (m.val + 1) •
    (κ (m.val + 1) * classicalPart X i Z (3 - (m.val + 1)))

variable (hp : vertex X F i (stable 1).option =
    C.forget 2 (Fin 1) (stable 1) (vertex X F i (stable 1)))

include hp in
/-- Forgetting a cotangent power of order m + 2 gives the kappa class
of index m + 1 multiplying the original projector. -/
theorem forgotten_eq :
    forgotten X d F P I U i =
      ∑ m : Fin 3, row X d i (m.val + 1) • (κ (m.val + 1) * vertex X F i (stable 1)) := by
  unfold forgotten
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PrimitiveCubicForget.translation, hp, mul_comm, U.projection_formula,
    mul_comm (vertex X F i (stable 1))]
  rfl

include hp in
/-- Replacing the full projector by the bounded classical sum can only
affect codimension four on the one-marked genus-two space. -/
theorem through_three_of_top
    (hv : vertex X F i (stable 1) - full X i Z ∈ (C.H 2 (Fin 1)).degree 4) :
    forgotten X d F P I U i - truncated X d P I U i Z ∈ (C.H 2 (Fin 1)).degree 4 := by
  rw [forgotten_eq X d F P I U i hp, truncated, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (multiply_of_top X i Z hv m.val m.isLt _
    (P.kappa_degree U 2 _ (stable 1) (m.val + 1)))

include hp in
/-- In particular the full projector identification suffices. -/
theorem through_three (hv : vertex X F i (stable 1) = full X i Z) :
    forgotten X d F P I U i - truncated X d P I U i Z ∈ (C.H 2 (Fin 1)).degree 4 :=
  through_three_of_top X d F P I U i Z hp (by rw [hv, sub_self]; exact Submodule.zero_mem _)

end AxiomaticGW.GKM.PrimitiveCubicKappaSource
