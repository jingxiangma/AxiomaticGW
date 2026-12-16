/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaSource
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicRealization

/-! # What remains of the primitive graph comparison

At a marked surface input, compare the actual cubic packet with the
stabilized localization class. Under an explicit identification of the
full classical projector, only two differences of pushforwards remain
modulo degree four. This calculation makes no vanishing claim for them.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMarkedResidual

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open PrimitiveCubicRealization (Geometry)
open PrimitiveCubicGraphVariation (realize)
open PrimitiveCubicAction (vertex)
open PrimitiveCubicExpansion (motion)
open PrimitiveCubicActionRows (forgotten carried nodes)
open PrimitiveCubicMarkedStrata (classicalPart unitClass markedClass entry)
open PrimitiveCubicMarkedReduction (elliptic)
open PrimitiveCubicMarkedPrecision (full unshifted multiply_of_top)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C) (G : Geometry X F P I)
    (Z : StrataRealization C 2 (Fin 1))

local notation "α" => direction X d
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "s₁" => stable 1
local notation "U" => G.elliptic.forget
local notation "S" => G.elliptic.sep
local notation "V" => vertex X F
local notation "A" => fun _ : Fin 1 ↦ j

variable (hZ : Z.LegPsiCompatible P (stable 1))
    (hv : ∀ i : Index X, vertex X F i (stable 1) = full X i Z)
    (htop : ∀ i : Index X, vertex X F i (stable 1) - full X i Z ∈ (C.H 2 (Fin 1)).degree 4)

include htop in
/-- Only the classical projector through degree three enters a marked leg. -/
theorem carried_of_top (i : Index X) :
    carried X d F P i j - markedClass X d i j Z P s₁ ∈ top := by
  rw [carried, markedClass, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  rw [← smul_sub]
  refine Submodule.smul_mem _ _ (multiply_of_top X i Z (htop i) l (Finset.mem_range.mp hl) _ ?_)
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (l + 1)
    (P.psi_degree 2 _ s₁ 0)

include hv in
/-- Specialization to a full identification of the classical projector. -/
theorem carried_eq (i : Index X) :
    carried X d F P i j - markedClass X d i j Z P s₁ ∈ top :=
  carried_of_top X d j F P Z (fun k ↦ by rw [hv k, sub_self]; exact (top).zero_mem) i

/-- The outstanding geometric comparison. The first difference concerns
the pushforward of a forgotten mark. The second compares elliptic cut
orbits with the separating pushforward. -/
def residual : C.H 2 (Fin 1) :=
  (∑ i, R i j • (unitClass X d i Z - PrimitiveCubicKappaSource.truncated X d P I U i Z)) +
    (elliptic X d j Z - nodes X d F P I S j)

include htop in
private theorem row (i : Index X) :
    (motion X α ((R).col j) i • classicalPart X i Z 3 +
      R i j • unitClass X d i Z - markedClass X d i j Z P s₁) -
    (motion X α ((R).col j) i • V i s₁ +
      R i j • forgotten X d F P I U i - carried X d F P i j) -
    R i j • (unitClass X d i Z - PrimitiveCubicKappaSource.truncated X d P I U i Z) ∈ top := by
  have hm : V i s₁ - classicalPart X i Z 3 ∈ top := by
    simpa only [sub_add_sub_cancel] using (top).add_mem (htop i) (unshifted X i Z)
  have ht := PrimitiveCubicKappaSource.through_three_of_top X d F P I U i Z
    (G.projector.pullback i) (htop i)
  have hc := carried_of_top X d j F P Z htop i
  have he := (top).sub_mem ((top).sub_mem hc ((top).smul_mem (motion X α ((R).col j) i) hm))
    ((top).smul_mem (R i j) ht)
  simp only [smul_sub] at he ⊢
  convert he using 1
  abel

include hZ htop in
/-- For the actual packet coefficient, motion and the marked leg leave no
untested terms below the top degree. This uses the degree-zero identification
and the curve geometry, with no assumption on a positive virtual class. -/
theorem difference_of_top :
    (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) 2 Z
      (fun _ ↦ Pi.single j 1) - G.localized α (Pi.single j 1) -
      residual X d j F P I G Z ∈ top := by
  have hc := G.comparison α (Pi.single j 1)
  rw [Matrix.mulVec_single_one, PrimitiveCubicActionRows.decomposition] at hc
  rw [PrimitiveCubicGraphVariation.decomposition X d A Z,
    PrimitiveCubicMarkedReduction.reduction X d j Z P s₁ hZ, residual]
  rw [sub_right_comm]
  apply (Submodule.add_mem_iff_left _ hc).mp
  rw [sub_add_sub_cancel, sub_right_comm, add_sub_add_comm,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ ↦ row X d j F P I G Z htop i

include hZ hv in
/-- The difference formula for a full curve-zero projector identification. -/
theorem difference :
    (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) 2 Z
      (fun _ ↦ Pi.single j 1) - G.localized α (Pi.single j 1) -
      residual X d j F P I G Z ∈ top :=
  difference_of_top X d j F P I G Z hZ (fun i ↦ by rw [hv i, sub_self]; exact (top).zero_mem)

include hZ hv in
/-- Necessary and sufficient comparison for the primitive graph action under
the named constant-map and stable-curve hypotheses. Cancellation between
the two residual contributions is allowed. -/
theorem localization_iff :
    (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) 2 Z
      (fun _ ↦ Pi.single j 1) - G.localized α (Pi.single j 1) ∈ top ↔
      residual X d j F P I G Z ∈ top := by
  have he := difference X d j F P I G Z hZ hv
  constructor
  · intro h
    simpa only [sub_sub_cancel] using (top).sub_mem h he
  · intro h
    simpa only [sub_add_cancel] using (top).add_mem he h

end AxiomaticGW.GKM.PrimitiveCubicMarkedResidual
