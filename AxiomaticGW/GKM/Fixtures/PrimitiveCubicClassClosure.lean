/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedProjectorComparison
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticClassical
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticComparison

/-! # The one-marked primitive class through codimension three

On the four-dimensional target the only untested summand is the top
degree. The graph comparison uses the classical projector at curve zero
and the source curve geometry. Identification of the stabilized fixed
loci with a positive-curve virtual class is a separate input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicClassClosure

open EquivariantCoefficients
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicEllipticClassical (marked unmarked)
open PrimitiveCubicMarkedReduction (elliptic)
open PrimitiveCubicActionRows (nodes)
open PrimitiveCubicAction (vertex)
open GenusTwoLocalizationClass (stable)
open GiventalKappaRealization (Laws)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hv : ∀ i : Index X, vertex X F i (stable 1) =
      PrimitiveCubicMarkedPrecision.full X i (A 2 (Fin 1)))

local notation "α" => direction X d
local notation "Z" => A 2 (Fin 1)
local notation "v" => Pi.single j (1 : Coefficient)
local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4
local notation "packet" =>
  GiventalNovikovFrame.Certified.surfaceClass (frame X) (certified_three X)
    (curve X d) (curve_mem X d) 2 Z (fun _ ↦ Pi.single j 1)

include L detect

/-- The two elliptic projector comparisons follow from the tangent Hodge
classes and top-degree detection on the two-point elliptic space. -/
theorem elliptic_through_three :
    elliptic X d j Z - nodes X d F P I G.elliptic.sep j ∈ top := by
  apply PrimitiveCubicEllipticComparison.through_three X d j F P I G A L
  · intro i
    exact (G.elliptic.marked i).trans
      (marked X L G.elliptic.curves G.elliptic.chern G.elliptic.hodge detect i).symm
  · intro k
    exact (G.elliptic.unmarked k).trans
      (unmarked X L G.elliptic.curves G.elliptic.chern G.elliptic.hodge k).symm

/-- Agreement of the curve-zero projectors modulo the top degree suffices
for the primitive graph comparison. -/
theorem through_three_of_top
    (htop : ∀ i : Index X, vertex X F i (stable 1) -
      PrimitiveCubicMarkedPrecision.full X i Z ∈ top) :
    packet - G.localized α v ∈ top := by
  have h := PrimitiveCubicMarkedResidual.difference_of_top X d j F P I G Z
    (L.leg 2 _ (stable 1)) htop
  rw [PrimitiveCubicKappaComparison.residual_eq X d j P I A F G L] at h
  simpa only [sub_add_cancel] using (top).add_mem h
    (elliptic_through_three X d j F P I G A L detect)

/-- Class equality using only compatibility with rational strata for the
curve-zero projector comparison. No positive virtual class enters. -/
theorem truncated_of_strata (hA : MarkedProjectorComparison.Compatible G Z) :
    (top).mkQ packet = (top).mkQ (G.localized α v) :=
  (Submodule.Quotient.eq _).mpr (through_three_of_top X d j F P I G A L detect
    (MarkedProjectorComparison.through_three G L hA))

include hv in
/-- The primitive graph action agrees with the stabilized fixed loci
modulo degree four. No positive-curve comparison is an input here. -/
theorem through_three : packet - G.localized α v ∈ top :=
  through_three_of_top X d j F P I G A L detect
    (fun i ↦ by rw [hv i, sub_self]; exact (top).zero_mem)

include hv in
/-- Equality in the quotient by the top degree, before pairing with any test class. -/
theorem truncated :
    (top).mkQ packet = (top).mkQ (G.localized α v) :=
  (Submodule.Quotient.eq _).mpr (through_three X d j F P I G A L detect hv)

variable (htop : ∀ i : Index X, vertex X F i (stable 1) -
  PrimitiveCubicMarkedPrecision.full X i (A 2 (Fin 1)) ∈ (C.H 2 (Fin 1)).degree 4)

include htop

/-- Once virtual localization identifies the geometric pushforward with
the same fixed loci through degree three, the packet computes this truncation. -/
theorem virtual_class
    (hlocal : F.omega 2 (Fin 1) (stable 1) (curve X d) (fun _ ↦ v) - G.localized α v ∈ top) :
    F.omega 2 (Fin 1) (stable 1) (curve X d) (fun _ ↦ v) - packet ∈ top := by
  simpa only [sub_sub_sub_cancel_right] using (top).sub_mem hlocal
    (through_three_of_top X d j F P I G A L detect htop)

/-- For one cotangent power the positive tail leaves a vanishing
curve-zero primary. The answer is independent of the supplied tail column.
Here the packet replaces the ancestor by the class comparison above. -/
theorem reduction
    (hlocal : F.omega 2 (Fin 1) (stable 1) (curve X d) (fun _ ↦ v) - G.localized α v ∈ top)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient)) :
    PrimitiveCubicGeometry.descendant X α F P I cal v =
      I.integrate 2 _ (stable 1) (packet * P.psi 2 _ (stable 1) 0) := by
  have he := GenusTwoPrimitiveFirst.descendant_eq_integral X α F P I cal v
    G.single.Z G.single.hZ G.single.L (G.single.degreeZero _)
  refine he.trans ?_
  have ht := virtual_class X d j F P I G A L detect htop hlocal
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  exact (congrArg (I.integrate 2 _ (stable 1)) (C.eq_zero_of_dimension_lt _ _ (stable 1) _ _
    (SetLike.mul_mem_graded ht (P.psi_degree 2 _ (stable 1) 0)) (by decide))).trans
    (map_zero _)

end AxiomaticGW.GKM.PrimitiveCubicClassClosure
