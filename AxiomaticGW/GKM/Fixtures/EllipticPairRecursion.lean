/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairStep
public import AxiomaticGW.GKM.Fixtures.EllipticPairContraction
public import AxiomaticGW.GKM.Fixtures.EllipticPairCalibration

/-! # Marked descendant increments for the full primitive fan

Contract the four placements at each elliptic endpoint with the primitive
two-point calibration. This computes the correction in cohomology on the
two-marked elliptic moduli space, before integration or specialization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open HodgeCohFT (HodgeChernPolynomial)
open PrimitiveEllipticAllPowers (column)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (d : Direction X) (j l : Index X) (a b : ℕ)

open EllipticPairFan EllipticPairCalibration SemisimpleCalibration PrimitiveCalibrationEdges
open GiventalEllipticTwoFrame (handleStable)

/-- Contributions of the four labelled placements for a fixed wall and
choice of elliptic endpoint, in the native order. -/
def oriented (z : Fin 3 × Bool) : C.H 1 (Fin 2) :=
  let p := elliptic X (z.1, z.2, false, false)
  let q := opposite X (z.1, z.2, false, false)
  let v := (request X).restrictions
  let w := Units.mk0 _ (weight_ne X d j l 0 0 (z.1, z.2, false, false))
  let x := projector X H p handleStable * (P.monomial 1 _ handleStable (fun _ ↦ 0) *
    StableBridgeLocalization.flag P handleStable none w)
  wallSum U F P (projector X H p stable) x w ((presentation X).weights d z.1 * tangent X z.1)
    (v p j) (v q j) (v p l) (v q l) a b

/-- Group the complete fan into oriented walls before any linear tests. -/
theorem regroup :
    classValue X U F P H d j l a b =
      ((orientations X d).map (oriented X U F P H d j l a b)).sum := by
  rw [classValue, addresses_eq]
  induction orientations X d with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      oriented, wallSum, EllipticPairForget.retained, forget_projector, vertex, source, map_smul]
    rfl

private theorem sum_sub {M : Type*} [CommRing M] {ι : Type*}
    (zs : List ι) (f g : ι → M) (p : M) :
    (zs.map f).sum - (zs.map g).sum * p = (zs.map fun z ↦ f z - g z * p).sum := by
  induction zs with
  | nil => rw [List.map_nil, List.map_nil, List.map_nil, List.sum_nil, zero_mul, sub_zero]
  | cons z zs ih => simp only [List.map_cons, List.sum_cons, add_mul, add_sub_add_comm, ih]


/-- The first cotangent correction inserts a raised two-point column into
the first input of the degree-zero Hodge theory. -/
def firstTail (k : ℕ) : C.H 1 (Fin 2) :=
  (SurfaceHodgeCohFT.theory X H).omega 1 (Fin 2) stable
    ![(request X).restrictions *ᵥ column X d k j, (request X).restrictions.col l]

/-- The second cotangent correction uses the same calibration in the second input. -/
def secondTail (k : ℕ) : C.H 1 (Fin 2) :=
  (SurfaceHodgeCohFT.theory X H).omega 1 (Fin 2) stable
    ![(request X).restrictions.col j, (request X).restrictions *ᵥ column X d k l]

include L in
theorem step_first :
    classValue X U F P H d j l (a+1) b -
      classValue X U F P H d j l a b * P.psi 1 _ stable 0 =
    firstTail X H d j l a * P.monomial 1 _ stable ![0,b] := by
  rw [regroup, regroup, sum_sub, firstTail, ← contract_first,
    ← module_contraction X d j a ((request X).restrictions.col l)
      (fun i ↦ projector X H i stable * P.monomial 1 _ stable ![0,b])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  unfold oriented
  rw [wall_first U F N P L]
  rfl

include L in
theorem step_second :
    classValue X U F P H d j l a (b+1) -
      classValue X U F P H d j l a b * P.psi 1 _ stable 1 =
    secondTail X H d j l b * P.monomial 1 _ stable ![a,0] := by
  rw [regroup, regroup, sum_sub, secondTail, ← contract_second,
    ← module_contraction X d l b ((request X).restrictions.col j)
      (fun i ↦ projector X H i stable * P.monomial 1 _ stable ![a,0])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  unfold oriented
  rw [wall_second U F N P L]
  rfl

end AxiomaticGW.GKM.EllipticPairHodge
