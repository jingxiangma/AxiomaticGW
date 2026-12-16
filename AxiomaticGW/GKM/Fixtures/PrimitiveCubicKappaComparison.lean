/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicMarkedResidual
public import AxiomaticGW.GKM.GiventalKappaRealization
public import AxiomaticGW.GKM.GiventalKappaTransfer

/-! # The unit translation of the submitted primitive packet

Reindex the graph coefficient by the classical graph before adding a kappa
decoration. The contribution on this graph uses its own symmetry divisor.
Realizing the insertion yields the truncated forgetful term exactly.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicKappaComparison

open EquivariantCoefficients
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GiventalPrimitiveKappa (lower)
open GiventalKappaTransfer (index removal orders reindex)
open GiventalKappaRealization (Laws insertion insertion_mk insertion_eq)
open TautologicalStratum (mk boundedStrata mem_boundedStrata)
open PrimitiveCubicMarkedStrata (unitTerm projector unitClass classicalPart)
open PrimitiveCubicOneMark (base)
open PrimitiveCubicVertexVariation (row)
open PrimitiveCubicKappaSource (truncated)

variable (X : SurfaceTarget) (d : Fin (count X)) (i j : Index X)
    {C : StableCurveCohomology Coefficient}

local notation "Stratum" => TautologicalStratum 2 (Fin 1)

private def raw (x : Stratum) : Coefficient := base X (Quotient.out x).1 i

private theorem raw_mk (G : DecoratedStableGraph (Fin 1))
    (hg : G.graph.totalGenus = 2) (hd : G.codimension ≤ 3) :
    raw X i (mk G hg) = base X G i := by
  obtain ⟨φ⟩ : Nonempty (G.Iso (Quotient.out (mk G hg)).1) :=
    Quotient.exact (Quotient.out_eq (mk G hg)).symm
  exact (PrimitiveCubicProjectorWeight.base_iso X G i hd φ).symm

private theorem by_order (x : Stratum) (hx : x.codimension ≤ 3) :
    unitTerm X d i x =
      ∑ m : Fin 3, row X d i (m.val + 1) *
        (algebraMap ℚ Coefficient ((Quotient.out x).1.automorphismCount : ℚ)⁻¹ *
          removal (index m) (raw X i) x) := by
  let G := Quotient.out x
  have he : mk G.1 G.2 = x := Quotient.out_eq x
  have hd : G.1.codimension ≤ 3 := (congrArg TautologicalStratum.codimension he).trans_le hx
  have hu := PrimitiveCubicMarkedStrata.unitTerm_mk X d i G.1 G.2 hd
  rw [he] at hu
  rw [hu, PrimitiveCubicOneMark.kappa]
  simp only [mul_left_comm (row X d i _), ← Finset.mul_sum]
  rw [← orders x hx (row X d i) (raw X i)]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_)
  have hb := GiventalPrimitiveKappa.codimension G.1 v r hr
  rw [raw_mk X i (lower G.1 v r) G.2 (by omega)]

/-- The translation on the original graph sum equals the weighted vertex
insertion on the classical projector. This stage needs no geometric laws. -/
theorem transferred (Z : StrataRealization C 2 (Fin 1)) :
    unitClass X d i Z =
      ∑ m : Fin 3, row X d i (m.val + 1) •
        ∑ y ∈ boundedStrata (Fin 1) 2 (3 - (m.val + 1)),
          projector X i y • insertion Z (index m) y := by
  let z := fun x : Stratum ↦ Z.map (StrataModule.basis x)
  trans ∑ x ∈ boundedStrata (Fin 1) 2 3, ∑ m : Fin 3, row X d i (m.val + 1) •
    ((algebraMap ℚ Coefficient ((Quotient.out x).1.automorphismCount : ℚ)⁻¹ *
      removal (index m) (raw X i) x) • z x)
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [by_order X d i x ((mem_boundedStrata _ _ _ _).mp hx), Finset.sum_smul]
    exact Finset.sum_congr rfl fun m _ ↦ mul_smul ..
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.smul_sum, reindex 3 (index m) m.isLt (raw X i) z]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun y hy ↦ ?_)
  let H := Quotient.out y
  have he : mk H.1 H.2 = y := Quotient.out_eq y
  have hd : H.1.codimension ≤ 3 := (congrArg TautologicalStratum.codimension he).trans_le
    (((mem_boundedStrata _ _ _ _).mp hy).trans (Nat.sub_le ..))
  have hp := PrimitiveCubicMarkedStrata.projector_mk X i H.1 H.2 hd
  have hi := insertion_mk (index m) Z H.1 H.2
  rw [he] at hp hi
  rw [hp, hi]
  rfl

variable (P : PsiClasses C) (I : StableCurveIntegration C)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)

local notation "Z" => A 2 (Fin 1)

/-- Multiplication by the geometric kappa class gives the same truncation
as summing the actual graph coefficient through codimension three. -/
theorem unit_eq (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (L : Laws A U S N P) :
    unitClass X d i Z = truncated X d P I U i Z := by
  rw [transferred, truncated]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg (_ • ·) ?_
  rw [classicalPart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [insertion_eq L (index m) (stable 1), mul_smul_comm]
  rfl

variable (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (L : Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)

include L in
/-- Under the universal-curve and gluing laws, the forgetful residual vanishes
exactly. Only the separating pushforward remains to be compared. -/
theorem residual_eq :
    PrimitiveCubicMarkedResidual.residual X d j F P I G Z =
      PrimitiveCubicMarkedReduction.elliptic X d j Z -
        PrimitiveCubicActionRows.nodes X d F P I G.elliptic.sep j := by
  simp only [PrimitiveCubicMarkedResidual.residual, unit_eq X d _ P I A _ _ _ L,
    sub_self, smul_zero, Finset.sum_const_zero, zero_add]

include L in
/-- With the degree-zero projector identification, localization of the
normalized packet through order three is equivalent to the elliptic comparison.
No equality at positive curve class is assumed. -/
theorem localization_iff
    (hv : ∀ i : Index X, PrimitiveCubicAction.vertex X F i (stable 1) =
      PrimitiveCubicMarkedPrecision.full X i (A 2 (Fin 1))) :
    (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) 2 Z
      (fun _ ↦ Pi.single j 1) - G.localized (direction X d) (Pi.single j 1) ∈
        (C.H 2 (Fin 1)).degree 4 ↔
      PrimitiveCubicMarkedReduction.elliptic X d j Z -
        PrimitiveCubicActionRows.nodes X d F P I G.elliptic.sep j ∈ (C.H 2 (Fin 1)).degree 4 := by
  rw [PrimitiveCubicMarkedResidual.localization_iff X d j F P I G Z (L.leg 2 _ (stable 1)) hv,
    residual_eq X d j P I A F G L]

end AxiomaticGW.GKM.PrimitiveCubicKappaComparison
