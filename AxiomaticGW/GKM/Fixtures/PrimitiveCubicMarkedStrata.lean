/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaWeight
public import AxiomaticGW.GKM.GiventalPrimitiveLegRealization

/-! # From the marked graph coefficient to classical projector classes

Only the normalized external coefficient is evaluated on a smaller
decorated stratum. Changing a vertex decoration can change the symmetry
group, so the unit contribution retains its original divisor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicMarkedStrata

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicGraphVariation (weight stratum realize)
open PrimitiveCubicOneMark (base kappa psi single_formula)
open PrimitiveCubicExpansion (motion)
open PrimitiveTaylorTranslation (offDiagonal)
open GiventalPrimitiveLegSum (power lower lowerStratum)
open TautologicalStratum (mk boundedStrata mem_boundedStrata)

variable (X : SurfaceTarget) (d : Fin (count X)) (i j : Index X)
    (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2) (hd : G.codimension ≤ 3)

local notation "α" => direction X d
local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "w" => algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹
local notation "Stratum" => TautologicalStratum 2 (Fin 1)

/-- Normalized coefficient of the ordinary Bernoulli graph on the projector. -/
def projector (x : Stratum) : Coefficient :=
  (B).stratumCoefficient x (fun _ ↦ Pi.single i 1)

/-- Pure Taylor entry on the restriction column in the requested basis. -/
def entry (n : ℕ) : Coefficient :=
  ∑ k, offDiagonal X α n i k * R k j

/-- Normalized sum with a distinguished vertex translation. The divisor comes
from the decorated target graph before removing the kappa factor. -/
def unitTerm (x : Stratum) : Coefficient :=
  Quotient.liftOn x (fun H ↦ if H.1.codimension ≤ 3 then
    algebraMap ℚ Coefficient (H.1.automorphismCount : ℚ)⁻¹ * kappa X d H.1 i else 0)
    fun H K h ↦ by
      obtain ⟨φ⟩ := h
      by_cases hH : H.1.codimension ≤ 3
      · simp only [← φ.codimension_eq, if_pos hH, φ.automorphismCount_eq,
          PrimitiveCubicKappaWeight.kappa_iso X d H.1 i hH φ]
      · simp only [← φ.codimension_eq, if_neg hH]

include hd in
theorem projector_mk :
    projector X i (mk G hg) = w * base X G i := by
  change (if G.codimension ≤ 3 then (B).coefficient G (fun _ ↦ Pi.single i 1) else 0) = _
  rw [if_pos hd, PrimitiveCubicProjectorWeight.coefficient X G i hd]

include hd in
theorem unitTerm_mk :
    unitTerm X d i (mk G hg) = w * kappa X d G i := by
  change (if G.codimension ≤ 3 then w * kappa X d G i else 0) = _
  rw [if_pos hd]

include hd in
/-- The marked insertion leaves the symmetry order unchanged. -/
theorem psi_mk :
    (∑ l ∈ Finset.range (power (mk G hg)), entry X d i j (l + 1) *
      projector X i (lowerStratum (mk G hg) (l + 1))) =
      w * psi X d G i j := by
  rw [GiventalPrimitiveLegSum.power_mk, psi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h := GiventalPrimitiveLegSum.addLegPsi_lower G (l + 1) (Finset.mem_range.mp hl)
  have hb := (lower G (l + 1)).addLegPsi_codimension (fun _ ↦ l + 1)
  rw [h] at hb
  have hm : (lower G (l + 1)).codimension ≤ 3 := by omega
  rw [GiventalPrimitiveLegSum.lowerStratum_mk, projector_mk X i (lower G (l + 1)) hg hm,
    GiventalPrimitiveLegSum.lower_automorphismCount G _ (Finset.mem_range.mp hl),
    mul_left_comm]
  rfl

/-- Resolve the one-color coordinate on every retained stratum into
its motion, flat-unit insertion and inverse marked leg. -/
theorem first (x : Stratum) (hx : x.codimension ≤ 3) :
    (stratum X d (fun _ ↦ j) x).1 =
      ∑ k, (motion X α ((R).col j) k * projector X k x +
        R k j * unitTerm X d k x -
        ∑ l ∈ Finset.range (power x), entry X d k j (l + 1) *
          projector X k (lowerStratum x (l + 1))) := by
  induction x using Quotient.inductionOn with
  | h H =>
    obtain ⟨H, hH⟩ := H
    change H.codimension ≤ 3 at hx
    have he : stratum X d (fun _ ↦ j) (mk H hH) = weight X d H (fun _ ↦ j) :=
      if_pos hx
    rw [show Quotient.mk _ ⟨H, hH⟩ = mk H hH from rfl, he]
    change algebraMap ℚ Coefficient (H.automorphismCount : ℚ)⁻¹ *
      (∑ k, PrimitiveCubicGraphVariation.single X d H (fun _ ↦ j) k) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [single_formula X d H k j hH hx, psi_mk X d k j H hH hx,
      projector_mk X k H hH hx, unitTerm_mk X d k H hH hx, mul_sub, mul_add,
      mul_left_comm _ (motion _ _ _ _), mul_left_comm _ (R k j)]

variable {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 1))
    (P : PsiClasses C) (h : StableArity 2 (Fin 1)) (hZ : Z.LegPsiCompatible P h)

/-- The part of the classical projector graph needed before multiplying
by an exterior cotangent power. -/
def classicalPart (n : ℕ) : C.H 2 (Fin 1) :=
  ∑ y ∈ boundedStrata (Fin 1) 2 n, projector X i y • Z.map (StrataModule.basis y)

/-- The class contributed by one kappa insertion, before the old state is applied. -/
def unitClass : C.H 2 (Fin 1) :=
  ∑ x ∈ boundedStrata (Fin 1) 2 3, unitTerm X d i x • Z.map (StrataModule.basis x)

/-- The marked leg acts by genuine cotangent multiplication. The classical
truncation drops by exactly the added power. -/
def markedClass : C.H 2 (Fin 1) :=
  ∑ l ∈ Finset.range 3, entry X d i j (l + 1) •
    (P.psi 2 (Fin 1) h 0 ^ (l + 1) * classicalPart X i Z (3 - (l + 1)))

include hZ in
/-- The first coordinate of the packet decomposition on the one-marked space.
Only compatibility with the external cotangent line is used. -/
theorem first_class :
    realize X d (fun _ ↦ j) Z Prod.fst =
      ∑ k, (motion X α ((R).col j) k • classicalPart X k Z 3 +
        R k j • unitClass X d k Z - markedClass X d k j Z P h) := by
  have hb : @boundedStrata (Fin 1) _ (Classical.decEq (Fin 1)) 2 3 =
      boundedStrata (Fin 1) 2 3 := by
    ext x
    rw [@mem_boundedStrata (Fin 1) _ (Classical.decEq (Fin 1)), mem_boundedStrata]
  rw [realize, hb]
  let F := fun (x : Stratum) (k : Index X) ↦
    (motion X α ((R).col j) k * projector X k x + R k j * unitTerm X d k x -
      ∑ l ∈ Finset.range (power x), entry X d k j (l + 1) *
        projector X k (lowerStratum x (l + 1))) • Z.map (StrataModule.basis x)
  trans ∑ x ∈ boundedStrata (Fin 1) 2 3, ∑ k, F x k
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [first X d j x ((mem_boundedStrata _ _ _ _).mp hx), Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := GiventalPrimitiveLegRealization.sum 3 2 Z P h hZ
    (projector X k) (entry X d k j)
  change _ = _ + _ - (∑ l ∈ Finset.range 3, entry X d k j (l + 1) •
    (P.psi 2 (Fin 1) h 0 ^ (l + 1) * classicalPart X k Z (3 - (l + 1))))
  unfold classicalPart unitClass
  rw [← hp]
  simp only [F, sub_smul, add_smul, mul_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.smul_sum]

end AxiomaticGW.GKM.PrimitiveCubicMarkedStrata
