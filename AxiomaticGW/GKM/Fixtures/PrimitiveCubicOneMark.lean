/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassicalLeg
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGraphVariation
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicExpansion
public import AxiomaticGW.GKM.GiventalPrimitiveKappa
public import AxiomaticGW.GKM.GiventalPrimitiveLegSum

/-! # One marked input in the primitive genus-two graph

The diagonal metric correction combines with the moving column to give
the motion in the infinitesimal action. The other two terms remove a
single kappa index or a positive power at the marked leg before evaluating
the remaining classical graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicOneMark

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicGraphVariation (single translated marked)
open PrimitiveCubicVertexVariation (row)
open PrimitiveCubicExpansion (motion motion_eq)
open PrimitiveTaylorTranslation (offDiagonal)
open GenusTwoClassicalCubic (leg cubicLog)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GiventalPrimitiveMetric (response insertOne)

variable (X : SurfaceTarget) (d : Fin (count X)) (G : DecoratedStableGraph (Fin 1))
    (i j : Index X)

local notation "α" => direction X d
local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "c" => leg (bernoulliOne X i) (cubicLog X i)
local notation "p" => G.legPsiPower 0
local notation "V" => fun v ↦
  GiventalGraphAction.Factors.vertex B i (G.graph.genus v) (G.kappaPower v)
local notation "E" => fun e ↦
  GiventalGraphAction.Factors.edge B (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1) i i
local notation "T" => fun v ↦ translated X d i (G.graph.genus v) (G.kappaPower v)

/-- The raw classical graph at a fixed projector, without the symmetry divisor. -/
def base : Coefficient :=
  (B).colored G (fun _ ↦ i) (fun _ ↦ Pi.single i 1)

/-- The distinguished kappa insertion, with one term for each supported index. -/
def kappa : Coefficient :=
  ∑ v, ∑ r ∈ (G.kappaPower v).support, row X d i r *
    base X (GiventalPrimitiveKappa.lower G v r) i

/-- The pure inverse leg has one strictly positive cotangent power. -/
def psi : Coefficient :=
  ∑ l ∈ Finset.range p, (∑ k, offDiagonal X α (l + 1) i k * R k j) *
    base X (GiventalPrimitiveLegSum.lower G (l + 1)) i

private theorem base_eq (hp : p ≤ 3) :
    base X G i = (∏ v, V v) * c p * (∏ e, E e) := by
  rw [base, GiventalGraphAction.Factors.colored, Fin.prod_univ_one,
    PrimitiveCubicClassicalLeg.leg_eq X _ hp, Pi.single_eq_same, mul_one]

private theorem kappa_eq (hp : p ≤ 3) :
    kappa X d G i = insertOne V T * c p * ∏ e, E e := by
  have h := GiventalPrimitiveKappa.colored G B i (fun _ ↦ Pi.single i 1)
    (fun r ↦ row X d i r)
  rw [Fin.prod_univ_one, PrimitiveCubicClassicalLeg.leg_eq X _ hp, Pi.single_eq_same, mul_one] at h
  exact h.symm

private theorem psi_eq (hp : p ≤ 3) :
    psi X d G i j = (∏ v, V v) * (∑ l ∈ Finset.range p,
      c (p - (l + 1)) * ∑ k, offDiagonal X α (l + 1) i k * R k j) * ∏ e, E e := by
  rw [psi, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [base_eq X _ i ((Nat.sub_le _ _).trans hp)]
  rw [← mul_assoc, mul_left_comm, mul_comm (∑ k, offDiagonal X α (l + 1) i k * R k j)]
  rfl

private theorem sole (f u : Fin 1 → Coefficient) : insertOne f u = u 0 := by
  rw [insertOne, Fin.sum_univ_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
    Finset.prod_empty, mul_one]

/-- The three summands coincide with the motion, positive unit insertion and
negative marked insertion at the level of decorated graphs. -/
theorem single_formula (hg : G.graph.totalGenus = 2) (hd : G.codimension ≤ 3) :
    single X d G (fun _ ↦ j) i =
      motion X α ((R).col j) i * base X G i +
      R i j * kappa X d G i - psi X d G i j := by
  have hp := ((GiventalGraphAction.jet_bounds G).2.1 0).trans hd
  unfold PrimitiveCubicGraphVariation.single GiventalPrimitiveMetric.response
  rw [hg, sole, Fin.prod_univ_one, PrimitiveCubicClassicalLeg.leg_eq X _ hp,
    motion_eq, base_eq X G i hp, kappa_eq X d G i hp, psi_eq X d G i j hp, marked, col_apply]
  ring

end AxiomaticGW.GKM.PrimitiveCubicOneMark
