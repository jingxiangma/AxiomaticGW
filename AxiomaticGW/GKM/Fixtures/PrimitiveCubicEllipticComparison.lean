/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticExpansion
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticFormula
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticPush

/-! # The elliptic part of the primitive class comparison

The graph sum and the ordered normalized node action use the same
fixed-point projectors and the same two attaching lines. Weight the
marked side by the old restriction column and raise the second index
by its Euler weight. All statements precede integration.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticComparison

open EquivariantCoefficients EquivariantCalibrationReplay
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicEllipticFormula (projector)
open PrimitiveCubicEllipticExpansion (term)
open PrimitiveCubicEllipticPowers (lower)
open PrimitiveCubicEllipticOrbits (sources mem_sources)
open PrimitiveCubicMarkedReduction (elliptic)
open GiventalNodeLeg (power)
open GiventalGraphAction (graphClass)
open ClassicalBernoulliLoop (certifiedJet)
open TautologicalStratum (boundedStrata mem_boundedStrata)
open PrimitiveTaylorTranslation (offDiagonal)
open LoopSeparatingGysin (markedStable unmarkedStable)
open PrimitiveCubicAction (vertex)
open PrimitiveCubicActionRows (nodes)
open GenusTwoLocalizationClass (stable)
open StrataModule (basis)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)

local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "M" => A 1 (Option (Fin 1))
local notation "B" => A 1 (Option (Fin 0))
local notation "Z" => A 2 (Fin 1)
local notation "S" => G.elliptic.sep
local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4

private def taylor (i k : Index X) (n : ℕ) : Coefficient :=
  offDiagonal X (direction X d) n i k * (R i j * (request X).euler k)

private theorem fixed (i : Index X) {V : Type} [Fintype V] [DecidableEq V]
    (Y : StrataRealization C 1 (Option V)) :
    (∑ x ∈ boundedStrata (Option V) 1 3, projector X i x • Y.map (basis x)) =
      graphClass (certifiedJet X 3) 1 Y (fun _ ↦ Pi.single i 1) := by
  unfold graphClass GiventalGraphAction.Factors.graphClass
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  rw [mem_boundedStrata, @mem_boundedStrata _ _ (Classical.decEq (Option V))]

private def row (i k : Index X) : C.H 2 (Fin 1) :=
  ∑ p ∈ sources 2, ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
    term S M B (taylor X d j i k) (projector X i) (projector X k) l r (lower p l r) p

include L in
private theorem compare_row (i k : Index X) :
    row X d j F P I G A i k -
      (∑ m : Fin 3, taylor X d j i k (m.val + 1) • PrimitiveCubicNode.node P S
        (graphClass (certifiedJet X 3) 1 M (fun _ ↦ Pi.single i 1))
        (graphClass (certifiedJet X 3) 1 B (fun _ ↦ Pi.single k 1)) m) ∈ top := by
  rw [← fixed X i M, ← fixed X k B]
  exact PrimitiveCubicEllipticExpansion.through_three P S M B (L.leg 1 _ markedStable)
    (L.leg 1 _ unmarkedStable) (taylor X d j i k) (projector X i) (projector X k)

include L in
private theorem sum_rows :
    elliptic X d j Z = ∑ i, ∑ k, row X d j F P I G A i k := by
  let f := fun p : GiventalEllipticPair.Pair ↦ fun i k : Index X ↦
    ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
      term S M B (taylor X d j i k) (projector X i) (projector X k) l r (lower p l r) p
  rw [PrimitiveCubicEllipticPush.push X d j M B S (A 2 (Fin 1 ⊕ Fin 0)) Z
    (L.separating 1 1 _ _ markedStable unmarkedStable)
    (L.relabel 2 _ _ _ (stable 1) _), PrimitiveCubicEllipticPush.source, map_sum]
  trans ∑ p ∈ sources 2, ∑ i, ∑ k, f p i k
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [map_smul, PrimitiveCubicEllipticFormula.formula X d j p ((mem_sources ..).mp hp)]
    simp only [Finset.sum_smul]
    rfl
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

include L in
/-- The full elliptic node comparison, assuming only the two identifications
of the classical input projectors and the stable-curve operations. -/
theorem through_three
    (hm : ∀ i : Index X, vertex X F i markedStable =
      graphClass (certifiedJet X 3) 1 (A 1 (Option (Fin 1))) (fun _ ↦ Pi.single i 1))
    (hb : ∀ k : Index X, vertex X F k unmarkedStable =
      graphClass (certifiedJet X 3) 1 (A 1 (Option (Fin 0))) (fun _ ↦ Pi.single k 1)) :
    elliptic X d j Z - nodes X d F P I S j ∈ top := by
  rw [sum_rows X d j F P I G A L, nodes, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  simp only [hm, hb]
  exact compare_row X d j F P I G A L i k

end AxiomaticGW.GKM.PrimitiveCubicEllipticComparison
