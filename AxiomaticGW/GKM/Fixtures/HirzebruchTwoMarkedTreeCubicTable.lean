/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticFrame
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicRows
import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs
public import AxiomaticGW.GKM.Fixtures.MarkedCubicExcess
public import AxiomaticGW.GKM.GiventalKappaRealization

/-! # Raising decorations into the cubic one-marked frame

Each quadratic stratum receives ψ at the old marking and κ₁ once at
each vertex. The ordered lists preserve repeated destinations, including
the two symmetric elliptic leaves of the three-vertex chain. Excesses
are retained until the component dimension law applies.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic

open TautologicalStratum (mk)
open GenusTwoClassicalQuadratic (representative genus)
open GenusTwoClassicalCubicRows (columns)
open DecoratedStableGraph (kappaVector kappaIndex)
open GiventalKappaInsert (raise)
open AdmcyclesHodgeStrataCandidates

/-- Cubic column or one of the thirteen excess decorations. -/
abbrev Target := Fin 49 ⊕ (Fin 4 ⊕ Fin 3 × Fin 3)

/-- The stratum of a retained or excess decoration before realization. -/
def stratum : Target → TautologicalStratum 2 (Fin 1) :=
  Sum.elim columns MarkedCubicFrame.excess

local notation "leaf" => fun j : Fin 4 ↦ (Sum.inr (Sum.inl j) : Target)
local notation "tail" => fun k s : Fin 3 ↦ (Sum.inr (Sum.inr (k, s)) : Target)

/-- The marked leg lies on a trivalent rational vertex in columns 7 and 13. -/
def psiTarget : Fin 17 → Target :=
  ![.inl 3, .inl 4, .inl 5, .inl 6, .inl 13, .inl 17, .inl 18, tail 2 2, .inl 8,
    .inl 15, .inl 25, .inl 28, .inl 29, tail 2 1, .inl 33, .inl 38, .inl 45]

/-- One entry per vertex in the order of the original quadratic representative. -/
def kappaTargets : Fin 17 → List Target :=
  ![[.inl 1], [.inl 2], [.inl 4], [.inl 5], [.inl 7, .inl 11], [.inl 8, .inl 13],
    [.inl 9, .inl 14], [.inl 20, tail 0 2, .inl 20], [leaf 1, .inl 7], [leaf 2, .inl 12],
    [.inl 23], [.inl 24], [.inl 25], [tail 0 1, .inl 30], [tail 0 0, .inl 32],
    [.inl 35, .inl 36], [.inl 43]]

/-- The leg destinations are checked in the decorated graph quotient. -/
theorem psi_checked : ∀ j, (HodgeBoundarySquareRows.columns j).addLegPsi (fun _ ↦ 1) =
    stratum (psiTarget j) := by
  simp only [← GenusTwoClassicalQuadratic.columns_eq, stratum,
    ← funext GenusTwoClassicalCubic.columns_eq, GenusTwoClassicalCubicRows.representative,
    representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

-- Use bounded coordinates so the kernel can evaluate the support of
-- the inserted monomial without relying on a decidable instance for Finsupp.
private def insert (G : DecoratedStableGraph (Fin 1)) (v : Fin G.graph.vertexCount)
    (r : ℕ+) : DecoratedStableGraph (Fin 1) :=
  { G with kappaPower := fun w ↦ kappaVector 3 (fun j ↦
      G.kappaPower w (kappaIndex 3 j) + if w = v ∧ r = kappaIndex 3 j then 1 else 0) }

private theorem insert_eq (G : DecoratedStableGraph (Fin 1)) (v : Fin G.graph.vertexCount)
    (r : ℕ+) (hd : G.codimension + r.val ≤ 3) :
    insert G v r = raise G v r := by
  have h (w : Fin G.graph.vertexCount) :
      (insert G v r).kappaPower w = (raise G v r).kappaPower w := by
    refine Eq.trans ?_ (DecoratedStableGraph.kappaVector_truncate 3 _ ?_)
    · apply congrArg (kappaVector 3)
      funext j
      by_cases hv : w = v
      · simp only [hv, raise, Function.update_self, Finsupp.add_apply, Finsupp.single_apply,
          true_and]
      · simp only [raise, Function.update_of_ne hv, hv, false_and, ↓reduceIte, add_zero]
    · intro k hk
      by_contra hn
      have hs := GiventalPrimitiveKappa.codimension (raise G v r) w k
        (Finsupp.mem_support_iff.mpr hn)
      rw [GiventalKappaInsert.codimension] at hs
      omega
  unfold insert raise
  exact congrArg (fun f ↦ { G with kappaPower := f }) (funext h)

private def inserted (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (r : ℕ+) := List.ofFn (fun v ↦ mk (insert G v r) hg)

private theorem targets : ∀ j,
    inserted (representative j) (genus j) 1 = (kappaTargets j).map stratum := by
  simp only [stratum, ← funext GenusTwoClassicalCubic.columns_eq,
    GenusTwoClassicalCubicRows.representative, representative,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

local notation "s" => HodgeDegreeOneRealization.stable
local notation "Z" => A 2 (Fin 1)
local notation "z" => fun x ↦ StrataRealization.map (Z) (StrataModule.basis x)
local notation "κ" => P.kappa U 2 _ s

include L

private theorem checked (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (r : ℕ+) (hd : G.codimension + r.val ≤ 3) :
    κ r.val * z (mk G hg) = ((inserted G hg r).map z).sum := by
  rw [← GiventalKappaRealization.realize L r G hg s, inserted, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  apply congrArg z
  exact congrArg (Quotient.mk _) (Subtype.ext (insert_eq G v r hd).symm)

/-- Insert one κ₁ per vertex, preserving the multiplicity of equal outcomes. -/
theorem kappa_checked (j : Fin 17) :
    κ 1 * z (HodgeBoundarySquareRows.columns j) =
      (((kappaTargets j).map stratum).map z).sum := by
  have hd := GenusTwoClassicalQuadratic.columns_codimension j
  rw [← GenusTwoClassicalQuadratic.columns_eq, TautologicalStratum.codimension_mk] at hd
  rw [← GenusTwoClassicalQuadratic.columns_eq, ← targets]
  exact checked L _ _ 1 (by rw [hd]; decide)

/-- The only vertex of the nonseparating graph carries the whole κ₂ class. -/
theorem loop_kappa_two : κ 2 * z rawGraph3 = z (columns 22) := by
  let G := DecoratedStableGraph.toDecoration rawIncidence1Candidate rawIncidence1Valid
    rawGraph3Exponents
  let hg : G.graph.totalGenus = 2 := DecoratedStableGraph.toDecoration_totalGenus ..
  have hd : G.codimension = 1 := rawGraph3Codimension
  have h : inserted G hg 2 = [columns 22] := by
    simp only [G, ← GenusTwoClassicalCubic.columns_eq, GenusTwoClassicalCubicRows.representative,
      DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  have e := checked L G hg 2 (by rw [hd]; decide)
  rw [h, List.map_singleton, List.sum_singleton] at e
  exact e

/-- The unmarked elliptic component has dimension one. Its κ₂ term vanishes. -/
theorem separating_kappa_two : κ 2 * z rawGraph5 = z (columns 10) := by
  let G := DecoratedStableGraph.toDecoration rawIncidence3Candidate rawIncidence3Valid
    rawGraph5Exponents
  let hg : G.graph.totalGenus = 2 := DecoratedStableGraph.toDecoration_totalGenus ..
  have hd : G.codimension = 1 := rawGraph5Codimension
  have h : inserted G hg 2 = [MarkedCubicFrame.excess (.inl 0), columns 10] := by
    simp only [G, ← GenusTwoClassicalCubic.columns_eq, GenusTwoClassicalCubicRows.representative,
      DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  have e := checked L G hg 2 (by rw [hd]; decide)
  rw [h, List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton,
    MarkedCubicFrame.excess_zero L, zero_add] at e
  exact e

/-- The first cubic corolla has a single κ₃ insertion. -/
theorem kappa_three : κ 3 = z (columns 0) := by
  let G := DecoratedStableGraph.oneVertex 2 (Fin 1) s 0 (fun _ ↦ 0)
  let hg : G.graph.totalGenus = 2 := by decide +kernel
  have h : inserted G hg 3 = [columns 0] := by
    simp only [G, ← GenusTwoClassicalCubic.columns_eq, GenusTwoClassicalCubicRows.representative,
      DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  have e := checked L G hg 3 (by decide +kernel)
  have hu : z (mk G hg) = 1 := L.one 2 _ s
  rw [h, List.map_singleton, List.sum_singleton, hu, mul_one] at e
  exact e

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic
