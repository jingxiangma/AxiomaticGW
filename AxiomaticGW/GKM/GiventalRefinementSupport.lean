/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Support of the ordered boundary expansion

Every nonzero marked output admits a contraction to the requested labelled boundary.
Its ambient genus is the input genus and its ambient codimension is one more than
the input codimension. These statements survive orbit grouping and cancellation.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementSupport
open GiventalBoundaryType GiventalBoundaryContraction GiventalBoundaryLifts GiventalRefinementTerms
open GiventalRefinementOrbits GiventalRefinementTransport GiventalRefinementEnumeration
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Contraction to the labelled one-edge boundary, with its prescribed first flag. -/
def Eligible (B : OrderedBoundary S) (q : MarkedClass S) : Prop :=
  Quotient.liftOn q (fun x ↦ Nonempty (B.Contraction x.boundary)) fun x y ⟨a, h⟩ ↦ by
    apply propext
    rw [← h]
    exact (boundary_eligible B a x.boundary).symm

/-- Ambient genus before cutting the marked edge. -/
def genus (q : MarkedClass S) : ℕ :=
  Quotient.liftOn q (fun x ↦ x.graph.graph.totalGenus)
    fun _ _ ⟨a, _⟩ ↦ a.graphIso.totalGenus_eq

/-- One actual signed polynomial term contributing to a marked graph. -/
structure Witness (G H : DecoratedStableGraph S) (B : OrderedBoundary S) (q : MarkedClass S) where
  maps : Maps G H
  contracts : ContractsTo maps
  boundary : B.Contraction maps.boundary
  vertices : VertexMap maps
  exponent : GiventalRefinementDecoration.Symbol G →₀ ℕ
  supported : exponent ∈ (GiventalRefinementDecoration.polynomial maps vertices).support
  output : q = term G maps.boundary exponent

private theorem numbered_witness (B : OrderedBoundary S) (q : MarkedClass S)
    (hq : numbered G H B q ≠ 0) : Nonempty (Witness G H B q) := by
  classical
  rw [numbered, Finsupp.smul_apply, Finsupp.finsetSum_apply] at hq
  obtain ⟨m, hm, hmq⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hq)
  obtain ⟨hc, ⟨b⟩⟩ := (Finset.mem_filter.mp hm).2
  obtain ⟨f, _⟩ := hc
  rw [markedContribution_eq m f, collect, Finsupp.finsetSum_apply] at hmq
  obtain ⟨u, hu, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmq
  exact ⟨⟨m, (Finset.mem_filter.mp hm).2.1, b, f, u, hu, by
    by_contra hn
    exact hne (Finsupp.single_eq_of_ne hn)⟩⟩

/-- Every nonzero coordinate comes from a candidate in the finite search with both
contractions and an actual nonzero monomial in its transfer polynomial. -/
theorem expansion_witness (H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (q : MarkedClass S) (hq : q ∈ (expansion H B).support) :
    ∃ y ∈ candidates H, Nonempty (Witness (bare y.out.1.graph) H B q) := by
  classical
  have hne := Finsupp.mem_support_iff.mp hq
  rw [expansion, Finsupp.finsetSum_apply] at hne
  obtain ⟨y, hy, hneq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hyn : coefficient y H B = numbered (bare y.out.1.graph) H B := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  rw [hyn] at hneq
  exact ⟨y, hy, numbered_witness B q hneq⟩

/-- A nonzero coefficient guarantees actual compatible genus, ordered boundary and degree,
even after collecting all signed contributions to the same marked isomorphism class. -/
theorem onStratum_support {g : ℕ} (x : TautologicalStratum g S) (B : OrderedBoundary S)
    (q : MarkedClass S) (hq : q ∈ (onStratum x B).support) :
    Eligible B q ∧ genus q = g ∧ markedCodimension q = x.codimension + 1 := by
  classical
  induction x using Quotient.inductionOn with
  | _ P =>
    obtain ⟨H, rfl⟩ := P
    change q ∈ (expansion H B).support at hq
    obtain ⟨y, _, ⟨w⟩⟩ := expansion_witness H B q hq
    have hd := support_codimension H B q hq
    rw [w.output] at hd ⊢
    refine ⟨?_, totalGenus (G := bare y.out.1.graph) (H := H) w.maps w.contracts, hd⟩
    let b := w.boundary
    exact ⟨{ vertex := b.vertex, onto := b.onto, same := b.same, first := b.first,
             second := b.second, markings := b.markings, genera := b.genera }⟩

end AxiomaticGW.GKM.GiventalRefinementSupport
