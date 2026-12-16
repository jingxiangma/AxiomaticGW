/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleParallel
public import AxiomaticGW.GKM.GiventalHandleSelfNormal

/-! # The full formal self-intersection of the elliptic handle divisor

Marking an ordered flag cannot identify two distinct bare graph candidates.
Thus the elliptic transverse sum contains each marked parallel incidence
with multiplicity two, independent of the submitted edge numbering. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleExpansion

open GiventalBoundaryType GiventalNodeOrbits GiventalRefinementTerms
open GiventalRefinementOrbits GiventalRefinementEnumeration GiventalRefinementPacket
open GiventalHandleTransverse GiventalRefinementTransport GiventalSharedEdgeExpansion
open GiventalHandleSelfNormal

variable {S : Type} [Fintype S]

/-- Distinct choices of the ordered cut up to marked graph isomorphism. -/
def markings (Γ : StableGraphCode S) : Finset (MarkedClass S) := by
  classical
  exact Finset.univ.image (fun t : Flag (bare Γ) ↦ term (bare Γ) t 0)

/-- All marked transverse incidences for the given input graph. -/
def transverse (Δ : StableGraphCode S) : Finset (MarkedClass S) := by
  classical
  exact ((candidates (bare Δ)).filter (fun y ↦ Shape y.out.1.graph)).biUnion
    (fun y ↦ markings y.out.1.graph)

private theorem bare_out {H : DecoratedStableGraph S} {y : TautologicalStratum H.graph.totalGenus S}
    (hy : y ∈ candidates H) : TautologicalStratum.mk (bare y.out.1.graph) y.out.2 = y := by
  have eq : bareClass y = y := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact Quotient.inductionOn z (fun _ ↦ rfl)
  exact (congrArg bareClass (Quotient.out_eq y)).trans eq

/-- Forgetting the marked flag recovers the original candidate. -/
theorem disjoint_markings {H : DecoratedStableGraph S}
    {y z : TautologicalStratum H.graph.totalGenus S}
    (hy : y ∈ candidates H) (hz : z ∈ candidates H) (hne : y ≠ z) :
    Disjoint (markings y.out.1.graph) (markings z.out.1.graph) := by
  classical
  apply Finset.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨u, _, eq⟩ := Finset.mem_image.mp hq'
  obtain ⟨i, _⟩ := Quotient.exact eq
  exact hne ((bare_out hy).symm.trans (((TautologicalStratum.mk_eq_mk _ _
    ⟨bareIso i.graphIso.symm⟩)).trans (bare_out hz)))

attribute [local instance] StableGraphCode.isoFintype

open Classical in
/-- For any one-loop input of genus one, every transverse marked incidence occurs twice,
including when different flags of its numbered presentation represent the same term. -/
theorem elliptic_rawBasis (Δ : StableGraphCode S) (B : OrderedBoundary S)
    (dv : Δ.vertexCount = 1) (de : Δ.edgeCount = 1) (hg : Δ.totalGenus = 1)
    (bv : B.graph.vertexCount = 1) (gb : B.graph.totalGenus = Δ.totalGenus) :
    rawBasis (TautologicalStratum.mk (bare Δ) rfl) B =
      (∑ i : Δ.Iso B.graph, signedExcess B (H := bare Δ) i (B.edge, B.first)) +
        ∑ q ∈ transverse Δ, Finsupp.single q (2 : ℚ) := by
  classical
  rw [rawBasis_bare Δ B dv de bv gb, transverse, Finset.sum_biUnion]
  · congr 1
    apply Finset.sum_congr rfl
    intro y hy
    have sh := (Finset.mem_filter.mp hy).2
    exact GiventalHandleParallel.rawWeight_parallel y.out.1.graph sh.1
      (elliptic (G := bare y.out.1.graph) sh (y.out.2.trans hg)).1
  · intro y hy z hz hne
    exact disjoint_markings (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hne

/-- The incidence presentation of the raw loop has zero decoration at every flag. -/
private theorem loop_bare {g : ℕ} (s : StableArity (g + 1) S) :
    bare (loopGraph s).graph = loopGraph s := by
  unfold bare
  congr 1
  funext j b
  fin_cases j
  fin_cases b <;> rfl

/-- The actual fundamental elliptic loop in the raw enumerator has both signed
normal terms and two copies of every distinct marked parallel incidence. -/
theorem raw_loop (s : StableArity 1 S) :
    rawBasis (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).stratum
      (OrderedBoundary.handle s) =
      normal s + ∑ q ∈ transverse (loopGraph s).graph, Finsupp.single q (2 : ℚ) := by
  have hg := (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).graph_totalGenus
  have h := elliptic_rawBasis (loopGraph s).graph (OrderedBoundary.handle s) rfl rfl hg rfl rfl
  let B := OrderedBoundary.handle s
  let L (D : DecoratedStableGraph S) := rawBasis (TautologicalStratum.mk D rfl) B
  let A (D : DecoratedStableGraph S) :=
    ∑ i : D.graph.Iso B.graph, signedExcess (H := D) B i (B.edge, B.first)
  have eq : A (bare (loopGraph s).graph) = normal s :=
    (congrArg A (loop_bare s)).trans (sum_identifications s)
  have base {l : ℕ} (hl : (loopGraph s).graph.totalGenus = l) :
      rawBasis (TautologicalStratum.mk (loopGraph s) hl) B = L (loopGraph s) := by
    subst l
    rfl
  exact (base hg).trans ((congrArg L (loop_bare s)).symm.trans
    (h.trans (congrArg (· + _) eq)))

end AxiomaticGW.GKM.GiventalEllipticHandleExpansion
