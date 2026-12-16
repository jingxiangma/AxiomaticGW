/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaIncidenceSum
public import AxiomaticGW.GKM.GiventalRefinementGeometricComparison

/-! # Multiplicity of the ordered boundary of a smooth vertex

The eligible numbered contractions to a decorated smooth input form a torsor for
the automorphisms of the bare boundary graph. This counts both choices of first flag
on a loop and also covers asymmetric and symmetric separating components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryType.OrderedBoundary
open GiventalNodeFactorization

/-- The ordered nonseparating boundary, first new marking at `none`. -/
def handle {g : ℕ} {S : Type} [Fintype S] (st : StableArity (g + 1) S) : OrderedBoundary S where
  graph := (loop (StableArity.double_option_iff.mpr st)).graph.graph
  edge := (0 : Fin 1)
  first := 0
  only := fun j ↦ @Subsingleton.elim (Fin 1) _ j 0

/-- The ordered separating boundary with the original external sum labels and
the left component at the first flag. -/
def bridge {l r : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity l (Option S)) (t : StableArity r (Option T)) : OrderedBoundary (S ⊕ T) where
  graph := (GiventalNodeFactorization.bridge s t).graph.graph
  edge := (0 : Fin 1)
  first := 0
  only := fun j ↦ @Subsingleton.elim (Fin 1) _ j 0

end AxiomaticGW.GKM.GiventalBoundaryType.OrderedBoundary

namespace AxiomaticGW.GKM.GiventalCorollaMultiplicity
open GiventalBoundaryContraction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryType
open GiventalRefinementOrbits GiventalRefinementTransport GiventalRefinementEnumeration
open GiventalCorollaRefinement GiventalRefinementGeometricComparison
variable {S : Type} [Fintype S] (B : OrderedBoundary S)

/-- The tautological contraction of the bare labelled boundary to itself. -/
def identityContraction :
    B.Contraction (G := bare B.graph) (B.edge, B.first) where
  vertex := id
  onto := Function.surjective_id
  same v w := by
    constructor
    · intro p
      cases p with
      | refl => rfl
      | tail _ h => obtain ⟨j, _⟩ := h; exact (j.property (B.only j.val)).elim
    · intro h
      change v = w at h
      subst w
      exact .refl
  first := rfl
  second := rfl
  markings _ := rfl
  genera v := by
    classical
    change (∑ x ∈ Finset.univ.filter (fun x : Fin B.graph.vertexCount ↦ x = v), B.graph.genus x) +
      ((Finset.univ.filter (fun j : Fin B.graph.edgeCount ↦
        j ≠ B.edge ∧ B.graph.endpoint j 0 = v)).card + 1 -
        (Finset.univ.filter (fun x : Fin B.graph.vertexCount ↦ x = v)).card) = B.graph.genus v
    have he : Finset.univ.filter (fun j ↦ j ≠ B.edge ∧ B.graph.endpoint j 0 = v) = ∅ :=
      Finset.filter_false_of_mem fun j _ hj ↦ hj.1 (B.only j)
    have hv : Finset.univ.filter (fun x : Fin B.graph.vertexCount ↦ x = v) = {v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [he, hv, Finset.card_empty, Finset.card_singleton, Finset.sum_singleton]
    rfl

/-- With one edge, an automorphism fixing its ordered branches fixes all vertices. -/
theorem aut_flag_injective (t : Flag (bare B.graph)) :
    Function.Injective (fun a : Aut (bare B.graph) ↦ a • t) := by
  intro a b h
  have he (j) : a.graphIso.edgeEquiv j = b.graphIso.edgeEquiv j :=
    (B.only _).trans (B.only _).symm
  have hb (j) : a.graphIso.branchEquiv j = b.graphIso.branchEquiv j := by
    rw [show j = t.1 from (B.only j).trans (B.only t.1).symm]
    have perm : ∀ (f k : Equiv.Perm (Fin 2)) (i : Fin 2), f i = k i → f = k := by decide +kernel
    exact perm _ _ _ (congrArg Prod.snd h)
  apply DecoratedStableGraph.Iso.ext
  apply StableGraphCode.Iso.ext _ (Equiv.ext he) (funext hb)
  apply Equiv.ext
  intro v
  obtain ⟨u, hu⟩ := exists_flag_at (H := bare B.graph) t v
  rw [← hu]
  exact (a.graphIso.endpoint_comm u.1 u.2).trans
    ((congrArg₂ B.graph.endpoint (he u.1) (congrFun (congrArg DFunLike.coe (hb u.1)) u.2)).trans
      (b.graphIso.endpoint_comm u.1 u.2).symm)

variable {g : ℕ} (st : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)

/-- The canonical ordered lift used to evaluate the smooth vertex. -/
def canonical := contract (bare B.graph) (B.edge, B.first) B.only st κ d

private theorem map_ext {m k : Maps (bare B.graph) (DecoratedStableGraph.oneVertex g S st κ d)}
    (h : m.boundary = k.boundary) : m = k := by
  apply Maps.ext h
  ext u : 1
  exact Fin.elim0 u.1

/-- The numbered contribution of the boundary incidence has multiplicity one
for a decorated smooth vertex. -/
theorem numbered_eq_collect (hg : B.graph.totalGenus = g) :
    numbered (bare B.graph) (DecoratedStableGraph.oneVertex g S st κ d) B =
      collect (canonical B st κ d) (smoothFibre (canonical B st κ d)) := by
  classical
  let G := bare B.graph
  let H := DecoratedStableGraph.oneVertex g S st κ d
  let m₀ := canonical B st κ d
  let good := Finset.univ.filter (fun m : Maps G H ↦
    ContractsTo m ∧ Nonempty (B.Contraction m.boundary))
  have hc : ContractsTo m₀ := contracts_to_smooth m₀ hg
  have hb : Nonempty (B.Contraction m₀.boundary) := ⟨identityContraction B⟩
  let orbitMap (a : Aut G) : ↥good :=
    ⟨(a, (1 : Aut H)) • m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (GiventalContractionOrbits.contractsTo_smul _ _).mpr hc, (B.eligible_smul _ _).mpr hb⟩⟩
  have hi : Function.Injective orbitMap := by
    intro a b h
    exact aut_flag_injective B m₀.boundary (congrArg (fun z : ↥good ↦ z.val.boundary) h)
  have hs : Function.Surjective orbitMap := by
    rintro ⟨m, hm⟩
    obtain ⟨_, ⟨f⟩⟩ := (Finset.mem_filter.mp hm).2
    let iso := orderedIso (G := G) f (fun j ↦ (B.only j).trans (B.only m.boundary.1).symm)
    let a : Aut G := bareIso iso
    have ha : a • m.boundary = m₀.boundary :=
      Prod.ext rfl (Equiv.swap_apply_left _ _)
    refine ⟨a⁻¹, Subtype.ext (map_ext B st κ d ?_)⟩
    change a⁻¹ • m₀.boundary = m.boundary
    rw [← ha, inv_smul_smul]
  let e := Equiv.ofBijective orbitMap ⟨hi, hs⟩
  have hcard : good.card = G.automorphismCount := by
    rw [← Fintype.card_coe]
    exact (Fintype.card_congr e).symm.trans (DecoratedStableGraph.automorphismCount_eq_card G).symm
  have heq (m : Maps G H) (hm : m ∈ good) : markedContribution m = markedContribution m₀ := by
    obtain ⟨a, ha⟩ := hs ⟨m, hm⟩
    rw [← show (a, (1 : Aut H)) • m₀ = m from congrArg Subtype.val ha, markedContribution_smul]
  change ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ •
    (∑ m ∈ good, markedContribution m) = _
  rw [Finset.sum_congr rfl heq, Finset.sum_const, hcard]
  have hone : H.automorphismCount = 1 :=
    GiventalGraphAction.Factors.decoratedCorolla_automorphismCount g st κ d
  have hpos : (G.automorphismCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne'
  rw [hone, Nat.cast_one, mul_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ hpos, one_smul]
  exact markedContribution_eq m₀ _

/-- The whole formal boundary pullback of a labelled, arbitrarily decorated
smooth vertex is its one collected transfer polynomial with coefficient one. -/
theorem smooth_expansion (hg : B.graph.totalGenus = g) :
    onStratum (TautologicalStratum.oneVertex g S st κ d) B =
      collect (canonical B st κ d) (smoothFibre (canonical B st κ d)) := by
  let H := DecoratedStableGraph.oneVertex g S st κ d
  have hG : H.graph.totalGenus = g := DecoratedStableGraph.oneVertex_totalGenus ..
  have h := GiventalCorollaIncidenceSum.expansion_eq_numbered H rfl B (hg.trans hG.symm)
  exact h.trans (numbered_eq_collect B st κ d hg)

end AxiomaticGW.GKM.GiventalCorollaMultiplicity
