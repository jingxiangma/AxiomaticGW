/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryPair

/-!
# Boundary-refinement multiplicities with an unnumbered input stratum

For a fixed decorated input graph and a proposed refinement, record the ordered boundary
flag and the injection of all input flags. Pairing is preserved and together the maps cover
every edge. Simultaneous changes of the refinement numbering and the input numbering act
on these maps. The stabilizer is the subgroup of input automorphisms that lift to the
refinement fixing the ordered boundary. Conditions on vertex contractions, genera and
external markings can then restrict the orbit sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryLifts
open MulAction GiventalNodeOrbits
variable {S U : Type} [Fintype S] [Fintype U]
variable {G : DecoratedStableGraph S} {H : DecoratedStableGraph U}

/-- Reverse the branch on the same edge. -/
def mate (t : Flag G) : Flag G := (t.1, Equiv.swap 0 1 t.2)

theorem mate_smul (a : Aut G) (t : Flag G) : mate (a • t) = a • mate t := by
  have perm : ∀ (σ : Equiv.Perm (Fin 2)) (b : Fin 2),
      Equiv.swap 0 1 (σ b) = σ (Equiv.swap 0 1 b) := by decide +kernel
  exact Prod.ext rfl (perm _ _)

/-- Incidence data on internal flags for a generic common refinement with an ordered
boundary. The input flag map includes both branches of every numbered input edge. -/
@[ext] structure Maps (G : DecoratedStableGraph S) (H : DecoratedStableGraph U) where
  boundary : Flag G
  input : Flag H ↪ Flag G
  paired : ∀ t, input (mate t) = mate (input t)
  cover : ∀ j, j = boundary.1 ∨ ∃ t, (input t).1 = j

namespace Maps

/-- Reversing input flags keeps the same output edge. Injectivity on both flags then
induces an injection on unoriented edges. -/
def inputEdges (m : Maps G H) : Fin H.graph.edgeCount ↪ Fin G.graph.edgeCount where
  toFun i := (m.input (i, 0)).1
  inj' := by
    intro i j he
    by_cases h : (m.input (i, 0)).2 = (m.input (j, 0)).2
    · exact congrArg Prod.fst (m.input.injective (Prod.ext he h))
    · have flip : ∀ x y : Fin 2, x ≠ y → x = Equiv.swap 0 1 y := by decide +kernel
      have ht : m.input (i, 0) = mate (m.input (j, 0)) := Prod.ext he (flip _ _ h)
      exact congrArg Prod.fst (m.input.injective (ht.trans (m.paired (j, 0)).symm))

theorem input_edge (m : Maps G H) (t : Flag H) : (m.input t).1 = m.inputEdges t.1 := by
  obtain ⟨e, b⟩ := t
  fin_cases b
  · rfl
  · have h := congrArg (fun f : Flag G ↦ f.1) (m.paired (e, 0))
    exact h

theorem jointCover (m : Maps G H) : GiventalBoundaryPair.JointCover m.inputEdges m.boundary.1 := by
  intro j
  rcases m.cover j with hj | ⟨t, ht⟩
  · exact Or.inl hj
  · exact Or.inr ⟨t.1, (m.input_edge t).symm.trans ht⟩

open Classical in
/-- The full paired-flag maps add a single edge precisely on the transverse locus. -/
theorem edgeCount (m : Maps G H) :
    G.graph.edgeCount = H.graph.edgeCount +
      if m.boundary.1 ∈ Set.range m.inputEdges then 0 else 1 := by
  simpa only [Fintype.card_fin] using
    GiventalBoundaryPair.edgeCount_of_jointCover _ _ m.jointCover

end Maps

instance (G : DecoratedStableGraph S) (H : DecoratedStableGraph U) : Fintype (Maps G H) :=
  Fintype.ofInjective (fun (m : Maps G H) ↦ (m.boundary, m.input)) fun _ _ h ↦
    Maps.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Change both edge numberings by their actual decorated graph automorphisms. -/
def renumber (p : Aut G × Aut H) (m : Maps G H) : Maps G H where
  boundary := p.1 • m.boundary
  input := {
    toFun := fun t ↦ p.1 • m.input (p.2⁻¹ • t)
    inj' := (MulAction.injective _).comp (m.input.injective.comp (MulAction.injective _)) }
  paired t := by
    change p.1 • m.input (p.2⁻¹ • mate t) = mate (p.1 • m.input (p.2⁻¹ • t))
    rw [← mate_smul, m.paired, mate_smul]
  cover j := by
    obtain ⟨k, rfl⟩ := p.1.graphIso.edgeEquiv.surjective j
    rcases m.cover k with hk | ⟨t, ht⟩
    · exact Or.inl (congrArg p.1.graphIso.edgeEquiv hk)
    · refine Or.inr ⟨p.2 • t, ?_⟩
      change p.1.graphIso.edgeEquiv (m.input (p.2⁻¹ • p.2 • t)).1 = p.1.graphIso.edgeEquiv k
      rw [inv_smul_smul, ht]

instance (G : DecoratedStableGraph S) (H : DecoratedStableGraph U) :
    MulAction (Aut G × Aut H) (Maps G H) where
  smul := renumber
  one_smul m := by
    apply Maps.ext
    · rfl
    · ext t : 1
      change (1 : Aut G) • m.input ((1 : Aut H)⁻¹ • t) = m.input t
      rw [inv_one, one_smul, one_smul]
  mul_smul a b m := by
    apply Maps.ext
    · exact mul_smul a.1 b.1 _
    · ext t : 1
      change (a.1 * b.1) • m.input ((a.2 * b.2)⁻¹ • t) =
        a.1 • (b.1 • m.input (b.2⁻¹ • (a.2⁻¹ • t)))
      rw [mul_inv_rev, mul_smul, mul_smul]

/-- A lift fixes the ordered boundary flag and intertwines the entire input flag map. -/
theorem mem_stabilizer (m : Maps G H) (a : Aut G) (b : Aut H) :
    (a, b) ∈ stabilizer (Aut G × Aut H) m ↔
      a • m.boundary = m.boundary ∧ ∀ t, a • m.input t = m.input (b • t) := by
  constructor
  · intro h
    refine ⟨congrArg Maps.boundary h, fun t ↦ ?_⟩
    have ht := congrArg (fun x : Maps G H ↦ x.input (b • t)) h
    change a • m.input (b⁻¹ • b • t) = m.input (b • t) at ht
    rwa [inv_smul_smul] at ht
  · rintro ⟨hb, hi⟩
    apply Maps.ext hb
    apply Function.Embedding.ext
    intro t
    change a • m.input (b⁻¹ • t) = m.input t
    rw [hi, smul_inv_smul]

/-- Forget the lift and keep the symmetry of the specified input stratum. -/
def projection (m : Maps G H) : stabilizer (Aut G × Aut H) m →* Aut H where
  toFun a := a.val.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every input symmetry has at most one lift because the images cover every edge. -/
theorem projection_injective (m : Maps G H) : Function.Injective (projection m) := by
  intro x y hxy
  have hx := (mem_stabilizer m x.val.1 x.val.2).mp x.property
  have hy := (mem_stabilizer m y.val.1 y.val.2).mp y.property
  change x.val.2 = y.val.2 at hxy
  apply Subtype.ext
  refine Prod.ext ?_ hxy
  apply (inv_mul_eq_one.mp ?_).symm
  apply GiventalBoundaryPair.eq_one_of_fixed_flags m.boundary.1
  intro j
  rcases m.cover j with rfl | ⟨t, rfl⟩
  · refine ⟨m.boundary.2, ?_⟩
    change (y.val.1⁻¹ * x.val.1) • m.boundary = m.boundary
    rw [mul_smul, hx.1, inv_smul_eq_iff]
    exact hy.1.symm
  · refine ⟨(m.input t).2, ?_⟩
    change (y.val.1⁻¹ * x.val.1) • m.input t = m.input t
    rw [mul_smul, hx.2, hxy, ← hy.2, inv_smul_smul]

/-- The simultaneous stabilizer is isomorphic to the group of liftable input symmetries. -/
def liftsEquiv (m : Maps G H) : stabilizer (Aut G × Aut H) m ≃* (projection m).range :=
  MonoidHom.ofInjective (projection_injective m)

theorem mem_liftable (m : Maps G H) (b : Aut H) :
    b ∈ (projection m).range ↔
      ∃ a : Aut G, a • m.boundary = m.boundary ∧ ∀ t, a • m.input t = m.input (b • t) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val.1, (mem_stabilizer m _ _).mp p.property⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨(a, b), (mem_stabilizer m _ _).mpr ha⟩, rfl⟩

open Classical in
/-- Divide the full numbered sum by both decorated automorphism orders. Each
unnumbered common refinement contributes the inverse order of its liftable subgroup.
An invariant weight can select the desired contraction types by zero extension. -/
theorem normalized_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : DecoratedStableGraph S) (H : DecoratedStableGraph U) (f : Maps G H → M)
    (hf : ∀ (p : Aut G × Aut H) x, f (p • x) = f x) :
    ((G.automorphismCount : ℚ) * (H.automorphismCount : ℚ))⁻¹ • ∑ m, f m =
      ∑ q : orbitRel.Quotient (Aut G × Aut H) (Maps G H),
        (Nat.card (projection q.out).range : ℚ)⁻¹ • f q.out := by
  classical
  rw [DecoratedStableGraph.automorphismCount_eq_card,
    DecoratedStableGraph.automorphismCount_eq_card,
    ← Nat.cast_mul, ← Fintype.card_prod, weighted_orbits _ _ f hf]
  apply Finset.sum_congr rfl
  intro q _
  rw [Nat.card_congr (liftsEquiv q.out).toEquiv]

end AxiomaticGW.GKM.GiventalBoundaryLifts
