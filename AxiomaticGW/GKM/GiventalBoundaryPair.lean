/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCutStabilizer
public import AxiomaticGW.GKM.GiventalSeparatingStabilizer

/-!
# Multiplicities for two ordered boundary nodes

In a common refinement of two one-edge boundaries, each contraction remembers an edge
and an ordering of its flags. The edges remembered by the two maps cover every edge of
the generic refinement. A repeated edge contributes on the excess locus. At distinct
edges the second ordered flag survives on the connected normalization or on exactly
one separating component. The stabilizers below fix both ordered maps simultaneously.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryPair
open MulAction GiventalNodeOrbits
variable {S : Type} [Fintype S] {G : DecoratedStableGraph S}

abbrev Pair (G : DecoratedStableGraph S) := Flag G × Flag G

/-- Each edge is retained by at least one of the two ordered maps. -/
def Covers (p : Pair G) : Prop := ∀ j, j = p.1.1 ∨ j = p.2.1

/-- Common and transverse loci have exactly one and two edges respectively. -/
theorem edgeCount_of_cover (p : Pair G) (hp : Covers p) :
    G.graph.edgeCount = if p.1.1 = p.2.1 then 1 else 2 := by
  classical
  have hu : (Finset.univ : Finset (Fin G.graph.edgeCount)) = {p.1.1, p.2.1} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hp j
  have hc := congrArg Finset.card hu
  rw [Finset.card_univ, Fintype.card_fin] at hc
  split_ifs with h
  · simpa only [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton]
      using hc
  · simpa only [Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp h),
      Finset.card_singleton] using hc

/-- Coverage is independent of the chosen edge numbering and orientations. -/
theorem covers_smul (a : Aut G) (p : Pair G) : Covers (a • p) ↔ Covers p := by
  constructor
  · intro h j
    rcases h (a.graphIso.edgeEquiv j) with he | he
    · exact Or.inl (a.graphIso.edgeEquiv.injective he)
    · exact Or.inr (a.graphIso.edgeEquiv.injective he)
  · intro h j
    obtain ⟨i, rfl⟩ := a.graphIso.edgeEquiv.surjective j
    exact (h i).imp (congrArg a.graphIso.edgeEquiv) (congrArg a.graphIso.edgeEquiv)

/-- Fixing one ordered flag on each edge fixes the entire connected decorated graph.
An endpoint fixes a starting vertex and connectivity accounts for every other vertex. -/
theorem eq_one_of_fixed_flags (e : Fin G.graph.edgeCount) (a : Aut G)
    (ha : ∀ j : Fin G.graph.edgeCount, ∃ b : Fin 2, a • (j, b) = (j, b)) : a = 1 := by
  have edge (j : Fin G.graph.edgeCount) : a.graphIso.edgeEquiv j = j :=
    congrArg Prod.fst (ha j).choose_spec
  have branch (j : Fin G.graph.edgeCount) (i : Fin 2) : a.graphIso.branchEquiv j i = i := by
    have both : ∀ (σ : Equiv.Perm (Fin 2)) (b c : Fin 2), σ b = b → σ c = c := by decide +kernel
    exact both _ (ha j).choose i (congrArg Prod.snd (ha j).choose_spec)
  have endpoint (j : Fin G.graph.edgeCount) (i : Fin 2) :
      a.graphIso.vertexEquiv (G.graph.endpoint j i) = G.graph.endpoint j i := by
    simpa only [edge, branch] using a.graphIso.endpoint_comm j i
  apply DecoratedStableGraph.Iso.ext
  apply StableGraphCode.Iso.ext
  · apply Equiv.ext
    intro v
    change a.graphIso.vertexEquiv v = v
    cases G.graph.connected (G.graph.endpoint e 0) v with
    | refl => exact endpoint e 0
    | tail _ adj =>
      obtain ⟨j, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := adj
      · exact endpoint j 1
      · exact endpoint j 0
  · exact Equiv.ext edge
  · funext j
    exact Equiv.ext (branch j)

section InputEdges
variable {I : Type*} (k : I ↪ Fin G.graph.edgeCount) (e : Fin G.graph.edgeCount)

/-- For a stratum with many edges, the input contraction retains the edges indexed
by `k`; the boundary contraction retains only `e`. Genericity is joint coverage. -/
def JointCover : Prop := ∀ j, j = e ∨ j ∈ Set.range k

/-- In the excess case the input's numbered edges are the whole refinement edge set.
In particular the common edge has a unique preimage under the input contraction. -/
def commonEdges (hc : JointCover k e) (he : e ∈ Set.range k) :
    I ≃ Fin G.graph.edgeCount :=
  Equiv.ofBijective k ⟨k.injective, fun j ↦ (hc j).elim (fun h ↦ h ▸ he) id⟩

/-- At a transverse boundary, the input edge numbering bijects with the surviving edges.
The selected boundary edge is the unique new edge in the refinement. -/
def transverseEdges (hc : JointCover k e) (he : e ∉ Set.range k) :
    I ≃ {j : Fin G.graph.edgeCount // j ≠ e} :=
  Equiv.ofBijective (fun i ↦ ⟨k i, fun h ↦ he ⟨i, h⟩⟩)
    ⟨fun _ _ h ↦ k.injective (congrArg Subtype.val h), fun j ↦ by
      obtain ⟨i, hi⟩ := (hc j.val).resolve_left j.property
      exact ⟨i, Subtype.ext hi⟩⟩

open Classical in
/-- The edge count for a generic refinement of an arbitrary input stratum increases
by exactly one at a transverse boundary and is unchanged at a shared node. -/
theorem edgeCount_of_jointCover [Fintype I] (hc : JointCover k e) :
    G.graph.edgeCount = Fintype.card I + if e ∈ Set.range k then 0 else 1 := by
  split_ifs with h
  · simpa only [Nat.add_zero, Fintype.card_fin] using
      (Fintype.card_congr (commonEdges k e hc h)).symm
  · let f := (transverseEdges k e hc h).optionCongr.trans (Equiv.optionSubtypeNe e)
    simpa only [Fintype.card_option, Fintype.card_fin] using (Fintype.card_congr f).symm

/-- A decorated automorphism fixing the ordered boundary and each of the input's
numbered edge maps fixes the entire common refinement at arbitrary input codimension. -/
theorem stabilizer_jointCover (hc : JointCover k e) (b : Fin 2) (o : I → Fin 2) :
    stabilizer (Aut G) (((e, b), fun i ↦ (k i, o i)) : Flag G × (I → Flag G)) = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  apply eq_one_of_fixed_flags e
  intro j
  rcases hc j with rfl | ⟨i, rfl⟩
  · exact ⟨b, congrArg Prod.fst ha⟩
  · exact ⟨o i, congrFun (congrArg Prod.snd ha) i⟩

end InputEdges

/-- For a covering pair the two target edges distinguish all edges and their orientations.
With both target maps held fixed the simultaneous stabilizer is trivial. -/
theorem stabilizer_cover (p : Pair G) (hp : Covers p) : stabilizer (Aut G) p = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  apply eq_one_of_fixed_flags p.1.1
  intro j
  rcases hp j with rfl | rfl
  · exact ⟨p.1.2, congrArg Prod.fst ha⟩
  · exact ⟨p.2.2, congrArg Prod.snd ha⟩

/-- Marking both branches on the same edge imposes exactly the first flag stabilizer,
even if the two ordered boundary maps select opposite first flags. -/
theorem common_stabilizer (e : Fin G.graph.edgeCount) (b c : Fin 2) :
    stabilizer (Aut G) (((e, b), (e, c)) : Pair G) = stabilizer (Aut G) (e, b) := by
  ext a
  change ((a • (e, b), a • (e, c)) = ((e, b), (e, c))) ↔ a • (e, b) = (e, b)
  rw [Prod.mk.injEq, and_iff_left_iff_imp]
  intro h
  have he : a.graphIso.edgeEquiv e = e := congrArg Prod.fst h
  have hb : a.graphIso.branchEquiv e b = b := congrArg Prod.snd h
  have all : ∀ (σ : Equiv.Perm (Fin 2)) (i j : Fin 2), σ i = i → σ j = j := by decide +kernel
  exact Prod.ext he (all _ b c hb)

/-- Inside the stabilizer of the first map, the second map requires precisely its
ordered flags to be fixed. -/
def pairFix (u v : Flag G) :
    stabilizer (Aut G) (u, v) ≃ {a : stabilizer (Aut G) u // a.val • v = v} where
  toFun a := ⟨⟨a.val, congrArg Prod.fst a.property⟩, congrArg Prod.snd a.property⟩
  invFun a := ⟨a.val.val, Prod.ext a.val.property a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {e : Fin G.graph.edgeCount}

/-- Include a flag from the connected normalization using the surviving edge's original number. -/
def connectedFlag (h : G.graph.ConnectedAway e) (t : Flag (G.cutNonseparating e h)) : Flag G :=
  (GiventalCutStabilizer.surviving e t.1, t.2)

private theorem connectedFlag_injective (h : G.graph.ConnectedAway e) :
    Function.Injective (connectedFlag (G := G) h) := by
  intro x y heq
  apply Prod.ext
  · apply (Fintype.equivFin {j // j ≠ e}).symm.injective
    exact Subtype.ext (congrArg Prod.fst heq)
  · exact congrArg (fun f : Flag G ↦ f.2) heq

/-- A second node surviving a connected cut is marked with exactly its stabilizer
in the cut graph. All the new external labels are fixed individually. -/
def connectedStabilizer (h : G.graph.ConnectedAway e) (t : Flag (G.cutNonseparating e h)) :
    stabilizer (Aut G) ((e, (0 : Fin 2)), connectedFlag h t) ≃
      stabilizer (Aut (G.cutNonseparating e h)) t :=
  (pairFix _ _).trans ((GiventalCutStabilizer.cutEquiv G e h).toEquiv.subtypeEquiv fun a ↦ by
    have hc : connectedFlag h (GiventalCutStabilizer.cutEquiv G e h a • t) =
        a.val • connectedFlag h t :=
      Prod.ext (GiventalCutStabilizer.restrict_edge h a t.1) rfl
    change a.val • connectedFlag h t = connectedFlag h t ↔
      GiventalCutStabilizer.cutEquiv G e h a • t = t
    rw [← hc, (connectedFlag_injective h).eq_iff])

/-- Every flag whose edge differs from the distinguished one occurs on the connected cut
once, retaining its branch ordering. -/
def connectedFlags (h : G.graph.ConnectedAway e) :
    Flag (G.cutNonseparating e h) ≃ {t : Flag G // t.1 ≠ e} :=
  ((Fintype.equivFin {j // j ≠ e}).symm.prodCongr (Equiv.refl (Fin 2))).trans
    Equiv.prodSubtypeFstEquivSubtypeProd.symm

theorem connectedFlags_val (h : G.graph.ConnectedAway e) (t : Flag (G.cutNonseparating e h)) :
    (connectedFlags h t).val = connectedFlag h t := rfl

variable (P : G.graph.BridgePartition e)

/-- Include a flag from one of the two components of a separating normalization. -/
def separatingFlag (b : Fin 2) (t : Flag (G.cutSeparating P b)) : Flag G :=
  (((P.edges b).symm t.1).val.val, t.2)

/-- At a separating cut, the two components partition the transverse flags. -/
def separatingFlags :
    Flag (G.cutSeparating P 0) ⊕ Flag (G.cutSeparating P 1) ≃ {t : Flag G // t.1 ≠ e} :=
  let edges := ((P.edges 0).symm.sumCongr (P.edges 1).symm).trans
    (StableGraphCode.BridgePartition.sideEquiv
      (fun j : {i // i ≠ e} ↦ P.side (G.graph.endpoint j.val 0)))
  (Equiv.sumProdDistrib _ _ _).symm.trans <|
    (edges.prodCongr (Equiv.refl (Fin 2))).trans Equiv.prodSubtypeFstEquivSubtypeProd.symm

theorem separatingFlags_left (t : Flag (G.cutSeparating P 0)) :
    (separatingFlags P (.inl t)).val = separatingFlag P 0 t := rfl

theorem separatingFlags_right (t : Flag (G.cutSeparating P 1)) :
    (separatingFlags P (.inr t)).val = separatingFlag P 1 t := rfl

private theorem separatingFlag_injective (b : Fin 2) :
    Function.Injective (separatingFlag (G := G) P b) := by
  intro x y heq
  apply Prod.ext
  · apply (P.edges b).symm.injective
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst heq))
  · exact congrArg (fun f : Flag G ↦ f.2) heq

/-- Equivariance of the surviving marking under the restricted automorphism. -/
theorem separating_fix_iff (b : Fin 2) (t : Flag (G.cutSeparating P b))
    (a : stabilizer (Aut G) (e, (0 : Fin 2))) :
    a.val • separatingFlag P b t = separatingFlag P b t ↔
      GiventalSeparatingStabilizer.restrict P a b • t = t := by
  have hc : separatingFlag P b (GiventalSeparatingStabilizer.restrict P a b • t) =
      a.val • separatingFlag P b t :=
    Prod.ext (GiventalSeparatingStabilizer.restrict_edge P a b t.1) rfl
  rw [← hc, (separatingFlag_injective P b).eq_iff]

/-- If the second ordered flag lies on the left component, the full right automorphism
group remains and the left automorphism must preserve that flag. -/
def separatingLeftStabilizer (t : Flag (G.cutSeparating P 0)) :
    stabilizer (Aut G) ((e, (0 : Fin 2)), separatingFlag P 0 t) ≃
      stabilizer (Aut (G.cutSeparating P 0)) t × Aut (G.cutSeparating P 1) :=
  (pairFix _ _).trans <|
    ((GiventalSeparatingStabilizer.cutEquiv P).toEquiv.subtypeEquiv
      (q := fun a : Aut (G.cutSeparating P 0) × Aut (G.cutSeparating P 1) ↦
        a.1 ∈ stabilizer (Aut (G.cutSeparating P 0)) t) (fun a ↦ separating_fix_iff P 0 t a)).trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (p := (· ∈ stabilizer (Aut (G.cutSeparating P 0)) t)))

/-- The corresponding right-component flag retains all automorphisms of the left. -/
def separatingRightStabilizer (t : Flag (G.cutSeparating P 1)) :
    stabilizer (Aut G) ((e, (0 : Fin 2)), separatingFlag P 1 t) ≃
      Aut (G.cutSeparating P 0) × stabilizer (Aut (G.cutSeparating P 1)) t :=
  (pairFix _ _).trans <|
    ((GiventalSeparatingStabilizer.cutEquiv P).toEquiv.subtypeEquiv
      (q := fun a : Aut (G.cutSeparating P 0) × Aut (G.cutSeparating P 1) ↦
        a.2 ∈ stabilizer (Aut (G.cutSeparating P 1)) t) (fun a ↦ separating_fix_iff P 1 t a)).trans
      { toFun := fun a ↦ (a.val.1, ⟨a.val.2, a.property⟩)
        invFun := fun a ↦ ⟨(a.1, a.2.val), a.2.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

section Sums
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

open Classical in
/-- The weighted common-refinement sum for two specified ordered boundary conditions.
The conditions may test the normalization's genus, marking partition or other invariant
data. Only pairs covering all edges appear. Each multiplicity is computed with the
simultaneous stabilizer of both ordered maps. -/
theorem refinement_sum (G : DecoratedStableGraph S) (P Q : Flag G → Prop)
    (hP : ∀ (a : Aut G) t, P (a • t) ↔ P t) (hQ : ∀ (a : Aut G) t, Q (a • t) ↔ Q t)
    (f : Pair G → M) (hf : ∀ (a : Aut G) t, f (a • t) = f t) :
    (G.automorphismCount : ℚ)⁻¹ •
      (∑ p : Pair G with Covers p ∧ P p.1 ∧ Q p.2, f p) =
      ∑ q : orbitRel.Quotient (Aut G) (Pair G) with Covers q.out ∧ P q.out.1 ∧ Q q.out.2,
        (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out := by
  classical
  let eligible (p : Pair G) := Covers p ∧ P p.1 ∧ Q p.2
  let w (p : Pair G) := if eligible p then f p else 0
  have hinv (a : Aut G) (p : Pair G) : w (a • p) = w p := by
    have he : eligible (a • p) ↔ eligible p :=
      and_congr (covers_smul a p) (and_congr (hP a p.1) (hQ a p.2))
    simp only [w, he, hf]
  rw [DecoratedStableGraph.automorphismCount_eq_card, Finset.sum_filter, Finset.sum_filter]
  change _ • (∑ p, w p) = _
  rw [weighted_orbits _ _ w hinv]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : eligible q.out
  · exact (congrArg (_ • ·) (if_pos h)).trans (if_pos h).symm
  · rw [show w q.out = 0 from if_neg h, smul_zero, if_neg h]

open Classical in
/-- For ordered generic maps, dividing the labelled count by the decorated automorphism
order gives each admissible orbit exactly once. -/
theorem refinement_orbits (G : DecoratedStableGraph S) (P Q : Flag G → Prop)
    (hP : ∀ (a : Aut G) t, P (a • t) ↔ P t) (hQ : ∀ (a : Aut G) t, Q (a • t) ↔ Q t)
    (f : Pair G → M) (hf : ∀ (a : Aut G) t, f (a • t) = f t) :
    (G.automorphismCount : ℚ)⁻¹ •
      (∑ p : Pair G with Covers p ∧ P p.1 ∧ Q p.2, f p) =
      ∑ q : orbitRel.Quotient (Aut G) (Pair G) with Covers q.out ∧ P q.out.1 ∧ Q q.out.2,
        f q.out := by
  classical
  rw [refinement_sum G P Q hP hQ f hf]
  apply Finset.sum_congr rfl
  intro q hq
  have hc := (Finset.mem_filter.mp hq).2.1
  have ho := (Subgroup.eq_bot_iff_card _).mp (stabilizer_cover q.out hc)
  rw [ho, Nat.cast_one, inv_one, one_smul]

end Sums
end AxiomaticGW.GKM.GiventalBoundaryPair
