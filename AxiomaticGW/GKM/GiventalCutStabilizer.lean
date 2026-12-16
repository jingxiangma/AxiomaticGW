/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeOrbits
public import AxiomaticGW.Tautological.NonseparatingCut

/-! # Automorphisms of the connected normalization of a marked edge

Fixing an edge and its first flag fixes its second flag as well. After cutting,
these two flags become distinct external labels, with their original cotangent
powers. The remaining edge and branch permutations are exactly the automorphisms
of the decorated normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCutStabilizer
open MulAction GiventalNodeOrbits StableGraphCode
variable {S : Type} [Fintype S] {G : DecoratedStableGraph S} {e : Fin G.graph.edgeCount}

/-- Renumbered internal edge indices after removal of the distinguished edge. -/
abbrev Edges {n : ℕ} (e : Fin n) := Fin (Fintype.card {j // j ≠ e})

/-- Include the surviving edges into their original numbering. -/
def surviving {n : ℕ} (e : Fin n) (j : Edges e) : Fin n :=
  ((Fintype.equivFin {j // j ≠ e}).symm j).val

private theorem survivor_injective {n : ℕ} (e : Fin n) : Function.Injective (surviving e) :=
  Subtype.val_injective.comp (Fintype.equivFin {j // j ≠ e}).symm.injective

private theorem edge_cases {n : ℕ} (e j : Fin n) : j = e ∨ ∃ k, j = surviving e k := by
  by_cases h : j = e
  · exact Or.inl h
  · refine Or.inr ⟨Fintype.equivFin _ ⟨j,h⟩, ?_⟩
    simp only [surviving, Equiv.symm_apply_apply]

private theorem fixed_edge (a : stabilizer (Aut G) (e, (0 : Fin 2))) :
    a.val.graphIso.edgeEquiv e = e :=
  congrArg Prod.fst a.property

private theorem fixed_branch (a : stabilizer (Aut G) (e, (0 : Fin 2))) (i : Fin 2) :
    a.val.graphIso.branchEquiv e i = i := by
  have h : ∀ σ : Equiv.Perm (Fin 2), σ 0 = 0 → ∀ b, σ b = b := by decide
  exact h _ (congrArg Prod.snd a.property) i

/-- The induced permutation of the surviving numbered edges. -/
def survivingPerm (a : stabilizer (Aut G) (e, (0 : Fin 2))) : Equiv.Perm (Edges e) :=
  let d := Fintype.equivFin {j // j ≠ e}
  let f := a.val.graphIso.edgeEquiv
  d.symm.trans ((f.subtypeEquiv (p := fun j ↦ j ≠ e) (q := fun j ↦ j ≠ e) fun j ↦ by
    have he : f e = e := fixed_edge a
    have h : f j = e ↔ j = e := calc
      f j = e ↔ f j = f e := by rw [he]
      _ ↔ j = e := f.injective.eq_iff
    exact not_congr h.symm).trans d)

private theorem survivingPerm_apply (a : stabilizer (Aut G) (e, (0 : Fin 2))) (j : Edges e) :
    surviving e (survivingPerm a j) = a.val.graphIso.edgeEquiv (surviving e j) := by
  simp only [surviving, survivingPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Restriction fixes both new labelled markings. The inherited internal flag
permutations keep every cotangent decoration and the vertex kappa powers. -/
def restrict (h : G.graph.ConnectedAway e) (a : stabilizer (Aut G) (e, (0 : Fin 2))) :
    Aut (G.cutNonseparating e h) where
  graphIso := {
    vertexEquiv := a.val.graphIso.vertexEquiv
    edgeEquiv := survivingPerm a
    branchEquiv := fun j ↦ a.val.graphIso.branchEquiv (surviving e j)
    legVertex_comm := by
      rintro (_ | (_ | s))
      · change a.val.graphIso.vertexEquiv (G.graph.endpoint e 0) = G.graph.endpoint e 0
        simpa only [fixed_edge a, fixed_branch a] using a.val.graphIso.endpoint_comm e 0
      · change a.val.graphIso.vertexEquiv (G.graph.endpoint e 1) = G.graph.endpoint e 1
        simpa only [fixed_edge a, fixed_branch a] using a.val.graphIso.endpoint_comm e 1
      · exact a.val.graphIso.legVertex_comm s
    endpoint_comm := by
      intro k b
      let j : Edges e := k
      change a.val.graphIso.vertexEquiv (G.graph.endpoint (cutEdgeNumbering e j.castSucc) b) =
        G.graph.endpoint (cutEdgeNumbering e (survivingPerm a j).castSucc)
          (a.val.graphIso.branchEquiv (surviving e j) b)
      rw [cutEdgeNumbering_old e j, cutEdgeNumbering_old e (survivingPerm a j)]
      change _ = G.graph.endpoint (surviving e (survivingPerm a j)) _
      rw [survivingPerm_apply]
      exact a.val.graphIso.endpoint_comm (surviving e j) b
    genus_comm := a.val.graphIso.genus_comm }
  kappaPower_comm := a.val.kappaPower_comm
  legPsiPower_comm := by
    rintro (_ | (_ | s)) <;> rfl
  halfEdgePsiPower_comm := by
    intro k b
    let j : Edges e := k
    change G.halfEdgePsiPower (cutEdgeNumbering e (survivingPerm a j).castSucc)
      (a.val.graphIso.branchEquiv (surviving e j) b) =
        G.halfEdgePsiPower (cutEdgeNumbering e j.castSucc) b
    rw [cutEdgeNumbering_old e (survivingPerm a j), cutEdgeNumbering_old e j]
    change G.halfEdgePsiPower (surviving e (survivingPerm a j)) _ = _
    rw [survivingPerm_apply]
    exact a.val.halfEdgePsiPower_comm (surviving e j) b

/-- Restricting an automorphism preserves its edge permutation in the original numbering. -/
theorem restrict_edge (h : G.graph.ConnectedAway e) (a : stabilizer (Aut G) (e, (0 : Fin 2)))
    (j : Fin (G.cutNonseparating e h).graph.edgeCount) :
    surviving e ((restrict h a).graphIso.edgeEquiv j) = a.val.graphIso.edgeEquiv (surviving e j) :=
  survivingPerm_apply a j

/-- The reglued automorphism in the original edge numbering. -/
def extended (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h)) : Aut G :=
  (G.reglueCut e h).automorphismEquiv b.nonseparating

private theorem extended_edge (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h))
    (j : Fin (Fintype.card {i // i ≠ e} + 1)) :
    (extended h b).graphIso.edgeEquiv (cutEdgeNumbering e j) =
      cutEdgeNumbering e (b.nonseparating.graphIso.edgeEquiv j) := by
  change cutEdgeNumbering e
    (b.nonseparating.graphIso.edgeEquiv ((cutEdgeNumbering e).symm (cutEdgeNumbering e j))) = _
  rw [Equiv.symm_apply_apply]

private theorem extended_branch (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h))
    (j : Fin (Fintype.card {i // i ≠ e} + 1)) (k : Fin 2) :
    (extended h b).graphIso.branchEquiv (cutEdgeNumbering e j) k =
      b.nonseparating.graphIso.branchEquiv j k := by
  change b.nonseparating.graphIso.branchEquiv
    ((cutEdgeNumbering e).symm (cutEdgeNumbering e j)) k = _
  rw [Equiv.symm_apply_apply]

private theorem extended_last (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h)) :
    (extended h b).graphIso.edgeEquiv e = e := by
  have hb : b.nonseparating.graphIso.edgeEquiv (Fin.last _) = Fin.last _ := by
    change ((finSuccEquivLast.trans b.graphIso.edgeEquiv.optionCongr).trans
      finSuccEquivLast.symm) (Fin.last _) = _
    simp only [Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
      Option.map_none, finSuccEquivLast_symm_none]
  exact (congrArg (extended h b).graphIso.edgeEquiv (cutEdgeNumbering_last e).symm).trans
    ((extended_edge h b (Fin.last _)).trans
      ((congrArg (cutEdgeNumbering e) hb).trans (cutEdgeNumbering_last e)))

private theorem extended_last_branch (h : G.graph.ConnectedAway e)
    (b : Aut (G.cutNonseparating e h)) (i : Fin 2) :
    (extended h b).graphIso.branchEquiv e i = i := by
  have hb : b.nonseparating.graphIso.branchEquiv (Fin.last _) i = i := by
    change Fin.lastCases (motive := fun _ ↦ Fin 2 ≃ Fin 2)
      (Equiv.refl _) b.graphIso.branchEquiv (Fin.last _) i = i
    simp only [Fin.lastCases_last, Equiv.refl_apply]
  exact (congrArg (fun k ↦ (extended h b).graphIso.branchEquiv k i)
    (cutEdgeNumbering_last e).symm).trans ((extended_branch h b (Fin.last _) i).trans hb)

private theorem extended_old (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h))
    (j : Edges e) :
    (extended h b).graphIso.edgeEquiv (surviving e j) = surviving e (b.graphIso.edgeEquiv j) := by
  let k : Fin (G.cutNonseparating e h).graph.edgeCount := j
  have hb : b.nonseparating.graphIso.edgeEquiv k.castSucc = (b.graphIso.edgeEquiv j).castSucc := by
    change ((finSuccEquivLast.trans b.graphIso.edgeEquiv.optionCongr).trans
      finSuccEquivLast.symm) k.castSucc = (b.graphIso.edgeEquiv k).castSucc
    simp only [Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
      Option.map_some, finSuccEquivLast_symm_some]
  exact (congrArg (extended h b).graphIso.edgeEquiv (cutEdgeNumbering_old e j).symm).trans
    ((extended_edge h b j.castSucc).trans ((congrArg (cutEdgeNumbering e) hb).trans
      (cutEdgeNumbering_old e (b.graphIso.edgeEquiv j))))

private theorem extended_old_branch (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h))
    (j : Edges e) (i : Fin 2) :
    (extended h b).graphIso.branchEquiv (surviving e j) i = b.graphIso.branchEquiv j i := by
  have hb : b.nonseparating.graphIso.branchEquiv j.castSucc i = b.graphIso.branchEquiv j i := by
    change Fin.lastCases (motive := fun _ ↦ Fin 2 ≃ Fin 2)
      (Equiv.refl _) b.graphIso.branchEquiv j.castSucc i = _
    exact congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ i)
      (Fin.lastCases_castSucc (motive := fun _ ↦ Equiv.Perm (Fin 2))
        (last := Equiv.refl _) (cast := b.graphIso.branchEquiv) j)
  exact (congrArg (fun k ↦ (extended h b).graphIso.branchEquiv k i)
    (cutEdgeNumbering_old e j).symm).trans ((extended_branch h b j.castSucc i).trans hb)

/-- Extend an automorphism across the two labelled node markings and transport the
appended edge back to its original position by the actual regluing isomorphism. -/
def extend (h : G.graph.ConnectedAway e) (b : Aut (G.cutNonseparating e h)) :
    stabilizer (Aut G) (e, (0 : Fin 2)) :=
  ⟨extended h b, by exact Prod.ext (extended_last h b) (extended_last_branch h b 0)⟩

/-- The oriented-edge stabilizer is the group of automorphisms of its connected
decorated normalization. Composition uses the same order on the two presentations. -/
def cutEquiv (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) :
    stabilizer (Aut G) (e, (0 : Fin 2)) ≃* Aut (G.cutNonseparating e h) where
  toFun := restrict h
  invFun := extend h
  left_inv a := by
    apply Subtype.ext
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · rfl
    · apply Equiv.ext
      intro j
      rcases edge_cases e j with hj | ⟨k,hj⟩
      · subst j
        exact (extended_last h _).trans (fixed_edge a).symm
      · subst j
        exact (extended_old h _ k).trans (survivingPerm_apply a k)
    · funext j
      apply Equiv.ext
      intro i
      rcases edge_cases e j with hj | ⟨k,hj⟩
      · subst j
        exact (extended_last_branch h _ i).trans (fixed_branch a i).symm
      · subst j
        exact extended_old_branch h _ k i
  right_inv b := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · rfl
    · apply Equiv.ext
      intro j
      apply survivor_injective e
      exact (survivingPerm_apply (extend h b) j).trans (extended_old h b j)
    · funext j
      apply Equiv.ext
      exact extended_old_branch h b j
  map_mul' a b := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · rfl
    · apply Equiv.ext
      intro j
      apply survivor_injective e
      change surviving e (survivingPerm (a*b) j) =
        surviving e (survivingPerm a (survivingPerm b j))
      rw [survivingPerm_apply, survivingPerm_apply, survivingPerm_apply]
      rfl
    · funext j
      apply Equiv.ext
      intro i
      change a.val.graphIso.branchEquiv (b.val.graphIso.edgeEquiv (surviving e j))
        (b.val.graphIso.branchEquiv (surviving e j) i) =
        a.val.graphIso.branchEquiv (surviving e (survivingPerm b j))
          (b.val.graphIso.branchEquiv (surviving e j) i)
      rw [survivingPerm_apply]

/-- The multiplicity for an oriented nonseparating edge is exactly the order
of the cut graph's decoration- and label-preserving automorphism group. -/
theorem orientedOrder (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) :
    Nat.card (stabilizer (Aut G) (e, (0 : Fin 2))) =
      (G.cutNonseparating e h).automorphismCount := by
  rw [Nat.card_congr (cutEquiv G e h).toEquiv, Nat.card_eq_fintype_card,
    DecoratedStableGraph.automorphismCount_eq_card]

open Classical in
/-- An unoriented nonseparating edge contributes the extra factor two precisely
when an automorphism exchanges the two original branches. -/
theorem unorientedOrder (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (h : G.graph.ConnectedAway e) :
    Nat.card (stabilizer (Aut G) e) = (if Exchangeable G e then 2 else 1) *
      (G.cutNonseparating e h).automorphismCount := by
  rw [edge_stabilizer_order, orientedOrder G e h]

/-- The same cut group order applies to either choice of first branch. -/
theorem flagOrder (G : DecoratedStableGraph S) (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    Nat.card (stabilizer (Aut G) t) = (G.cutNonseparating t.1 h).automorphismCount := by
  obtain ⟨e, b⟩ := t
  fin_cases b
  · exact orientedOrder G e h
  · change Nat.card (stabilizer (Aut G) (e, (1 : Fin 2))) = _
    rw [← flag_stabilizers_eq G e]
    exact orientedOrder G e h

open Classical in
/-- Sum the invariant flag weights only at edges whose cut remains connected. The
orbits of those flags are weighted by the inverse automorphism order of the
actual decorated cut, with its two branch markings individually labelled. -/
theorem oriented_cut_sum {M : Type*} [AddCommGroup M] [Module ℚ M]
    (G : DecoratedStableGraph S) (f : Flag G → M)
    (hinv : ∀ a : Aut G, ∀ t, f (a • t) = f t) :
    (G.automorphismCount : ℚ)⁻¹ • (∑ t : Flag G with G.graph.ConnectedAway t.1, f t) =
      ∑ q : {q : orbitRel.Quotient (Aut G) (Flag G) // G.graph.ConnectedAway q.out.1},
        ((G.cutNonseparating q.val.out.1 q.property).automorphismCount : ℚ)⁻¹ •
          f q.val.out := by
  classical
  let w (t : Flag G) := if G.graph.ConnectedAway t.1 then f t else 0
  have hw (a : Aut G) (t : Flag G) : w (a • t) = w t := by
    have hc : G.graph.ConnectedAway (a • t).1 ↔ G.graph.ConnectedAway t.1 :=
      (a.graphIso.connectedAway_iff t.1).symm
    simp only [w, hc, hinv a t]
  rw [Finset.sum_filter, oriented_sum G w hw]
  let eligible (q : orbitRel.Quotient (Aut G) (Flag G)) := G.graph.ConnectedAway q.out.1
  let weight (q : orbitRel.Quotient (Aut G) (Flag G)) :=
    (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out
  calc
    _ = ∑ q with eligible q, weight q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : eligible q
      · simp only [if_pos hq, w, show G.graph.ConnectedAway q.out.1 from hq, ite_true, weight]
      · simp only [if_neg hq, w, show ¬ G.graph.ConnectedAway q.out.1 from hq,
          ite_false, smul_zero]
    _ = ∑ q : {q // eligible q}, weight q.val :=
      Finset.sum_subtype _ (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        weight
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (fun n : ℕ ↦ (n : ℚ)⁻¹ • f q.val.out)
        (flagOrder G q.val.out q.property)

end AxiomaticGW.GKM.GiventalCutStabilizer
