/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.GraphIsomorphisms
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

/-! # Automorphism weights for marked edges and oriented edges

An automorphism fixes all external markings and preserves all kappa and psi decorations.
It acts on an edge through its edge permutation and on a flag also through its branch
permutation. The orbit sums below therefore count symmetries of the decorated graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNodeOrbits
open MulAction

variable {S : Type} [Fintype S]

/-- Actual decoration-preserving automorphisms, composed as permutations. -/
abbrev Aut (G : DecoratedStableGraph S) := G.Iso G

instance autGroup (G : DecoratedStableGraph S) : Group (Aut G) where
  one := DecoratedStableGraph.Iso.refl G
  mul a b := b.trans a
  inv a := a.symm
  mul_assoc _ _ _ := rfl
  one_mul a := by
    apply DecoratedStableGraph.Iso.ext
    exact StableGraphCode.Iso.ext rfl rfl rfl
  mul_one a := by
    apply DecoratedStableGraph.Iso.ext
    exact StableGraphCode.Iso.ext rfl rfl rfl
  inv_mul_cancel a := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · exact Equiv.ext a.graphIso.vertexEquiv.symm_apply_apply
    · exact Equiv.ext a.graphIso.edgeEquiv.symm_apply_apply
    · funext e
      apply Equiv.ext
      intro b
      change (a.graphIso.branchEquiv (a.graphIso.edgeEquiv.symm (a.graphIso.edgeEquiv e))).symm
        (a.graphIso.branchEquiv e b) = b
      simp only [Equiv.symm_apply_apply]

instance autFintype (G : DecoratedStableGraph S) : Fintype (Aut G) :=
  DecoratedStableGraph.isoFintype G G

/-- Marking an unoriented edge retains the full permutation of its two branches. -/
instance edgeAction (G : DecoratedStableGraph S) : MulAction (Aut G) (Fin G.graph.edgeCount) where
  smul a e := a.graphIso.edgeEquiv e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- An oriented edge is an edge together with its chosen first branch. -/
abbrev Flag (G : DecoratedStableGraph S) := Fin G.graph.edgeCount × Fin 2

instance flagAction (G : DecoratedStableGraph S) : MulAction (Aut G) (Flag G) where
  smul a t := (a.graphIso.edgeEquiv t.1, a.graphIso.branchEquiv t.1 t.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

open Classical in
/-- Summing labelled occurrences with their group weight equals summing orbit representatives
with their stabilizer weights. -/
theorem weighted_orbits (H X : Type*) [Group H] [Fintype H] [Fintype X] [MulAction H X]
    (f : X → M) (hinv : ∀ a : H, ∀ x, f (a • x) = f x) :
    (Fintype.card H : ℚ)⁻¹ • ∑ x, f x =
      ∑ q : orbitRel.Quotient H X, (Nat.card (stabilizer H q.out) : ℚ)⁻¹ • f q.out := by
  classical
  let Z := orbitRel.Quotient H X
  have hs : ∑ x, f x = ∑ q : Z, (Fintype.card (orbit H q.out) : ℚ) • f q.out := by
    calc
      _ = ∑ t : Σ q : Z, orbit H q.out, f t.2.val :=
        Fintype.sum_equiv (selfEquivSigmaOrbits H X) _ _ (fun _ ↦ rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro q _
        have hw (x : orbit H q.out) : f x.val = f q.out := by
          obtain ⟨a, ha⟩ := x.property
          rw [← ha, hinv]
        simp only [hw, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hs, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [smul_smul, Nat.card_eq_fintype_card]
  congr 1
  letI : Nonempty (orbit H q.out) := ⟨⟨q.out, mem_orbit_self _⟩⟩
  have ho : (Fintype.card (orbit H q.out) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : (Fintype.card (stabilizer H q.out) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← card_orbit_mul_card_stabilizer_eq_card_group H q.out, Nat.cast_mul]
  field_simp

open Classical in
/-- Oriented marked occurrences have weight the inverse order of their flag stabilizer. -/
theorem oriented_sum (G : DecoratedStableGraph S) (f : Flag G → M)
    (h : ∀ a : Aut G, ∀ t, f (a • t) = f t) :
    (G.automorphismCount : ℚ)⁻¹ • ∑ t, f t =
      ∑ q : orbitRel.Quotient (Aut G) (Flag G),
        (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out := by
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  exact weighted_orbits (Aut G) _ f h

open Classical in
/-- Unoriented marked occurrences instead use the edge stabilizer. -/
theorem unoriented_sum (G : DecoratedStableGraph S) (f : Fin G.graph.edgeCount → M)
    (h : ∀ a : Aut G, ∀ e, f (a • e) = f e) :
    (G.automorphismCount : ℚ)⁻¹ • ∑ e, f e =
      ∑ q : orbitRel.Quotient (Aut G) (Fin G.graph.edgeCount),
        (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out := by
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  exact weighted_orbits (Aut G) _ f h

/-- The underlying edge remains fixed while its stabilizer acts on the two branches. -/
instance branchAction (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    MulAction (stabilizer (Aut G) e) (Fin 2) where
  smul a b := a.val.graphIso.branchEquiv e b
  one_smul _ := rfl
  mul_smul a b t := by
    change a.val.graphIso.branchEquiv (b.val.graphIso.edgeEquiv e)
      (b.val.graphIso.branchEquiv e t) = _
    rw [show b.val.graphIso.edgeEquiv e = e from b.property]
    rfl

/-- A flag stabilizer is exactly the subgroup of the edge stabilizer fixing that branch. -/
def branchStabilizerEquiv (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) (b : Fin 2) :
    stabilizer (stabilizer (Aut G) e) b ≃ stabilizer (Aut G) (e, b) where
  toFun a := ⟨a.val.val, Prod.ext a.val.property a.property⟩
  invFun a := ⟨⟨a.val, congrArg Prod.fst a.property⟩, congrArg Prod.snd a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An edge is exchangeable exactly when its two orientations represent the same marked orbit. -/
def Exchangeable (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) : Prop :=
  (e, (1 : Fin 2)) ∈ orbit (Aut G) (e, (0 : Fin 2))

theorem exchangeable_iff (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    Exchangeable G e ↔
      ∃ a : Aut G, a.graphIso.edgeEquiv e = e ∧ a.graphIso.branchEquiv e 0 = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
  · rintro ⟨a, he, hb⟩
    exact ⟨a, Prod.ext he hb⟩

/-- The two orientations give the same isomorphism class precisely in the exchangeable case. -/
theorem orientations_eq_iff (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    (Quotient.mk'' (e, (1 : Fin 2)) : orbitRel.Quotient (Aut G) (Flag G)) =
      Quotient.mk'' (e, (0 : Fin 2)) ↔ Exchangeable G e :=
  Quotient.eq''.trans orbitRel_apply

/-- Unequal branch cotangent decorations prohibit a swap, even for a geometric loop. -/
theorem not_exchangeable_of_unequal_powers (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount)
    (hne : G.halfEdgePsiPower e 1 ≠ G.halfEdgePsiPower e 0) : ¬ Exchangeable G e := by
  intro h
  obtain ⟨a, he, hb⟩ := (exchangeable_iff G e).mp h
  exact hne (by simpa only [he, hb] using a.halfEdgePsiPower_comm e 0)

open Classical in
private theorem branchOrbit_card (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    Nat.card (orbit (stabilizer (Aut G) e) (0 : Fin 2)) = if Exchangeable G e then 2 else 1 := by
  have hs : (1 : Fin 2) ∈ orbit (stabilizer (Aut G) e) (0 : Fin 2) ↔ Exchangeable G e := by
    rw [exchangeable_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.val, a.property, ha⟩
    · rintro ⟨a, he, hb⟩
      exact ⟨⟨a, he⟩, hb⟩
  by_cases h : Exchangeable G e
  · have he : orbit (stabilizer (Aut G) e) (0 : Fin 2) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      fin_cases b
      · exact mem_orbit_self _
      · exact hs.mpr h
    rw [if_pos h, he, Nat.card_congr (Equiv.Set.univ (Fin 2)), Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · have he : orbit (stabilizer (Aut G) e) (0 : Fin 2) = {0} := by
      ext b
      fin_cases b
      · exact iff_of_true (mem_orbit_self _) rfl
      · exact iff_of_false (fun hb ↦ h (hs.mp hb)) (by decide)
    simp [h, he]

open Classical in
/-- Exactly a factor of two is lost by marking an orientation when a branch swap exists.
Otherwise the marked and unmarked edge stabilizers have the same order. -/
theorem edge_stabilizer_order (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    Nat.card (stabilizer (Aut G) e) =
      (if Exchangeable G e then 2 else 1) * Nat.card (stabilizer (Aut G) (e, (0 : Fin 2))) := by
  rw [← Nat.card_congr (branchStabilizerEquiv G e 0), ← branchOrbit_card]
  simp only [Nat.card_eq_fintype_card]
  exact (card_orbit_mul_card_stabilizer_eq_card_group (stabilizer (Aut G) e) (0 : Fin 2)).symm

/-- Preserving either of two branches preserves both, even for an exchangeable edge. -/
theorem flag_stabilizers_eq (G : DecoratedStableGraph S) (e : Fin G.graph.edgeCount) :
    stabilizer (Aut G) (e, (0 : Fin 2)) = stabilizer (Aut G) (e, (1 : Fin 2)) := by
  have hperm : ∀ p : Fin 2 ≃ Fin 2, p 0 = 0 ↔ p 1 = 1 := by decide +kernel
  ext a
  change (a.graphIso.edgeEquiv e, a.graphIso.branchEquiv e 0) = (e, 0) ↔
    (a.graphIso.edgeEquiv e, a.graphIso.branchEquiv e 1) = (e, 1)
  simp only [Prod.mk.injEq, hperm]

open Classical in
/-- For a branch-symmetric weight, counting oriented orbits doubles the unoriented count,
including edges whose two choices already belong to a single orbit. -/
theorem symmetric_orbits (G : DecoratedStableGraph S) (f : Fin G.graph.edgeCount → M)
    (h : ∀ a : Aut G, ∀ e, f (a • e) = f e) :
    ∑ q : orbitRel.Quotient (Aut G) (Flag G),
      (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out.1 =
    (2 : ℚ) • ∑ q : orbitRel.Quotient (Aut G) (Fin G.graph.edgeCount),
      (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out := by
  have hf : ∀ a : Aut G, ∀ t : Flag G, f ((a • t).1) = f t.1 := fun a t ↦ h a t.1
  rw [← oriented_sum G (fun t ↦ f t.1) hf, ← unoriented_sum G f h]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib, smul_add, two_smul]

open Classical in
/-- Explicit flag weights which agree on reversed branches descend to the unoriented formula. -/
theorem symmetric_flags (G : DecoratedStableGraph S) (f : Flag G → M)
    (hinv : ∀ a : Aut G, ∀ t, f (a • t) = f t)
    (hswap : ∀ e, f (e, 0) = f (e, 1)) :
    ∑ q : orbitRel.Quotient (Aut G) (Flag G),
      (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f q.out =
    (2 : ℚ) • ∑ q : orbitRel.Quotient (Aut G) (Fin G.graph.edgeCount),
      (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • f (q.out, 0) := by
  have hflag (t : Flag G) : f t = f (t.1, 0) := by
    obtain ⟨e, b⟩ := t
    fin_cases b
    · rfl
    · exact (hswap e).symm
  have he (a : Aut G) (e : Fin G.graph.edgeCount) : f (a • e, 0) = f (e, 0) :=
    (hflag (a • (e, (0 : Fin 2)))).symm.trans (hinv a _)
  convert! symmetric_orbits G (fun e ↦ f (e, 0)) he using 1
  exact Finset.sum_congr rfl fun q _ ↦ congrArg (_ • ·) (hflag q.out)

open Classical in
/-- After summing vertex colours, covariance under the actual vertex permutation suffices to
apply the marked-orbit formula. The summand itself may depend on the ordered cut flag. -/
theorem colored_orbits {ι : Type*} [Fintype ι] (G : DecoratedStableGraph S)
    (f : Flag G → (Fin G.graph.vertexCount → ι) → M)
    (h : ∀ a : Aut G, ∀ t c, f (a • t) c = f t (c ∘ a.graphIso.vertexEquiv)) :
    (G.automorphismCount : ℚ)⁻¹ • ∑ t, ∑ c, f t c =
      ∑ q : orbitRel.Quotient (Aut G) (Flag G),
        (Nat.card (stabilizer (Aut G) q.out) : ℚ)⁻¹ • ∑ c, f q.out c := by
  apply oriented_sum G
  intro a t
  apply Fintype.sum_equiv (Equiv.arrowCongr a.graphIso.vertexEquiv.symm (Equiv.refl ι))
  exact h a t

end AxiomaticGW.GKM.GiventalNodeOrbits
