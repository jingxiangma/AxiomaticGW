/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorIndex
public import AxiomaticGW.GKM.GiventalRefinementEnumeration
public import AxiomaticGW.Tautological.DecoratedGluing

/-! # Recognizing cotangent-decorated elliptic rational tails

Strip decorations to classify the underlying labelled divisor, then pull the
powers on its two flags and external legs back to the canonical components.
-/

@[expose] public section
namespace AxiomaticGW

namespace TautologicalStratum

/-- Weighted degree of all vertex kappa decorations, invariant under graph isomorphism. -/
def kappaCodimension {g : ℕ} {S : Type} [Fintype S] (x : TautologicalStratum g S) : ℕ :=
  Quotient.liftOn x (fun G ↦ G.1.kappaCodimension) fun _ _ ⟨i⟩ ↦ i.kappaCodimension_eq

end TautologicalStratum

namespace GKM.GiventalEllipticTailCut
open GiventalNodeFactorization GiventalEllipticDivisorShapes GiventalRefinementEnumeration
open GiventalRefinementOrbits TautologicalStratum

variable {S : Type} [Fintype S]

private theorem kappa_zero (G : DecoratedStableGraph S) (hk : G.kappaCodimension = 0)
    (v : Fin G.graph.vertexCount) (j : ℕ+) : G.kappaPower v j = 0 := by
  have hv := Finset.sum_eq_zero_iff.mp hk v (Finset.mem_univ _)
  have h := Finsupp.single_le_sum (G.kappaPower v) (g := fun i p ↦ (i : ℕ) * p)
    (fun _ _ ↦ Nat.zero_le _) j
  simp only [Finsupp.sum_single_index, Nat.mul_zero, hv, Nat.le_zero] at h
  exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt j.pos)

private theorem transport_powers {M V : Type} [Fintype M] [Fintype V]
    (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (G : DecoratedStableGraph S) (hg : G.graph.totalGenus = 1) (hk : G.kappaCodimension = 0)
    (a : StableGraphCode.Iso (((bridge h k).relabel e).graph.graph) G.graph) :
    ∃ (p : Option M → ℕ) (q : Option V → ℕ),
      mk G hg = ((bridge h k).relabel e).decoratedStratum (p,q) := by
  let flag (b : Fin 2) := G.halfEdgePsiPower (a.edgeEquiv (0 : Fin 1))
    (a.branchEquiv (0 : Fin 1) b)
  let p : Option M → ℕ := Option.elim' (flag 0) (fun x ↦ G.legPsiPower (e (.inl x)))
  let q : Option V → ℕ := Option.elim' (flag 1) (fun x ↦ G.legPsiPower (e (.inr x)))
  refine ⟨p,q, Eq.symm (mk_eq_mk _ _ ⟨?_⟩)⟩
  refine { graphIso := a
           kappaPower_comm := ?_
           legPsiPower_comm := ?_
           halfEdgePsiPower_comm := ?_ }
  · intro v j
    rw [kappa_zero G hk]
    change Fin 2 at v
    fin_cases v <;> rfl
  · intro j
    obtain ⟨z,rfl⟩ := e.surjective j
    change G.legPsiPower (e z) = ((bridge h k).decoratedGraph (p,q)).legPsiPower (e.symm (e z))
    rw [Equiv.symm_apply_apply]
    cases z <;> rfl
  · intro j b
    change Fin 1 at j
    fin_cases j; fin_cases b <;> rfl

/-- The intrinsic counts recognizing a cotangent-decorated elliptic rational tail. -/
theorem decorated_tail_counts {M V : Type} [Fintype M] [Fintype V]
    (h : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (p : Option M → ℕ) (q : Option V → ℕ) :
    let x := ((bridge h k).relabel e).decoratedStratum (p,q)
    x.edgeCount = 1 ∧ x.vertexCount = 2 ∧ x.kappaCodimension = 0 := by
  refine ⟨rfl,rfl,?_⟩
  let G := ((bridge h k).relabel e).decoratedGraph (p,q)
  change G.kappaCodimension = 0
  apply Finset.sum_eq_zero
  intro v _
  change Fin 2 at v
  fin_cases v <;> rfl

/-- Every genus-one stratum with one edge, two vertices and zero kappa degree is
a labelled elliptic rational tail with arbitrary cotangent powers. -/
theorem exists_decorated_tail [DecidableEq S] (s : StableArity 1 S) (x : TautologicalStratum 1 S)
    (he : x.edgeCount = 1) (hv : x.vertexCount = 2) (hκ : x.kappaCodimension = 0) :
    ∃ (t : {t : Finset S // 2 ≤ t.card})
      (h : StableArity 1 (Option {j : S // j ∉ t.val}))
      (k : StableArity 0 (Option {j : S // j ∈ t.val}))
      (p : Option {j : S // j ∉ t.val} → ℕ) (q : Option {j : S // j ∈ t.val} → ℕ),
      x = ((bridge h k).relabel (tailEquiv t.val)).decoratedStratum (p,q) := by
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨G,hg⟩ := x
    change G.graph.edgeCount = 1 at he
    change G.graph.vertexCount = 2 at hv
    change G.kappaCodimension = 0 at hκ
    have hd : (mk (bare G.graph) hg).codimension = 1 := (bare_codimension _).trans he
    obtain ⟨i,hi⟩ := exists_index s _ hd
    have vert := congrArg TautologicalStratum.vertexCount hi
    cases i with
    | kappa | psi | loop => change 1 = G.graph.vertexCount at vert; omega
    | tail t =>
      let h : StableArity 1 (Option {j : S // j ∉ t.val}) := by
        simp only [StableArity, Fintype.card_option]; omega
      let k : StableArity 0 (Option {j : S // j ∈ t.val}) := by
        have ht := t.property
        simp only [StableArity, Fintype.card_option, Fintype.card_coe]; omega
      change ((bridge h k).relabel (tailEquiv t.val)).stratum = mk (bare G.graph) hg at hi
      obtain ⟨a⟩ := Quotient.exact hi
      exact ⟨t,h,k,transport_powers h k (tailEquiv t.val) G hg hκ a.graphIso⟩

end GKM.GiventalEllipticTailCut
end AxiomaticGW
