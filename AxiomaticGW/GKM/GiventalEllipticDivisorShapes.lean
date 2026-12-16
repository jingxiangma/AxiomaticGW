/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorStrata

/-! # Labelled elliptic divisor presentations

A genus-one bridge has a unique genus-one component. Ordering that component first
preserves the external marking partition and distinguishes a rational tail at every arity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticDivisorShapes
open GiventalDivisorStrata TautologicalStratum GiventalNodeFactorization

/-- Data for a labelled genus-one divisor. A separating presentation puts its elliptic
component first, including when that component carries only the attaching point. -/
inductive EllipticDivisor (S : Type) : Type 1
  | kappa
  | psi (s : S)
  | loop
  | tail {M T : Type} [Fintype M] [Fintype T] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S)

variable {S : Type} [Fintype S]

open Classical in
/-- The raw labelled stratum presented by the divisor data. -/
def EllipticDivisor.source (d : EllipticDivisor S) (st : StableArity 1 S) :
    TautologicalStratum 1 S :=
  match d with
  | .kappa => oneVertex 1 S st (Finsupp.single 1 1) (fun _ ↦ 0)
  | .psi s => oneVertex 1 S st 0 (fun t ↦ if t = s then 1 else 0)
  | .loop => (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr st)).stratum
  | @EllipticDivisor.tail _ M T _ _ h k e => (bridge (S := M) (T := T) h k).stratum.relabel e

/-- Every presentation represents a divisor, also at the smallest stable arities. -/
theorem EllipticDivisor.source_codimension (d : EllipticDivisor S) (st : StableArity 1 S) :
    (d.source st).codimension = 1 := by
  classical
  apply (codimension_eq_one_iff st _).mpr
  cases d with
  | kappa => exact .kappa 1 st
  | psi s => exact .psi 1 st s
  | loop => exact .irr 0 (StableArity.double_option_iff.mpr st)
  | tail h k e => exact .sep 1 0 e h k

private theorem partition_flip {M T : Type} (l r : ℕ)
    (e : M ⊕ T ≃ S) :
    partition r l ((Equiv.sumComm T M).trans e) = partition l r e := by
  unfold partition
  apply Sym2.eq_iff.mpr
  right
  constructor <;> apply Prod.ext
  · rfl
  · ext s
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, side, Equiv.symm_trans_apply]
    cases e.symm s <;> first | exact eq_comm | exact iff_of_true rfl rfl
  · rfl
  · ext s
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, side, Equiv.symm_trans_apply]
    cases e.symm s <;> first | exact eq_comm | exact iff_of_true rfl rfl

private theorem present_shape {g : ℕ} {x : TautologicalStratum g S} (shape : Shape S g x)
    (st : StableArity 1 S) (hg : g = 1) : ∃ d : EllipticDivisor S, d.source st = hg ▸ x := by
  cases shape with
  | kappa g hs =>
    subst g
    exact ⟨.kappa, rfl⟩
  | psi g hs s =>
    subst g
    refine ⟨.psi s, ?_⟩
    apply congrArg (oneVertex 1 S st 0)
    funext t
    by_cases h : t = s <;> simp only [h, if_true, if_false]
  | irr l h =>
    obtain rfl : l = 0 := by omega
    exact ⟨.loop, rfl⟩
  | sep l r e h k =>
    rcases (show l = 1 ∧ r = 0 ∨ l = 0 ∧ r = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨.tail h k e, rfl⟩
    · refine ⟨.tail k h ((Equiv.sumComm _ _).trans e), ?_⟩
      exact (bridge_stratum_eq_iff k h h k _ e rfl rfl).mpr (partition_flip 0 1 e)

/-- Every labelled codimension-one orbit in genus one admits an elliptic presentation. -/
theorem exists_source (st : StableArity 1 S) (x : TautologicalStratum 1 S)
    (hx : x.codimension = 1) : ∃ d : EllipticDivisor S, d.source st = x :=
  present_shape (classify st x hx) st rfl

end AxiomaticGW.GKM.GiventalEllipticDivisorShapes
