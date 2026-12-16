/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorShapes
public import AxiomaticGW.GKM.GiventalDivisorUnitAssembly
public import Mathlib.Tactic.DeriveFintype

/-! # A finite labelled index for the divisors of an elliptic curve

A separating divisor is indexed by exactly the labels on its rational tail. The
elliptic component can have no external markings. Two old markings on the tail
are necessary and sufficient for stability at the rational vertex.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalEllipticDivisorShapes
open GiventalDivisorStrata GiventalNodeFactorization TautologicalStratum

/-- Computable labels for the raw divisor orbits of genus one. -/
inductive EllipticDivisorIndex (S : Type)
  | kappa
  | psi (s : S)
  | loop
  | tail (marks : {t : Finset S // 2 ≤ t.card})
  deriving DecidableEq, Fintype

variable {S : Type} [Fintype S] [DecidableEq S]

/-- Markings on the elliptic component come first and the original labels are preserved. -/
def tailEquiv (t : Finset S) : {s : S // s ∉ t} ⊕ {s : S // s ∈ t} ≃ S :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ t))

/-- Use the labelled complement on the elliptic component and the subset on the rational tail. -/
def EllipticDivisorIndex.presentation : EllipticDivisorIndex S → EllipticDivisor S
  | .kappa => .kappa
  | .psi i => .psi i
  | .loop => .loop
  | .tail ⟨t, ht⟩ => .tail
    (by simp only [StableArity, Fintype.card_option]; omega)
    (by simp only [StableArity, Fintype.card_option, Fintype.card_coe]; omega) (tailEquiv t)

private def tailMarks {M T : Type} [Fintype T] (e : M ⊕ T ≃ S) : Finset S :=
  Finset.univ.map ⟨fun t ↦ e (.inr t), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩

omit [Fintype S] [DecidableEq S] in
private theorem mem_tailMarks {M T : Type} [Fintype T] (e : M ⊕ T ≃ S) (s : S) :
    s ∈ tailMarks e ↔ side e s = 1 := by
  rw [tailMarks, Finset.mem_map]
  constructor
  · rintro ⟨t, _, rfl⟩
    change Sum.elim _ _ (e.symm (e (.inr t))) = _
    rw [e.symm_apply_apply]; rfl
  · intro h
    cases he : e.symm s with
    | inl m => simp only [side, he, Sum.elim_inl, Fin.zero_ne_one] at h
    | inr t => exact ⟨t, Finset.mem_univ _, (e.symm_apply_eq.mp he).symm⟩

omit [Fintype S] in
private theorem canonical_marks (t : Finset S) : tailMarks (tailEquiv t) = t := by
  ext s
  rw [tailMarks, Finset.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩; exact j.property
  · intro hs; exact ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩

private theorem elliptic_partition {M T : Type} [Fintype T] (e : M ⊕ T ≃ S) :
    partition 1 0 e = Sym2.mk (1, (tailMarks e)ᶜ) (0, tailMarks e) := by
  unfold partition
  congr 2 <;> apply Prod.ext <;> try rfl
  · ext s
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, mem_tailMarks]
    generalize side e s = i
    fin_cases i <;> decide
  · ext s
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, mem_tailMarks]

omit [DecidableEq S] in
private theorem partition_iff_marks {M T M' T' : Type} [Fintype T] [Fintype T']
    (e : M ⊕ T ≃ S) (f : M' ⊕ T' ≃ S) :
    partition 1 0 e = partition 1 0 f ↔ tailMarks e = tailMarks f := by
  classical
  rw [elliptic_partition, elliptic_partition, Sym2.eq_iff]
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩)
    · exact congrArg Prod.snd h
    · exact (Nat.one_ne_zero (congrArg Prod.fst h)).elim
  · rintro h
    exact Or.inl ⟨congrArg (fun t : Finset S ↦ (1, tᶜ)) h, congrArg (Prod.mk 0) h⟩

omit [DecidableEq S] in
private theorem smooth_injective (st : StableArity 1 S) :
    Function.Injective (fun t : Option S ↦ (t.elim EllipticDivisor.kappa EllipticDivisor.psi).source
      st) := by
  classical
  have he : (fun t : Option S ↦ (t.elim EllipticDivisor.kappa EllipticDivisor.psi).source st) =
      GiventalDivisorUnit.smoothShape st := by
    funext t
    cases t with
    | none => rfl
    | some i =>
      apply congrArg (oneVertex 1 S st 0)
      funext j
      by_cases h : j = i <;> simp only [h, if_true, if_false]
  rw [he]
  exact GiventalDivisorUnit.smoothShape_injective st

/-- Each index represents a distinct labelled stratum orbit. -/
theorem EllipticDivisorIndex.source_injective (st : StableArity 1 S) :
    Function.Injective (fun i : EllipticDivisorIndex S ↦ i.presentation.source st) := by
  intro a b he
  have edge := congrArg TautologicalStratum.edgeCount he
  have vert := congrArg TautologicalStratum.vertexCount he
  cases a <;> cases b <;> try rfl
  all_goals try exact ((by decide : (1 : ℕ) ≠ 0) edge).elim
  all_goals try exact ((by decide : (0 : ℕ) ≠ 1) edge).elim
  all_goals try exact ((by decide : (1 : ℕ) ≠ 2) vert).elim
  all_goals try exact ((by decide : (2 : ℕ) ≠ 1) vert).elim
  case kappa.psi j => cases smooth_injective st (a₁ := none) (a₂ := some j) he
  case psi.kappa i => cases smooth_injective st (a₁ := some i) (a₂ := none) he
  case psi.psi i j =>
    exact congrArg _ (Option.some.inj (smooth_injective st (a₁ := some i) (a₂ := some j) he))
  case tail.tail t u =>
    apply congrArg EllipticDivisorIndex.tail
    apply Subtype.ext
    rw [← canonical_marks t.1, ← canonical_marks u.1, ← partition_iff_marks]
    exact (bridge_stratum_eq_iff _ _ _ _ (tailEquiv t.1) (tailEquiv u.1) rfl rfl).mp he

/-- Every divisor orbit occurs in the finite index. -/
theorem exists_index (st : StableArity 1 S) (x : TautologicalStratum 1 S) (hx : x.codimension = 1) :
    ∃ i : EllipticDivisorIndex S, i.presentation.source st = x := by
  obtain ⟨d, rfl⟩ := exists_source st x hx
  cases d with
  | kappa => exact ⟨.kappa,rfl⟩
  | psi i => exact ⟨.psi i,rfl⟩
  | loop => exact ⟨.loop,rfl⟩
  | @tail M T _ _ h k e =>
    have hcard : 2 ≤ (tailMarks e).card := by
      simp only [tailMarks, Finset.card_map, Finset.card_univ]
      simp only [StableArity, Fintype.card_option, Nat.mul_zero, zero_add] at k
      omega
    refine ⟨.tail ⟨tailMarks e, hcard⟩, ?_⟩
    apply (bridge_stratum_eq_iff _ _ h k (tailEquiv (tailMarks e)) e rfl rfl).mpr
    exact (partition_iff_marks _ _).mpr (canonical_marks _)

/-- Equivalence with the existing quotient enumeration. The forward map sends the finite
index to its labelled graph. Its inverse chooses the unique index representing that orbit. -/
noncomputable def EllipticDivisorIndex.equivDivisors (st : StableArity 1 S) :
    EllipticDivisorIndex S ≃ ↥(divisors S 1) := by
  let orbit (i : EllipticDivisorIndex S) : ↥(divisors S 1) :=
    ⟨i.presentation.source st, (mem_divisors st _).mpr
      ((codimension_eq_one_iff st _).mp (i.presentation.source_codimension st))⟩
  apply Equiv.ofBijective orbit
  constructor
  · intro i j h
    exact EllipticDivisorIndex.source_injective st (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := exists_index st x ((codimension_eq_one_iff st x).mpr
      ((mem_divisors st x).mp hx))
    exact ⟨i, Subtype.ext hi⟩

/-- Sum any orbit function using only the finite index of markings and tail subsets. -/
theorem sum_divisors_eq_index {M : Type*} [AddCommMonoid M] (st : StableArity 1 S)
    (f : TautologicalStratum 1 S → M) :
    (∑ x ∈ divisors S 1, f x) = ∑ i : EllipticDivisorIndex S, f (i.presentation.source st) := by
  rw [← Finset.sum_coe_sort]
  exact ((EllipticDivisorIndex.equivDivisors st).sum_comp (fun x ↦ f x.1)).symm

end AxiomaticGW.GKM.GiventalEllipticDivisorShapes
