/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceSeparatingConvolution
public import AxiomaticGW.GKM.GiventalEllipticTailCoefficients
public import AxiomaticGW.GKM.GiventalEllipticHandleEvaluation

/-! # The separating cut of the twice-marked elliptic curve

The trivalent rational component has dimension zero. On the one-marked
elliptic component only the fundamental class, κ₁, the cotangent at the
node, and the ordered loop survive. The loop keeps the graph symmetry
factor already present in its coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open TautologicalStratum GiventalGraphAction GiventalDivisorStrata GiventalEllipticDivisorShapes
open GiventalEllipticTwoFrame (handleStable)
open GiventalNodeFactorization (loop)
open GiventalEllipticTailCoefficients (contracted)
open StableArity (zero_option_fin_two)
open scoped TensorProduct

/-- The four columns through dimension one on the elliptic component
with the node as its only marking. -/
theorem handle_sum {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : TautologicalStratum 1 (Option (Fin 0)) → M)
    (hf : ∀ x, 1 < x.codimension → f x = 0) :
    ∑ x ∈ boundedStrata (Option (Fin 0)) 1 n, f x =
      f (fundamental 1 _ handleStable) + f (kappaGenerator 1 _ handleStable 1) +
      f (oneVertex 1 _ handleStable 0 (Pi.single none 1)) +
      f (loop (StableArity.double_option_iff.mpr handleStable)).stratum := by
  classical
  let t := fundamental 1 _ handleStable
  let d := divisors (Option (Fin 0)) 1
  have mem (x) : x ∈ d ↔ x.codimension = 1 :=
    (mem_divisors handleStable x).trans (codimension_eq_one_iff handleStable x).symm
  have ht : t ∉ d := by
    rw [mem, show t.codimension = 0 from fundamental_codimension ..]
    decide
  have sub : insert t d ⊆ boundedStrata (Option (Fin 0)) 1 n := by
    intro x hx
    apply (mem_boundedStrata ..).mpr
    rcases Finset.mem_insert.mp hx with rfl | hd
    · exact (fundamental_codimension ..).trans_le (Nat.zero_le _)
    · exact ((mem x).mp hd).trans_le hn
  have vanish (x) (_ : x ∈ boundedStrata (Option (Fin 0)) 1 n) (hx : x ∉ insert t d) :
      f x = 0 := by
    apply hf
    apply lt_of_not_ge
    intro h
    apply hx
    rw [Finset.mem_insert, mem]
    exact (Nat.lt_or_eq_of_le h).imp_left fun h0 ↦
      Factors.eq_fundamental_of_codimension_zero handleStable x (Nat.le_of_lt_succ h0)
  rw [← Finset.sum_subset sub vanish, Finset.sum_insert ht, sum_divisors_eq_index handleStable]
  have indices : (Finset.univ : Finset (EllipticDivisorIndex (Option (Fin 0)))) =
      {.kappa, .psi none, .loop} := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    cases i with
    | kappa => exact Or.inl rfl
    | psi j => exact Or.inr (Or.inl (congrArg _ (Subsingleton.elim j none)))
    | loop => exact Or.inr (Or.inr rfl)
    | tail t =>
      have h := t.property.trans (Finset.card_le_univ t.val)
      norm_num [Fintype.card_option] at h
  rw [indices, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · change f t + (f (kappaGenerator 1 _ handleStable 1) +
      (f ((EllipticDivisor.psi none).source handleStable) +
        f (loop (StableArity.double_option_iff.mpr handleStable)).stratum)) = _
    rw [GiventalEllipticHandleEvaluation.oldSource, ← add_assoc, ← add_assoc]
  · simp only [Finset.mem_singleton, reduceCtorEq, not_false_eq_true]
  · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true]

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}

/-- The full separating contraction reduces to four class-valued terms.
Both tensor factors retain their original labels, with both node flags
at `none`. The requested curve is extracted after contraction. -/
theorem ellipticTail_cut (c : GiventalNovikovJet.Certified D E n g h R T) (hn : 1 ≤ n)
    (β : B) (hb : β ∈ D.bounded E) (E1 : StrataRealization C 1 (Option (Fin 0)))
    (hE1 : E1.map (StrataModule.basis (fundamental 1 _ handleStable)) = 1)
    (U : StrataRealization C 0 (Option (Fin 2)))
    (hU : U.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1)
    (a : Fin 2 → ι → NovikovSeries D K) :
    separatingCut c β hb E1 U
      (a ∘ (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2) ∘ Sum.inl)
      (a ∘ (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2) ∘ Sum.inr) =
      coeffAt ⟨β, hb⟩ (contracted c a (fundamental 1 _ handleStable)) •
        ((1 : C.H 1 (Option (Fin 0))) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2)))) +
      coeffAt ⟨β, hb⟩ (contracted c a (kappaGenerator 1 _ handleStable 1)) •
        (E1.map (StrataModule.basis (kappaGenerator 1 _ handleStable 1)) ⊗ₜ[K] 1) +
      coeffAt ⟨β, hb⟩ (contracted c a (oneVertex 1 _ handleStable 0 (Pi.single none 1))) •
        (E1.map (StrataModule.basis (oneVertex 1 _ handleStable 0 (Pi.single none 1))) ⊗ₜ[K] 1) +
      coeffAt ⟨β, hb⟩ (contracted c a
        (loop (StableArity.double_option_iff.mpr handleStable)).stratum) •
        (E1.map (StrataModule.basis (loop (StableArity.double_option_iff.mpr handleStable)).stratum)
          ⊗ₜ[K] 1) := by
  classical
  let t := fundamental 0 _ zero_option_fin_two
  have ht {dec : DecidableEq (Option (Fin 2))} : t ∈ boundedStrata (Option (Fin 2)) 0 n :=
    (mem_boundedStrata ..).mpr ((fundamental_codimension ..).trans_le (Nat.zero_le _))
  let f (x : TautologicalStratum 1 (Option (Fin 0))) :=
    coeffAt ⟨β, hb⟩ (contracted c a x) •
      (E1.map (StrataModule.basis x) ⊗ₜ[K] (1 : C.H 0 (Option (Fin 2))))
  have vanish (x) (hx : 1 < x.codimension) : f x = 0 := by
    have high : StableArity.dimension 1 (Option (Fin 0)) < x.codimension := by
      simpa only [StableArity.dimension, Fintype.card_option, Fintype.card_fin] using hx
    unfold f
    rw [C.eq_zero_of_dimension_lt 1 _ handleStable _ _ (E1.map_basis_degree x) high,
      TensorProduct.zero_tmul, smul_zero]
  unfold separatingCut
  refine Eq.trans (Finset.sum_congr rfl (g := f) ?_) ?_
  · intro x _
    rw [Finset.sum_eq_single_of_mem t ht]
    · unfold t
      rw [hU]
      rfl
    · intro y _ hy
      have high : StableArity.dimension 0 (Option (Fin 2)) < y.codimension := by
        norm_num only [StableArity.dimension, Fintype.card_option, Fintype.card_fin]
        exact lt_of_not_ge fun h ↦ hy (Factors.eq_fundamental_of_codimension_zero _ y h)
      rw [C.eq_zero_of_dimension_lt 0 _ zero_option_fin_two _ _ (U.map_basis_degree y) high,
        TensorProduct.tmul_zero, smul_zero]
  · let labelEq : DecidableEq (Option (Fin 0)) := inferInstance
    have enumeration {dec : DecidableEq (Option (Fin 0))} :
        @boundedStrata (Option (Fin 0)) _ dec 1 n = @boundedStrata _ _ labelEq 1 n :=
      congrArg (fun d ↦ @boundedStrata (Option (Fin 0)) _ d 1 n) (Subsingleton.elim _ _)
    rw [enumeration, handle_sum hn f vanish]
    unfold f
    rw [hE1]

end AxiomaticGW.GKM.GiventalNovikovGraphAction
