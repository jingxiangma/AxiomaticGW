/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSharedEdgeRealization

/-! # The shared node in the ordered pullback of the raw loop divisor

The two incidence identifications exchange the branches of the submitted loop.
For the fundamental insertion their decorations agree. The refinement enumerator
therefore contributes twice the negative of each branch cotangent on the ordered cut.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleSelfNormal

open GiventalNodeFactorization GiventalBoundaryType GiventalRefinementOrbits
open GiventalRefinementEnumeration GiventalRefinementPacket GiventalRefinementTerms
open GiventalRefinementDecoration GiventalCorollaHandleRealization GiventalRefinementTransport
open GiventalSharedEdgeExpansion GiventalSharedEdgeRealization
variable {g : ℕ} {S : Type} [Fintype S] (s : StableArity (g + 1) S)

/-- The raw graph obtained by gluing the two new labels of the fundamental corolla. -/
abbrev loopGraph : DecoratedStableGraph S := (loop (StableArity.double_option_iff.mpr s)).graph

private theorem half_zero (j : Fin 1) (b : Fin 2) : (loopGraph s).halfEdgePsiPower j b = 0 := by
  fin_cases j; fin_cases b <;> rfl

attribute [local instance] StableGraphCode.isoFintype

/-- All incidence automorphisms preserve the undecorated insertion, so both orders
of the two branches occur in the shared-edge expansion. -/
theorem card_identifications :
    Fintype.card ((loopGraph s).graph.Iso (OrderedBoundary.handle s).graph) = 2 := by
  let D := loopGraph s
  letI := DecoratedStableGraph.isoFintype D D
  let e : D.graph.Iso (OrderedBoundary.handle s).graph ≃ D.Iso D := {
    toFun i := {
      graphIso := i
      halfEdgePsiPower_comm := fun j b ↦ (half_zero s _ _).trans (half_zero s j b).symm
      legPsiPower_comm := fun _ ↦ rfl
      kappaPower_comm := fun _ _ ↦ rfl }
    invFun i := i.graphIso
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Fintype.card_congr e).trans
    ((DecoratedStableGraph.automorphismCount_eq_card D).symm.trans (loop_automorphisms _))

private theorem exponents_zero (i : (loopGraph s).graph.Iso (OrderedBoundary.handle s).graph) :
    exponents (H := loopGraph s) (OrderedBoundary.handle s) i = 0 := by
  have h : indices (loopGraph s) = 0 := by
    ext z
    cases z with
    | leg j => exact indices_leg (loopGraph s) j
    | flag t => exact (indices_flag (loopGraph s) t).trans (half_zero s t.1 t.2)
    | kappa v j => exact indices_kappa (loopGraph s) v j
  rw [exponents, h]
  exact Finsupp.mapDomain_zero

/-- Marked one-loop graph carrying a single cotangent on branch b.
The marked flag remains branch zero, even when the power is on branch one. -/
def branchTerm (b : Fin 2) : MarkedClass S :=
  let B := OrderedBoundary.handle s
  term (graph s) (B.edge, B.first) (Finsupp.single (.flag (B.edge, b)) 1)

private theorem signed (i : (loopGraph s).graph.Iso (OrderedBoundary.handle s).graph) :
    let B := OrderedBoundary.handle s
    signedExcess (H := loopGraph s) B i (B.edge, B.first) =
      -(Finsupp.single (branchTerm s 0) 1 + Finsupp.single (branchTerm s 1) 1) := by
  dsimp only
  rw [signedExcess, exponents_zero, zero_add, zero_add]
  rfl

/-- The two ordered flag decorations are distinct in the quotient of marked graphs. -/
theorem branchTerm_injective : Function.Injective (branchTerm s) := by
  intro b c h
  have he := GiventalCorollaGeometricExpansion.term_injective (OrderedBoundary.handle s) h
  exact congrArg Prod.snd (Variable.flag.inj (Finsupp.single_left_injective Nat.one_ne_zero he))

/-- The two raw signed contributions on the ordered normalization. -/
def normal : MarkedClass S →₀ ℚ :=
  Finsupp.single (branchTerm s 0) (-2) + Finsupp.single (branchTerm s 1) (-2)

/-- Either choice of branch gives coefficient minus two in the shared-node summand. -/
theorem normal_branch (b : Fin 2) : normal s (branchTerm s b) = -2 := by
  classical
  have h : branchTerm s 0 ≠ branchTerm s 1 :=
    fun e ↦ Fin.zero_ne_one (branchTerm_injective s e)
  fin_cases b
  · change normal s (branchTerm s 0) = _
    rw [normal, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h, add_zero]
  · change normal s (branchTerm s 1) = _
    rw [normal, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h.symm,
      zero_add]

/-- The two identifications of the input loop give the ordered shared-node excess. -/
theorem sum_identifications :
    let B := OrderedBoundary.handle s
    (∑ i : (loopGraph s).graph.Iso B.graph,
      signedExcess (H := loopGraph s) B i (B.edge, B.first)) = normal s := by
  classical
  dsimp only
  simp only [signed, Finset.sum_const, Finset.card_univ, card_identifications, two_nsmul]
  rw [normal, show (-2 : ℚ) = -1 + -1 by norm_num, Finsupp.single_add, Finsupp.single_add,
    Finsupp.single_neg, Finsupp.single_neg]
  abel

/-- Actual raw contribution from the unique common one-edge incidence. -/
theorem shared_numbered :
    let B := OrderedBoundary.handle s
    ((loopGraph s).automorphismCount : ℚ) • numbered (graph s) (loopGraph s) B = normal s := by
  dsimp only
  rw [raw_numbered_eq_sum _ (show 0 < 1 by decide), sum_identifications]

open Classical in
/-- The complete raw loop expansion, with all remaining terms confined to transverse
two-edge incidences. Their normalization includes the input automorphism factor two. -/
theorem rawBasis_self :
    let D := loopGraph s
    let B := OrderedBoundary.handle s
    rawBasis (loop (StableArity.double_option_iff.mpr s)).stratum B =
      normal s + (2 : ℚ) • ∑ x ∈ (candidates D).filter (fun x ↦ x.edgeCount = 2),
        coefficient x D B := by
  let D := loopGraph s
  let B := OrderedBoundary.handle s
  have aux {h : ℕ} (hg : D.graph.totalGenus = h) :
      rawBasis (TautologicalStratum.mk D hg) B =
        normal s + (2 : ℚ) • ∑ x ∈ (candidates D).filter (fun x ↦ x.edgeCount = 2),
          coefficient x D B := by
    subst h
    rw [rawBasis_eq_shared_add_transverse B (by rfl) rfl, sum_identifications,
      loop_automorphisms, Nat.cast_ofNat]
  exact aux _

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
  (Z : StrataRealization C g (Option (Option S)))

private theorem extend_add (x y : MarkedClass S →₀ ℚ) :
    extend K (x + y) = extend K x + extend K y := by
  ext q
  simp only [extend_apply, Finsupp.add_apply, map_add]

/-- Cutting and realizing the raw shared-node summand gives minus twice each
new cotangent. Only unit normalization and compatibility with leg psi are used. -/
theorem realize_normal (P : PsiClasses C)
    (hp : Z.LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental g _ (StableArity.double_option_iff.mpr s))) = 1) :
    let ψ := P.psi g (Option (Option S)) (StableArity.double_option_iff.mpr s)
    GiventalRefinementHandleRealization.realize Z (extend K (normal s)) =
      (-2 : K) • (ψ none + ψ (some none)) := by
  classical
  let B := OrderedBoundary.handle s
  let i := StableGraphCode.Iso.refl (loopGraph s).graph
  let excess := signedExcess (H := loopGraph s) B i (B.edge, B.first)
  have both : normal s = excess + excess := by
    rw [← sum_identifications]
    simp only [signed, Finset.sum_const, Finset.card_univ, card_identifications, two_nsmul,
      excess, B]
  have unit : handleSide s 0 = TautologicalStratum.fundamental g _
      (StableArity.double_option_iff.mpr s) := by
    unfold handleSide TautologicalStratum.fundamental
    congr 1
    · ext j; rfl
    · funext a; rcases a with _ | (_ | a) <;> rfl
  have value := handle_psi (D := loopGraph s) s Z P hp i
  dsimp only at value ⊢
  rw [exponents_zero, unit, h₁, one_mul] at value
  rw [both, extend_add, map_add, show GiventalRefinementHandleRealization.realize Z
    (extend K excess) = _ from value, neg_smul, two_smul]
  abel

open Classical in
/-- On the full formal pullback, the remaining realization is the ordered cut
of the original enumerator restricted to its two-edge candidates. -/
theorem realize_rawBasis (P : PsiClasses C)
    (hp : Z.LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental g _ (StableArity.double_option_iff.mpr s))) = 1) :
    let D := loopGraph s
    let B := OrderedBoundary.handle s
    let ψ := P.psi g (Option (Option S)) (StableArity.double_option_iff.mpr s)
    GiventalRefinementHandleRealization.realize Z
      (extend K (rawBasis (loop (StableArity.double_option_iff.mpr s)).stratum B)) =
      (-2 : K) • (ψ none + ψ (some none)) +
        GiventalRefinementHandleRealization.realize Z (extend K ((2 : ℚ) •
          ∑ x ∈ (candidates D).filter (fun x ↦ x.edgeCount = 2), coefficient x D B)) := by
  dsimp only
  rw [rawBasis_self, extend_add, map_add, realize_normal s Z P hp h₁]

end AxiomaticGW.GKM.GiventalHandleSelfNormal
