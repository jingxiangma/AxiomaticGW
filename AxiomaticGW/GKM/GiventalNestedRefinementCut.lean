/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNestedRefinementPath
public import AxiomaticGW.GKM.GiventalRefinementSeparatingRealization

/-! # The cut of the rational-subtail refinement -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNestedRefinement
open GiventalBoundaryContraction GiventalBoundaryType GiventalRefinementOrbits
open GiventalRefinementSeparatingRealization GiventalRefinementPacket
open scoped TensorProduct
variable {M X S U : Type} [Fintype M] [Fintype X] [Fintype S] [Fintype U] {g : ℕ}
variable (m : StableArity g (Option M)) (k : StableArity 0 (Option U)) (e : M ⊕ X ≃ S)
variable [Nonempty X]

/-- The ordered cut separates the main and intervening components from the inner tail. -/
theorem pathSplit : left (innerBoundary m k e) ≠ right (innerBoundary m k e) :=
  (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one)

/-- The factor cut off on the second branch is the fundamental stratum on the inner tail. -/
theorem rightFundamental :
    (pair (innerBoundary m k e) (pathSplit m k e) (pathBoundary m k e)).2 =
      TautologicalStratum.fundamental _ _ (factor_stable (innerBoundary m k e) (pathSplit m k e)
        (Equiv.swap 0 1 (innerBoundary m k e).first)) := by
  let B := innerBoundary m k e
  let G := bare (path m k e)
  let f := pathBoundary m k e
  let P := partition B f (pathSplit m k e)
  have side (v : Fin 3) : P.side v = 1 ↔ innerVertex v = 1 :=
    side_fiber B f P 1 (w := (1 : Fin 2)) rfl _
  have single (v : P.Vertex 1) : v.val = (2 : Fin 3) :=
    (by decide +kernel : ∀ i : Fin 3, innerVertex i = 1 → i = 2) v.val ((side _).mp v.property)
  have hv : Fintype.card (P.Vertex 1) = 1 := Fintype.card_eq_one_iff.mpr
    ⟨⟨(2 : Fin 3), (side _).mpr rfl⟩, fun v ↦ Subtype.ext (single v)⟩
  have he : Fintype.card (P.Edge 1) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun j ↦ ?_⟩
    have x := (side _).mp j.property
    have h := j.val.property
    generalize hj : j.val.val = a at x h
    change Fin 2 at a
    fin_cases a
    · exact Fin.zero_ne_one x
    · exact h rfl
  apply Quotient.sound
  refine ⟨{
    graphIso := {
      vertexEquiv := finCongr hv
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun j _ ↦ Fin.elim0 (finCongr he j)
      genus_comm := fun v ↦ ?_ }
    kappaPower_comm := fun _ _ ↦ rfl
    legPsiPower_comm := ?_
    halfEdgePsiPower_comm := fun j _ ↦ Fin.elim0 (finCongr he j) }⟩
  · change 0 = (path m k e).genus ((P.vertices 1).symm v).val
    rw [single]
    rfl
  · rintro (_ | s) <;> rfl

/-- The original main-side label set of the geometric cut, with its inherited markings. -/
def leftOld : S ≃ Mark (innerBoundary m k e) (left (innerBoundary m k e)) where
  toFun s := ⟨.inl s, rfl⟩
  invFun s := match s with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, bad⟩ => (Fin.zero_ne_one bad.symm).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | u, h⟩
    · rfl
    · exact (Fin.zero_ne_one h.symm).elim

open GiventalNodeFactorization GiventalRationalTailNested GiventalRationalTailRestriction
/-- The first normalized factor is precisely the original main-to-middle bridge. The
new node marking is on its rational side and the old labels keep their original order. -/
theorem leftBridge :
    (pair (innerBoundary m k e) (pathSplit m k e) (pathBoundary m k e)).1 =
      ((bridge m (middleStable X)).relabel
        ((rightLabels e).trans (leftOld m k e).optionCongr)).stratum := by
  let B := innerBoundary m k e
  let f := pathBoundary m k e
  let P := partition B f (pathSplit m k e)
  have side (v : Fin 3) : P.side v = 0 ↔ innerVertex v = 0 :=
    side_fiber B f P 0 (w := (0 : Fin 2)) rfl _
  have included (i : Fin 2) : innerVertex i.castSucc = 0 := by fin_cases i <;> rfl
  let incl (i : Fin 2) : P.Vertex 0 := ⟨i.castSucc, (side _).mpr (included i)⟩
  have vinj : Function.Injective incl := fun _ _ h ↦
    Fin.castSucc_injective _ (congrArg Subtype.val h)
  have surj : Function.Surjective incl := by
    rintro ⟨v, h⟩
    have z := (side _).mp h
    change Fin 3 at v
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact (Fin.zero_ne_one z.symm).elim
  let vi := (Equiv.ofBijective incl ⟨vinj,surj⟩).symm
  let verts := (P.vertices 0).symm.trans vi
  have vi_val (v : P.Vertex 0) : (vi v).castSucc = v.val :=
    congrArg Subtype.val ((Equiv.ofBijective incl ⟨vinj,surj⟩).apply_symm_apply v)
  have edge (j : P.Edge 0) : j.val.val = (0 : Fin 2) :=
    (by decide +kernel : ∀ i : Fin 2, i ≠ 1 → i = 0) _ j.val.property
  have he : Fintype.card (P.Edge 0) = 1 := Fintype.card_eq_one_iff.mpr
    ⟨⟨⟨(0 : Fin 2), Fin.zero_ne_one⟩, (side _).mpr rfl⟩,
      fun j ↦ Subtype.ext (Subtype.ext (edge j))⟩
  let q := (rightLabels e).trans (leftOld m k e).optionCongr
  apply Quotient.sound
  refine ⟨{
    graphIso := {
      vertexEquiv := verts
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      genus_comm := ?_
      endpoint_comm := ?_
      legVertex_comm := ?_ }
    kappaPower_comm := ?_
    halfEdgePsiPower_comm := ?_
    legPsiPower_comm := ?_ }⟩
  · intro s
    apply Fin.castSucc_injective 2
    let labels := sideLabels B f P 0 f.first
    change (vi ((P.vertices 0).symm (P.vertices 0 (P.atMark 0
      (labels.optionCongr.symm s))))).castSucc =
      ((bridge m (middleStable X)).graph.graph.legVertex (q.symm s)).castSucc
    rw [Equiv.symm_apply_apply, vi_val]
    rcases s with _ | b
    · rfl
    · obtain ⟨s, rfl⟩ := (leftOld m k e).surjective b
      change (path m k e).legVertex (.inl s) = ((bridge m (middleStable X)).graph.graph.legVertex
        ((rightLabels e).symm (some ((leftOld m k e).symm ((leftOld m k e) s))))).castSucc
      rw [Equiv.symm_apply_apply]
      rfl
  · intro j b
    apply Fin.castSucc_injective 2
    change (vi ((P.vertices 0).symm (P.vertices 0
      (P.atEdge 0 ((P.edges 0).symm j) b)))).castSucc = _
    rw [Equiv.symm_apply_apply, vi_val]
    change (path m k e).endpoint ((P.edges 0).symm j).val.val b =
      ((bridge m (middleStable X)).graph.graph.endpoint (finCongr he j) b).castSucc
    rw [edge]
    have h : finCongr he j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    rw [h]
    fin_cases b <;> rfl
  · intro v
    obtain ⟨s, rfl⟩ := (P.vertices 0).surjective v
    obtain ⟨i, rfl⟩ := surj s
    change (bridge m (middleStable X)).graph.graph.genus (vi ((P.vertices 0).symm
      (P.vertices 0 (incl i)))) =
      (path m k e).genus ((P.vertices 0).symm (P.vertices 0 (incl i))).val
    rw [Equiv.symm_apply_apply, show vi (incl i) = i from
      (Equiv.ofBijective incl ⟨vinj,surj⟩).symm_apply_apply i]
    fin_cases i <;> rfl
  · intro v i
    change (bridge m (middleStable X)).graph.kappaPower (verts v) i = 0
    generalize verts v = a
    change Fin 2 at a
    fin_cases a <;> rfl
  · intro s
    change (bridge m (middleStable X)).graph.legPsiPower (q.symm s) =
      ((bare (path m k e)).cutSeparating P 0).legPsiPower
        ((sideLabels B f P 0 f.first).optionCongr.symm s)
    have z (a) : (bridge m (middleStable X)).graph.legPsiPower a = 0 := by cases a <;> rfl
    rw [z]
    rcases (sideLabels B f P 0 f.first).optionCongr.symm s with _ | b <;> rfl
  · intro j b
    change (bridge m (middleStable X)).graph.halfEdgePsiPower (finCongr he j) b = 0
    rw [show finCongr he j = (0 : Fin 1) from @Subsingleton.elim (Fin 1) _ _ _]
    fin_cases b <;> rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

open GiventalRefinementTerms in
/-- After realization, the actual rational path contributes the product of its first cut
stratum with the realization of the fundamental inner tail, with coefficient one. -/
theorem realize_rationalSubtail [Nonempty M]
    (ZL : StrataRealization C ((innerBoundary m k e).graph.genus (left (innerBoundary m k e)))
      (Option (Mark (innerBoundary m k e) (left (innerBoundary m k e)))))
    (ZR : StrataRealization C ((innerBoundary m k e).graph.genus (right (innerBoundary m k e)))
      (Option (Mark (innerBoundary m k e) (right (innerBoundary m k e))))) :
    let B := innerBoundary m k e
    let h := pathSplit m k e
    realize B ZL ZR h (extend K (rawBasis (TautologicalStratum.mk (outerDivisor m k e) rfl) B)) =
      ZL.map (StrataModule.basis (((bridge m (middleStable X)).relabel
        ((rightLabels e).trans (leftOld m k e).optionCongr)).stratum)) ⊗ₜ[K]
      ZR.map (StrataModule.basis (TautologicalStratum.fundamental _ _
        (factor_stable B h (Equiv.swap 0 1 B.first)))) := by
  dsimp only
  let G := bare (path m k e)
  let t : GiventalNodeOrbits.Flag G := ((1 : Fin 2), 0)
  have term_eq : term G t 0 = Quotient.mk _ ⟨G,t⟩ := by
    apply Quotient.sound
    exact ⟨{
      graphIso := StableGraphCode.Iso.refl _
      kappaPower_comm := fun _ _ ↦ rfl
      halfEdgePsiPower_comm := fun _ _ ↦ rfl
      legPsiPower_comm := fun _ ↦ rfl }, rfl⟩
  rw [rationalSubtail_rawBasis m k e, extend, Finsupp.mapRange_single, map_one, term_eq]
  have h := realize_single _ ZL ZR (pathSplit m k e) (pathBoundary m k e) (1 : K)
  rw [one_smul, rightFundamental, leftBridge] at h
  convert h using 1
  rfl

end AxiomaticGW.GKM.GiventalNestedRefinement
