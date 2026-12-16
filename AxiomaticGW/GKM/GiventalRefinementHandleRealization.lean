/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCutStabilizer
public import AxiomaticGW.GKM.GiventalRefinementSupport
public import AxiomaticGW.Tautological.Relabel
public import AxiomaticGW.Tautological.NonseparatingRealization

/-! # Realization of the common-refinement sum on a connected normalization

The distinguished flag of a marked output becomes the first new marking. The
cut descends to marked isomorphism classes even when the numbering interchanges
the branches. Extend the realization of these ordered cuts linearly over the
coefficient ring of the packet. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementHandleRealization
open GiventalRefinementOrbits GiventalRefinementTransport GiventalNodeOrbits
open GiventalBoundaryLifts GiventalBoundaryType
open GiventalCutStabilizer (Edges surviving)

variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- The first marking of the normalized curve corresponds to the distinguished old flag. -/
def nodeOrder (S : Type) (i : Fin 2) : Equiv.Perm (Option (Option S)) :=
  if i = 0 then Equiv.refl _ else swapDoubleOption S

/-- Cut a connected complement with the specified ordering at its node. -/
def orderedCut (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    DecoratedStableGraph (Option (Option S)) :=
  (G.cutNonseparating t.1 h).relabel (nodeOrder S t.2)

theorem orderedCut_genus (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).graph.totalGenus + 1 = G.graph.totalGenus :=
  G.cutNonseparating_genus t.1 h

theorem orderedCut_codimension (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).codimension + 1 = G.codimension := by
  rw [orderedCut, DecoratedStableGraph.relabel_codimension]
  exact G.cutNonseparating_codimension t.1 h

omit [Fintype S] in
private theorem orderedMark {A : Type*} (old : S → A) (branch : Fin 2 → A) (i : Fin 2) :
    StableGraphCode.cutMark old branch ∘ (nodeOrder S i).symm =
      fun m ↦ match m with
      | none => branch i
      | some none => branch (Equiv.swap 0 1 i)
      | some (some s) => old s := by
  funext m
  fin_cases i <;> rcases m with _ | (_ | s) <;> rfl

/-- Each ordered node power becomes the exponent at its own new external marking. -/
theorem orderedCut_legPsi (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).legPsiPower = fun m ↦ match m with
      | none => G.halfEdgePsiPower t.1 t.2
      | some none => G.halfEdgePsiPower t.1 (Equiv.swap 0 1 t.2)
      | some (some s) => G.legPsiPower s :=
  orderedMark _ _ _

private theorem orderedCut_legVertex (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).graph.legVertex = fun m ↦ match m with
      | none => G.graph.endpoint t.1 t.2
      | some none => G.graph.endpoint t.1 (Equiv.swap 0 1 t.2)
      | some (some s) => G.graph.legVertex s :=
  orderedMark _ _ _

private theorem cutEdge_surviving {n : ℕ} (e : Fin n) (j : Edges e) :
    StableGraphCode.cutEdgeNumbering e j.castSucc = surviving e j :=
  StableGraphCode.cutEdgeNumbering_old e j

/-- Transport the surviving edge indices between the two punctured graphs. -/
def edgeIso (a : G.Iso H) (e : Fin G.graph.edgeCount) :
    Edges e ≃ Edges (a.graphIso.edgeEquiv e) :=
  (Fintype.equivFin {j // j ≠ e}).symm.trans
    ((a.graphIso.edgeEquiv.subtypeEquiv (p := fun j ↦ j ≠ e)
      (q := fun j ↦ j ≠ a.graphIso.edgeEquiv e)
      (fun _ ↦ a.graphIso.edgeEquiv.injective.ne_iff.symm)).trans
      (Fintype.equivFin _))

private theorem edgeIso_surviving (a : G.Iso H) (e : Fin G.graph.edgeCount) (j : Edges e) :
    surviving (a.graphIso.edgeEquiv e) (edgeIso a e j) = a.graphIso.edgeEquiv (surviving e j) := by
  simp only [surviving, edgeIso, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Distinct input presentations, including a swap of the cut edge's two branch
numbers, give isomorphic decorated graphs with the very same external labels. -/
def orderedCutIso (a : G.Iso H) (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).Iso (orderedCut (flags a t) ((a.graphIso.connectedAway_iff t.1).mp h)) where
  graphIso := {
    vertexEquiv := a.graphIso.vertexEquiv
    edgeEquiv := edgeIso a t.1
    branchEquiv := fun j ↦ a.graphIso.branchEquiv (surviving t.1 j)
    legVertex_comm := by
      intro m
      rw [orderedCut_legVertex, orderedCut_legVertex]
      rcases m with _ | (_ | s)
      · exact a.graphIso.endpoint_comm t.1 t.2
      · exact (a.graphIso.endpoint_comm t.1 (mate t).2).trans
          (congrArg (fun q : Flag H ↦ H.graph.endpoint q.1 q.2) (flags_mate a t).symm)
      · exact a.graphIso.legVertex_comm s
    endpoint_comm := by
      intro k b
      let j : Edges t.1 := k
      change a.graphIso.vertexEquiv (G.graph.endpoint
          (StableGraphCode.cutEdgeNumbering t.1 j.castSucc) b) =
        H.graph.endpoint (StableGraphCode.cutEdgeNumbering (a.graphIso.edgeEquiv t.1)
          (edgeIso a t.1 j).castSucc)
          (a.graphIso.branchEquiv (surviving t.1 j) b)
      rw [cutEdge_surviving t.1 j, cutEdge_surviving (a.graphIso.edgeEquiv t.1) (edgeIso a t.1 j),
        edgeIso_surviving]
      exact a.graphIso.endpoint_comm _ _
    genus_comm := a.graphIso.genus_comm }
  kappaPower_comm := a.kappaPower_comm
  legPsiPower_comm := by
    intro m
    rw [orderedCut_legPsi, orderedCut_legPsi]
    rcases m with _ | (_ | s)
    · exact a.halfEdgePsiPower_comm t.1 t.2
    · exact (congrArg (fun q : Flag H ↦ H.halfEdgePsiPower q.1 q.2) (flags_mate a t)).trans
        (a.halfEdgePsiPower_comm t.1 (mate t).2)
    · exact a.legPsiPower_comm s
  halfEdgePsiPower_comm := by
    intro k b
    let j : Edges t.1 := k
    change H.halfEdgePsiPower (StableGraphCode.cutEdgeNumbering (a.graphIso.edgeEquiv t.1)
        (edgeIso a t.1 j).castSucc) (a.graphIso.branchEquiv (surviving t.1 j) b) =
      G.halfEdgePsiPower (StableGraphCode.cutEdgeNumbering t.1 j.castSucc) b
    rw [cutEdge_surviving t.1 j, cutEdge_surviving (a.graphIso.edgeEquiv t.1) (edgeIso a t.1 j),
        edgeIso_surviving]
    exact a.halfEdgePsiPower_comm _ _

/-- A connected genus-`g` cut in a particular presentation. Outside this
normalization type it has no basis element. -/
def cutRepresentative (g : ℕ) (G : DecoratedStableGraph S) (t : Flag G) :
    Option (TautologicalStratum g (Option (Option S))) := by
  classical
  exact if h : G.graph.totalGenus = g + 1 ∧ G.graph.ConnectedAway t.1 then
    some (TautologicalStratum.mk (orderedCut t h.2)
      (Nat.add_right_cancel ((orderedCut_genus t h.2).trans h.1)))
  else none

theorem cutRepresentative_iso (g : ℕ) (a : G.Iso H) (t : Flag G) :
    cutRepresentative g G t = cutRepresentative g H (flags a t) := by
  classical
  have e : (G.graph.totalGenus = g + 1 ∧ G.graph.ConnectedAway t.1) ↔
      (H.graph.totalGenus = g + 1 ∧ H.graph.ConnectedAway (flags a t).1) :=
    and_congr (by rw [a.graphIso.totalGenus_eq]) (a.graphIso.connectedAway_iff t.1)
  by_cases h : G.graph.totalGenus = g + 1 ∧ G.graph.ConnectedAway t.1
  · rw [cutRepresentative, dif_pos h, cutRepresentative, dif_pos (e.mp h)]
    exact congrArg some (TautologicalStratum.mk_eq_mk _ _ ⟨orderedCutIso a t h.2⟩)
  · rw [cutRepresentative, dif_neg h, cutRepresentative, dif_neg (h ∘ e.mpr)]

/-- The connected cut with its two new ordered markings on marked graph isomorphism classes. -/
def cutStratum (g : ℕ) (q : MarkedClass S) :
    Option (TautologicalStratum g (Option (Option S))) :=
  Quotient.liftOn q (fun x ↦ cutRepresentative g x.graph x.boundary) (by
    rintro x y ⟨a, ha⟩
    exact (cutRepresentative_iso g a x.boundary).trans
      (congrArg (cutRepresentative g y.graph) ha))

theorem cutStratum_mk (g : ℕ) (G : DecoratedStableGraph S) (t : Flag G)
    (hg : G.graph.totalGenus = g + 1) (h : G.graph.ConnectedAway t.1) :
    cutStratum g (Quotient.mk _ ⟨G, t⟩) =
      some (TautologicalStratum.mk (orderedCut t h)
        (Nat.add_right_cancel ((orderedCut_genus t h).trans hg))) := by
  classical
  change cutRepresentative g G t = _
  rw [cutRepresentative, dif_pos ⟨hg, h⟩]

/-- Any contraction to a single-vertex one-edge boundary has a connected normalization. -/
theorem connected_of_contraction {B : OrderedBoundary S} (hB : B.graph.vertexCount = 1)
    (t : Flag G) (f : B.Contraction t) : G.graph.ConnectedAway t.1 := by
  intro v w
  apply (f.same v w).mpr
  apply Fin.ext
  have hv := (f.vertex v).isLt
  have hw := (f.vertex w).isLt
  omega

/-- Cutting releases one edge and preserves every cotangent and kappa degree. -/
theorem cutStratum_codimension {g : ℕ} {q : MarkedClass S}
    {y : TautologicalStratum g (Option (Option S))} (hy : cutStratum g q = some y) :
    y.codimension + 1 = GiventalRefinementEnumeration.markedCodimension q := by
  classical
  induction q using Quotient.inductionOn with
  | _ x =>
    change cutRepresentative g x.graph x.boundary = some y at hy
    unfold cutRepresentative at hy
    split_ifs at hy with h
    · cases Option.some.inj hy
      exact orderedCut_codimension x.boundary h.2

open GiventalRefinementEnumeration GiventalRefinementSupport in
/-- Every supported term for a one-vertex boundary cuts to an actual stratum
of the input codimension on the connected normalization. -/
theorem cut_on_support {g : ℕ} (x : TautologicalStratum (g + 1) S)
    (B : OrderedBoundary S) (hB : B.graph.vertexCount = 1) (q : MarkedClass S)
    (hq : q ∈ (onStratum x B).support) :
    ∃ y, cutStratum g q = some y ∧ y.codimension = x.codimension := by
  obtain ⟨he, hg, hd⟩ := onStratum_support x B q hq
  induction q using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f⟩ := he
    obtain h := connected_of_contraction hB z.boundary f
    have hy := cutStratum_mk g z.graph z.boundary hg h
    exact ⟨_, hy, Nat.add_right_cancel ((cutStratum_codimension hy).trans hd)⟩

/-- Linear cutting of finite rational sums on the ordered normalization. -/
def cut (g : ℕ) : (MarkedClass S →₀ ℚ) →ₗ[ℚ] StrataModule g (Option (Option S)) :=
  Finsupp.linearCombination ℚ (fun q ↦ (cutStratum g q).elim 0 StrataModule.basis)

theorem cut_single (g : ℕ) (q : MarkedClass S) (r : ℚ) :
    cut g (Finsupp.single q r) = r • (cutStratum g q).elim 0 StrataModule.basis :=
  Finsupp.linearCombination_single _ _ _

open GiventalRefinementTerms GiventalRefinementDecoration GiventalBoundaryContraction in
/-- On each admissible map, cutting its collected signed monomials recovers the
original connected-cut expression in the order specified by the boundary. -/
theorem cut_collect (m : Maps G H) (f : VertexMap m) (h : G.graph.ConnectedAway m.boundary.1) :
    cut (G.cutNonseparating m.boundary.1 h).graph.totalGenus (collect m f) =
      StrataModule.relabel (nodeOrder S m.boundary.2) (connectedTerms m f h) := by
  classical
  simp only [collect, connectedTerms, map_sum, cut_single, map_smul, StrataModule.relabel_basis]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (_ • ·)
  have hg := (G.cutNonseparating_genus m.boundary.1 h).symm
  rw [term, cutStratum_mk _ (decorate G u) m.boundary hg h]
  rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K} {g : ℕ}

/-- The target realization is taken on the normalization, with the first ordered
flag at `none` and its mate at `some none`. Coefficients act in the given algebra. -/
def realize (Z : StrataRealization C g (Option (Option S))) :
    (MarkedClass S →₀ K) →ₗ[K] C.H g (Option (Option S)) :=
  Finsupp.linearCombination K (fun q ↦
    (cutStratum g q).elim 0 (fun y ↦ Z.map (StrataModule.basis y)))

theorem realize_single (Z : StrataRealization C g (Option (Option S))) (q : MarkedClass S)
    (k : K) : realize Z (Finsupp.single q k) =
      k • (cutStratum g q).elim 0 (fun y ↦ Z.map (StrataModule.basis y)) :=
  Finsupp.linearCombination_single _ _ _

open GiventalRefinementPacket GiventalRefinementEnumeration GiventalRefinementSupport in
/-- Cutting the ordered handle preserves the source codimension on every
nonzero orbit, also after extending the rational orbit weights to the packet ring. -/
theorem realize_rawBasis_degree (Z : StrataRealization C g (Option (Option S)))
    (x : TautologicalStratum (g + 1) S) (B : OrderedBoundary S) :
    realize Z (extend K (rawBasis x B)) ∈ (C.H g (Option (Option S))).degree x.codimension := by
  classical
  rw [realize, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro q hq
  have ho : q ∈ (onStratum x B).support :=
    Finsupp.support_smul (Finsupp.support_mapRange
      (show q ∈ ((rawBasis x B).mapRange (algebraMap ℚ K) (map_zero _)).support from hq))
  obtain ⟨_, _, hdegree⟩ := onStratum_support x B q ho
  apply Submodule.smul_mem
  cases hy : cutStratum g q with
  | none => exact Submodule.zero_mem _
  | some y =>
    have he := Nat.add_right_cancel ((cutStratum_codimension hy).trans hdegree)
    rw [← he]
    exact Z.map_basis_degree y

open GiventalRefinementPacket in
/-- A source stratum above the dimension of the normalization contributes zero
after realizing its entire transferred class over the packet coefficient ring. -/
theorem realize_rawBasis_eq_zero (Z : StrataRealization C g (Option (Option S)))
    (hs : StableArity (g + 1) S) (x : TautologicalStratum (g + 1) S) (B : OrderedBoundary S)
    (hd : StableArity.dimension g (Option (Option S)) < x.codimension) :
    realize Z (extend K (rawBasis x B)) = 0 :=
  C.eq_zero_of_dimension_lt _ _ (StableArity.double_option_iff.mpr hs) _ _
    (realize_rawBasis_degree Z x B) hd

/-- Gluing after interchanging the two new markings exchanges precisely the
branches of the newly appended edge. -/
def glueSwapIso (D : DecoratedStableGraph (Option (Option S))) :
    ((D.relabel (swapDoubleOption S)).nonseparating).Iso D.nonseparating where
  graphIso := {
    vertexEquiv := Equiv.refl _
    edgeEquiv := Equiv.refl _
    branchEquiv := Fin.lastCases (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _)
    legVertex_comm := fun _ ↦ rfl
    genus_comm := fun _ ↦ rfl
    endpoint_comm := by
      intro j b
      change ((D.relabel (swapDoubleOption S)).graph.nonseparating.endpoint j b) =
        D.graph.nonseparating.endpoint j
          ((Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
            (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _) j) b)
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_last]
        fin_cases b
        · exact ((D.relabel (swapDoubleOption S)).graph.nonseparating_endpoint_last_zero).trans
            D.graph.nonseparating_endpoint_last_one.symm
        · exact ((D.relabel (swapDoubleOption S)).graph.nonseparating_endpoint_last_one).trans
            D.graph.nonseparating_endpoint_last_zero.symm
      | cast j =>
        rw [Fin.lastCases_castSucc]
        exact ((D.relabel (swapDoubleOption S)).graph.nonseparating_endpoint_castSucc j b).trans
          (D.graph.nonseparating_endpoint_castSucc j b).symm }
  kappaPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := fun _ ↦ rfl
  halfEdgePsiPower_comm := by
    intro j b
    change D.nonseparating.halfEdgePsiPower j
        ((Fin.lastCases (motive := fun _ ↦ Equiv.Perm (Fin 2))
            (Equiv.swap 0 1) (fun _ ↦ Equiv.refl _) j) b) =
      (D.relabel (swapDoubleOption S)).nonseparating.halfEdgePsiPower j b
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last]
      fin_cases b
      · exact D.nonseparating_halfEdgePsi_last_one.trans
          ((D.relabel (swapDoubleOption S)).nonseparating_halfEdgePsi_last_zero).symm
      · exact D.nonseparating_halfEdgePsi_last_zero.trans
          ((D.relabel (swapDoubleOption S)).nonseparating_halfEdgePsi_last_one).symm
    | cast j =>
      rw [Fin.lastCases_castSucc]
      exact (D.nonseparating_halfEdgePsi_castSucc j b).trans
        ((D.relabel (swapDoubleOption S)).nonseparating_halfEdgePsi_castSucc j b).symm

/-- Regluing an ordered cut recovers the original labelled graph, even when
the distinguished flag had the second branch number in its presentation. -/
def reglue (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut t h).nonseparating.Iso G := by
  unfold orderedCut nodeOrder
  split_ifs
  · exact G.reglueCut t.1 h
  · exact (glueSwapIso (G.cutNonseparating t.1 h)).trans (G.reglueCut t.1 h)

/-- The geometric pushforward of the realized connected cut recovers the
ambient raw stratum class with its original weights and decorations. -/
theorem push_realize_single {I : StableCurveIntegration C} (N : NonseparatingPushforward C I)
    (hs : StableArity (g + 1) S)
    (Z : StrataRealization C g (Option (Option S))) (Y : StrataRealization C (g + 1) S)
    (hz : Z.NonseparatingCompatible Y N hs) (t : Flag G)
    (hg : G.graph.totalGenus = g + 1) (h : G.graph.ConnectedAway t.1) (k : K) :
    N.push g S hs (realize Z (Finsupp.single (Quotient.mk _ ⟨G, t⟩) k)) =
      k • Y.map (StrataModule.basis (TautologicalStratum.mk G hg)) := by
  rw [realize_single, cutStratum_mk g G t hg h, Option.elim_some, map_smul, ← hz]
  apply congrArg (fun x ↦ k • Y.map (StrataModule.basis x))
  exact TautologicalStratum.mk_eq_mk _ _ ⟨reglue t h⟩

/-- Push the whole finite combination on the normalization back to its ambient
decorated classes. Distinct ordered cuts of the same ambient stratum retain their
own coefficients before the pushforward adds them. -/
theorem push_realize {I : StableCurveIntegration C} (N : NonseparatingPushforward C I)
    (hs : StableArity (g + 1) S) (Z : StrataRealization C g (Option (Option S)))
    (Y : StrataRealization C (g + 1) S) (hz : Z.NonseparatingCompatible Y N hs)
    (w : MarkedClass S →₀ K)
    (hg : ∀ q ∈ w.support, q.out.graph.graph.totalGenus = g + 1)
    (hc : ∀ q ∈ w.support, q.out.graph.graph.ConnectedAway q.out.boundary.1) :
    N.push g S hs (realize Z w) = ∑ j ∈ w.support.attach,
      w j.1 • Y.map (StrataModule.basis (TautologicalStratum.mk j.1.out.graph (hg _ j.2))) := by
  classical
  have hsum : ∑ q ∈ w.support, Finsupp.single q (w q) = w := Finsupp.sum_single w
  calc
    N.push g S hs (realize Z w) =
      ∑ q ∈ w.support, N.push g S hs (realize Z (Finsupp.single q (w q))) := by
        conv_lhs => rw [← hsum, map_sum, map_sum]
    _ = _ := by
      rw [← Finset.sum_attach]
      apply Finset.sum_congr rfl
      intro q _
      have hr := push_realize_single N hs Z Y hz q.1.out.boundary (hg _ q.2) (hc _ q.2) (w q.1)
      have hout : (Quotient.mk _ ⟨q.1.out.graph, q.1.out.boundary⟩ : MarkedClass S) = q.1 :=
        Quotient.out_eq _
      rw [hout] at hr
      exact hr

end AxiomaticGW.GKM.GiventalRefinementHandleRealization
