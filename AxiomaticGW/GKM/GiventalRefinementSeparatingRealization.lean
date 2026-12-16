/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementSupport
import AxiomaticGW.GKM.GiventalDimensionOneSewing

/-!
# Realization on the ordered factors of a separating boundary

Each surviving graph is cut at its distinguished edge. The vertex fibres determine
the genera and the original labels of both factors. At each node the distinguished
flag becomes the new marking of the first component, regardless of its local number.
The finite expansion can then be evaluated in the tensor product of the two supplied
strata realizations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementSeparatingRealization
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryType GiventalRefinementOrbits
open GiventalRefinementTransport StableGraphCode
open scoped TensorProduct
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

variable (B : OrderedBoundary S)
/-- Original markings on the vertex of the prescribed boundary. -/
abbrev Mark (w : B.Vertex) := {s : S // B.graph.legVertex s = w}

/-- The distinguished target flag specifies the first component. -/
abbrev left := B.graph.endpoint B.edge B.first
/-- The mate of the distinguished flag specifies the second component. -/
abbrev right := B.graph.endpoint B.edge (Equiv.swap 0 1 B.first)

/-- Each vertex is one of the two endpoints, since no edge remains after deletion. -/
theorem endpoint_surjective : Function.Surjective (B.graph.endpoint B.edge) := by
  intro v
  have eqn {x y} (p : B.graph.AwayPath B.edge x y) : x = y := by
    cases p with
    | refl => rfl
    | tail _ adj => obtain ⟨j, _⟩ := adj; exact (j.property (B.only j.val)).elim
  rcases B.graph.reachable_from_branch B.edge v with p | p
  · exact ⟨0, eqn p⟩
  · exact ⟨1, eqn p⟩

/-- The two branch labels identify the two distinct boundary vertices. -/
def endpointEquiv (h : left B ≠ right B) : Fin 2 ≃ B.Vertex :=
  Equiv.ofBijective (B.graph.endpoint B.edge) ⟨by
    intro x y he
    by_contra hn
    have cases : ∀ x y i : Fin 2, x ≠ y →
        (i = x ∧ Equiv.swap 0 1 i = y) ∨ (i = y ∧ Equiv.swap 0 1 i = x) := by decide +kernel
    apply h
    rcases cases x y B.first hn with ⟨l,r⟩ | ⟨l,r⟩
    · exact (congrArg (B.graph.endpoint B.edge) l).trans
        (he.trans (congrArg (B.graph.endpoint B.edge) r.symm))
    · exact (congrArg (B.graph.endpoint B.edge) l).trans
        (he.symm.trans (congrArg (B.graph.endpoint B.edge) r.symm))
  , endpoint_surjective B⟩

/-- Forgetting the side tag recovers exactly the original external marking type. -/
def labels (h : left B ≠ right B) : Mark B (left B) ⊕ Mark B (right B) ≃ S where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun s := if k : B.graph.legVertex s = left B then .inl ⟨s,k⟩ else .inr ⟨s,by
    obtain ⟨j, hj⟩ := endpoint_surjective B (B.graph.legVertex s)
    have hne : j ≠ B.first := fun hjf ↦ k (hj ▸ congrArg (B.graph.endpoint B.edge) hjf)
    have other : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap 0 1 b := by decide +kernel
    exact hj.symm.trans (congrArg (B.graph.endpoint B.edge) (other _ _ hne))⟩
  left_inv := by
    rintro (⟨s,k⟩ | ⟨s,k⟩)
    · simp only [Sum.elim_inl, dif_pos k]
    · have hn : B.graph.legVertex s ≠ left B := fun e ↦ h (e.symm.trans k)
      simp only [Sum.elim_inr, dif_neg hn]
  right_inv s := by dsimp only; split <;> rfl

/-- Each normalized component is stable directly from the single boundary graph. -/
theorem factor_stable (h : left B ≠ right B) (b : Fin 2) :
    StableArity (B.graph.genus (B.graph.endpoint B.edge b))
      (Option (Mark B (B.graph.endpoint B.edge b))) := by
  let w := B.graph.endpoint B.edge b
  have flags : Fintype.card {t : Fin B.graph.edgeCount × Fin 2 //
      B.graph.endpoint t.1 t.2 = w} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨(B.edge, b), rfl⟩, ?_⟩
    rintro ⟨⟨j, i⟩, hi⟩
    apply Subtype.ext
    have hj := B.only j
    subst j
    exact Prod.ext rfl ((endpointEquiv B h).injective hi)
  have hs := B.graph.stable w
  rw [flags] at hs
  simpa only [StableArity, Fintype.card_option, ← Nat.add_assoc] using hs

/-- The ambient genus of a separating boundary equals the sum of its ordered genera. -/
theorem genus_sum (h : left B ≠ right B) :
    B.graph.genus (left B) + B.graph.genus (right B) = B.graph.totalGenus := by
  let e := endpointEquiv B h
  have hc : B.graph.vertexCount = 2 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have hs := Fintype.sum_equiv e (fun i ↦ B.graph.genus (B.graph.endpoint B.edge i))
    B.graph.genus (fun _ ↦ rfl)
  rw [StableGraphCode.totalGenus, ← hs, Fin.sum_univ_two, StableGraphCode.firstBetti,
    B.edgeCount, hc, show 1 + 1 - 2 = 0 from rfl, Nat.add_zero]
  have eqn (d : Fin 2 → ℕ) : ∀ i, d i + d (Equiv.swap 0 1 i) = d 0 + d 1 := by
    intro i
    fin_cases i
    · rfl
    · exact Nat.add_comm _ _
  exact eqn (fun i ↦ B.graph.genus (B.graph.endpoint B.edge i)) B.first

def partition {t : Flag G} (f : B.Contraction t) (h : left B ≠ right B) :
    G.graph.BridgePartition t.1 :=
  G.graph.bridgePartition t.1 fun all ↦ h
    (f.first.symm.trans (((f.same _ _).mp (all _ _)).trans f.second))

theorem side_fiber {t : Flag G} (f : B.Contraction t) (P : G.graph.BridgePartition t.1)
    (b : Fin 2) {w : B.Vertex} (hw : f.vertex (G.graph.endpoint t.1 b) = w) (v) :
    P.side v = b ↔ f.vertex v = w := by
  rw [← P.cut_side b, ← P.same, f.same, hw]

def sideLabels {t : Flag G} (f : B.Contraction t) (P : G.graph.BridgePartition t.1)
    (b : Fin 2) {w : B.Vertex} (hw : f.vertex (G.graph.endpoint t.1 b) = w) :
    P.Mark b ≃ Mark B w :=
  Equiv.subtypeEquivRight fun s ↦ (side_fiber B f P b hw _).trans (by rw [f.markings s])

theorem side_genus {t : Flag G} (f : B.Contraction t) (P : G.graph.BridgePartition t.1)
    (b : Fin 2) {w : B.Vertex} (hw : f.vertex (G.graph.endpoint t.1 b) = w) :
    (P.component b).totalGenus = B.graph.genus w := by
  classical
  let vs := Finset.univ.filter (fun v ↦ f.vertex v = w)
  let es := Finset.univ.filter (fun j ↦ j ≠ t.1 ∧ f.vertex (G.graph.endpoint j 0) = w)
  let vEquiv : P.Vertex b ≃ ↥vs := Equiv.subtypeEquivRight fun v ↦ by
    simp only [vs, Finset.mem_filter, Finset.mem_univ, true_and, side_fiber B f P b hw]
  let eEquiv : P.Edge b ≃ ↥es := {
    toFun j := ⟨j.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.val.property,
      (side_fiber B f P b hw _).mp j.property⟩⟩
    invFun j := ⟨⟨j.val, (Finset.mem_filter.mp j.property).2.1⟩,
      (side_fiber B f P b hw _).mpr (Finset.mem_filter.mp j.property).2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have gen : (∑ v, G.graph.genus ((P.vertices b).symm v).val) = ∑ v ∈ vs, G.graph.genus v := by
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv ((P.vertices b).symm.trans vEquiv)
      (fun v ↦ G.graph.genus ((P.vertices b).symm v).val) (fun v ↦ G.graph.genus v.val)
      (fun _ ↦ rfl)
  have hcV := (Fintype.card_congr vEquiv).trans (Fintype.card_coe vs)
  have hcE := (Fintype.card_congr eEquiv).trans (Fintype.card_coe es)
  change (∑ v, G.graph.genus ((P.vertices b).symm v).val) +
    (Fintype.card (P.Edge b) + 1 - Fintype.card (P.Vertex b)) = _
  rw [← f.genera, gen, hcV, hcE]
  rfl

/-- Cut a component and replace only the subtype proofs on its old marking labels. -/
def component {t : Flag G} (f : B.Contraction t) (P : G.graph.BridgePartition t.1)
    (b : Fin 2) {w : B.Vertex} (hw : f.vertex (G.graph.endpoint t.1 b) = w) :
    TautologicalStratum (B.graph.genus w) (Option (Mark B w)) :=
  TautologicalStratum.mk ((G.cutSeparating P b).relabel (sideLabels B f P b hw).optionCongr)
    (side_genus B f P b hw)

section Transport
variable {G H : DecoratedStableGraph S} (a : G.Iso H) {t : Flag G}
    (P : G.graph.BridgePartition t.1) (Q : H.graph.BridgePartition (a.graphIso.edgeEquiv t.1))
    (b : Fin 2)

private theorem side_transport (v : Fin G.graph.vertexCount) :
    P.side v = b ↔ Q.side (a.graphIso.vertexEquiv v) = a.graphIso.branchEquiv t.1 b := by
  conv_lhs => rw [← P.cut_side b, ← P.same]
  conv_rhs => rw [← Q.cut_side (a.graphIso.branchEquiv t.1 b), ← Q.same, ← a.graphIso.endpoint_comm]
  refine ⟨a.graphIso.awayPath_map t.1, fun p ↦ ?_⟩
  simpa only [StableGraphCode.Iso.symm, Equiv.symm_apply_apply] using
    a.graphIso.symm.awayPath_map (a.graphIso.edgeEquiv t.1) p

private def verts :
    Fin (Fintype.card (P.Vertex b)) ≃
      Fin (Fintype.card (Q.Vertex (a.graphIso.branchEquiv t.1 b))) :=
  (P.vertices b).symm.trans ((a.graphIso.vertexEquiv.subtypeEquiv
    (fun v ↦ side_transport a P Q b v)).trans (Q.vertices _))

private theorem verts_apply (v) :
    ((Q.vertices _).symm (verts a P Q b v)).val =
      a.graphIso.vertexEquiv ((P.vertices b).symm v).val := by
  simp only [verts, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private def survivors :
    {j : Fin G.graph.edgeCount // j ≠ t.1} ≃
      {j : Fin H.graph.edgeCount // j ≠ a.graphIso.edgeEquiv t.1} :=
  a.graphIso.edgeEquiv.subtypeEquiv fun _ ↦ not_congr a.graphIso.edgeEquiv.injective.eq_iff.symm

private theorem edgeSide (j : {j : Fin G.graph.edgeCount // j ≠ t.1}) :
    P.side (G.graph.endpoint j.val 0) = b ↔
      Q.side (H.graph.endpoint ((survivors (t := t) a) j).val 0) =
        a.graphIso.branchEquiv t.1 b := by
  have hj : a.graphIso.edgeEquiv j.val ≠ a.graphIso.edgeEquiv t.1 :=
    fun h ↦ j.property (a.graphIso.edgeEquiv.injective h)
  rw [side_transport a P Q b, a.graphIso.endpoint_comm,
    Q.edge_side _ hj (a.graphIso.branchEquiv j.val 0)]
  rfl

private def edges :
    Fin (Fintype.card (P.Edge b)) ≃ Fin (Fintype.card (Q.Edge (a.graphIso.branchEquiv t.1 b))) :=
  (P.edges b).symm.trans (((survivors (t := t) a).subtypeEquiv
    (fun j ↦ edgeSide a P Q b j)).trans (Q.edges _))

private theorem edges_apply (j) :
    ((Q.edges _).symm (edges a P Q b j)).val.val =
      a.graphIso.edgeEquiv ((P.edges b).symm j).val.val := by
  simp only [edges, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- A flag-preserving graph isomorphism induces an isomorphism of the labelled
component strata, with its actual permutation on all surviving flags. -/
theorem component_iso (f : B.Contraction t) (k : B.Contraction (flags a t)) {w : B.Vertex}
    (hf : f.vertex (G.graph.endpoint t.1 b) = w)
    (hk : k.vertex (H.graph.endpoint (a.graphIso.edgeEquiv t.1)
      (a.graphIso.branchEquiv t.1 b)) = w) :
    component B f P b hf = component B k Q (a.graphIso.branchEquiv t.1 b) hk := by
  apply Quotient.sound
  refine ⟨{
    graphIso := {
      vertexEquiv := verts a P Q b
      edgeEquiv := edges a P Q b
      branchEquiv := fun j ↦ a.graphIso.branchEquiv ((P.edges b).symm j).val.val
      legVertex_comm := ?_
      endpoint_comm := ?_
      genus_comm := ?_ }
    legPsiPower_comm := ?_
    kappaPower_comm := ?_
    halfEdgePsiPower_comm := ?_ }⟩
  · intro s
    apply Subtype.val_injective.comp (Q.vertices _).symm.injective
    change ((Q.vertices _).symm (verts a P Q b (P.vertices b (P.atMark b _)))).val =
      ((Q.vertices _).symm (Q.vertices _ (Q.atMark _ _))).val
    rw [verts_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases s with
    | none => exact a.graphIso.endpoint_comm _ _
    | some s => exact a.graphIso.legVertex_comm s.val
  · intro j i
    apply Subtype.val_injective.comp (Q.vertices _).symm.injective
    change ((Q.vertices _).symm (verts a P Q b (P.vertices b (P.atEdge b _ i)))).val =
      ((Q.vertices _).symm (Q.vertices _ (Q.atEdge _ _ _))).val
    rw [verts_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change a.graphIso.vertexEquiv (G.graph.endpoint ((P.edges b).symm j).val.val i) =
      H.graph.endpoint ((Q.edges _).symm (edges a P Q b j)).val.val _
    rw [edges_apply]
    exact a.graphIso.endpoint_comm _ i
  · intro v
    change H.graph.genus ((Q.vertices _).symm (verts a P Q b v)).val = _
    rw [verts_apply]
    exact a.graphIso.genus_comm _
  · intro v i
    change H.kappaPower ((Q.vertices _).symm (verts a P Q b v)).val i = _
    rw [verts_apply]
    exact a.kappaPower_comm _ _
  · rintro (_ | s)
    · exact a.halfEdgePsiPower_comm _ _
    · exact a.legPsiPower_comm s.val
  · intro j i
    change H.halfEdgePsiPower ((Q.edges _).symm (edges a P Q b j)).val.val _ = _
    rw [edges_apply]
    exact a.halfEdgePsiPower_comm _ _
end Transport

/-- The two strata have precisely the arities of the prescribed ordered normalization. -/
abbrev ComponentPair :=
  TautologicalStratum (B.graph.genus (left B)) (Option (Mark B (left B))) ×
  TautologicalStratum (B.graph.genus (right B)) (Option (Mark B (right B)))

/-- The actual graph cut, in distinguished-flag order. -/
def pair {t : Flag G} (h : left B ≠ right B) (f : B.Contraction t) : ComponentPair B :=
  let P := partition B f h
  (component B f P t.2 f.first, component B f P (Equiv.swap 0 1 t.2) f.second)

theorem pair_iso {t : Flag G} (h : left B ≠ right B) (a : G.Iso H)
    (f : B.Contraction t) (k : B.Contraction (flags a t)) :
    pair B h f = pair B h k := by
  let P := partition B f h
  let Q := partition B k h
  apply Prod.ext
  · exact component_iso B a P Q t.2 f k f.first k.first
  · have perm : ∀ (σ : Equiv.Perm (Fin 2)) b,
        σ (Equiv.swap 0 1 b) = Equiv.swap 0 1 (σ b) := by decide +kernel
    have eq := perm (a.graphIso.branchEquiv t.1) t.2
    have hk : k.vertex (H.graph.endpoint (a.graphIso.edgeEquiv t.1)
        (a.graphIso.branchEquiv t.1 (Equiv.swap 0 1 t.2))) = right B := eq ▸ k.second
    exact (component_iso B a P Q _ f k f.second hk).trans (by
      change component B k Q _ _ =
        component B k Q (Equiv.swap 0 1 (a.graphIso.branchEquiv t.1 t.2)) _
      congr 1)

open Classical in
/-- Decode on marked isomorphism classes. A graph which does not contract to this
particular boundary has no term on its normalization. -/
def cut (h : left B ≠ right B) (q : MarkedClass S) : Option (ComponentPair B) :=
  Quotient.liftOn q (fun x ↦ if f : Nonempty (B.Contraction x.boundary)
      then some (pair B h f.some) else none) fun x y ⟨a, ha⟩ ↦ by
    obtain ⟨G, t⟩ := x
    obtain ⟨H, u⟩ := y
    change G.Iso H at a
    change flags a t = u at ha
    change (if f : Nonempty (B.Contraction t) then some (pair B h f.some) else none) =
      (if f : Nonempty (B.Contraction u) then some (pair B h f.some) else none)
    rw [← ha]
    by_cases f : Nonempty (B.Contraction t)
    · have k := (boundary_eligible B a t).mpr f
      simp only [dif_pos f, dif_pos k]
      exact congrArg some (pair_iso B h a f.some k.some)
    · have k := mt (boundary_eligible B a t).1 f
      simp only [dif_neg f, dif_neg k]

/-- The quotient cut recovers the two actual component representatives. -/
theorem cut_mk {t : Flag G} (h : left B ≠ right B) (f : B.Contraction t) :
    cut B h (Quotient.mk _ ⟨G, t⟩) = some (pair B h f) := by
  classical
  simp only [cut, Quotient.liftOn_mk, dif_pos (show Nonempty (B.Contraction t) from ⟨f⟩)]
  congr
  exact Subsingleton.elim _ _

/-- Cutting the oriented edge removes its codimension and keeps every decoration
on one of the two components, including both independent attaching cotangents. -/
theorem pair_codimension {t : Flag G} (h : left B ≠ right B) (f : B.Contraction t) :
    (pair B h f).1.codimension + (pair B h f).2.codimension + 1 = G.codimension := by
  let P := partition B f h
  change ((G.cutSeparating P t.2).relabel _).codimension +
    ((G.cutSeparating P (Equiv.swap 0 1 t.2)).relabel _).codimension + 1 = _
  rw [DecoratedStableGraph.relabel_codimension, DecoratedStableGraph.relabel_codimension]
  have hs (d : Fin 2 → ℕ) : ∀ b, d b + d (Equiv.swap 0 1 b) = d 0 + d 1 := by
    intro b
    fin_cases b
    · rfl
    · exact Nat.add_comm _ _
  rw [hs (fun b ↦ (G.cutSeparating P b).codimension)]
  exact (G.cutSeparating_codimension P).symm

/-- Every nonzero monomial in the formal expansion decodes on the specified
normalization in the total codimension of the original input stratum. -/
theorem cut_on_support {g : ℕ} (h : left B ≠ right B) (x : TautologicalStratum g S)
    (q : MarkedClass S) (hq : q ∈ (GiventalRefinementEnumeration.onStratum x B).support) :
    ∃ lr, cut B h q = some lr ∧ lr.1.codimension + lr.2.codimension = x.codimension := by
  obtain ⟨he, _, hd⟩ := GiventalRefinementSupport.onStratum_support x B q hq
  induction q using Quotient.inductionOn with
  | _ z =>
    obtain ⟨f⟩ := he
    exact ⟨_, cut_mk B h f, Nat.add_right_cancel ((pair_codimension B h f).trans hd)⟩

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

/-- Cohomology of the ordered boundary normalization over the packet field or ring. -/
abbrev Target (C : StableCurveCohomology K) :=
  C.H (B.graph.genus (left B)) (Option (Mark B (left B))) ⊗[K]
    C.H (B.graph.genus (right B)) (Option (Mark B (right B)))

/-- The geometric pullback from the original marking type and ambient genus.
Both factor stabilities, their order and the label exchange come from the boundary. -/
def geometricPullback (C : StableCurveCohomology K) (h : left B ≠ right B) :
    C.H B.graph.totalGenus S →ₐ[K] Target B C :=
  let sL := factor_stable B h B.first
  let sR := factor_stable B h (Equiv.swap 0 1 B.first)
  let s := sL.separating sR
  let rename := C.rename _ S _ ((StableArity.equiv (labels B h)).mp s) s (labels B h).symm
  let genus := EvenGradedAlgebra.congr (congrArg (fun i ↦ C.H i S) (genus_sum B h).symm)
  (C.separating _ _ _ _ sL sR).comp (genus.trans rename).toAlgHom

/-- Pullback to this ordered separating boundary preserves total codimension. -/
theorem geometricPullback_degree (h : left B ≠ right B) {d : ℕ} {v : C.H B.graph.totalGenus S}
    (hv : v ∈ (C.H B.graph.totalGenus S).degree d) :
    geometricPullback B C h v ∈ tensorDegree
      (C.H (B.graph.genus (left B)) (Option (Mark B (left B))))
      (C.H (B.graph.genus (right B)) (Option (Mark B (right B)))) d := by
  apply C.separating_degree
  apply C.rename_degree
  have transport {g j : ℕ} (e : g = j) (z : C.H g S) (hz : z ∈ (C.H g S).degree d) :
      EvenGradedAlgebra.congr (congrArg (fun i ↦ C.H i S) e) z ∈ (C.H j S).degree d := by
    subst j
    exact hz
  exact transport (genus_sum B h).symm v hv

variable (ZL : StrataRealization C (B.graph.genus (left B)) (Option (Mark B (left B))))
    (ZR : StrataRealization C (B.graph.genus (right B)) (Option (Mark B (right B))))

/-- Realize an arbitrary finite combination of marked graph outputs on the ordered
separating normalization. Automorphism divisors are already in the input coefficients. -/
def realize (h : left B ≠ right B) : (MarkedClass S →₀ K) →ₗ[K] Target B C :=
  Finsupp.linearCombination K (fun q ↦ (cut B h q).elim 0
    (fun lr ↦ ZL.map (StrataModule.basis lr.1) ⊗ₜ[K] ZR.map (StrataModule.basis lr.2)))

/-- A marked basis term of weight r contributes exactly r times the product class. -/
theorem realize_single {t : Flag G} (h : left B ≠ right B) (f : B.Contraction t) (r : K) :
    realize B ZL ZR h (Finsupp.single (Quotient.mk _ ⟨G, t⟩) r) =
      r • (ZL.map (StrataModule.basis (pair B h f).1) ⊗ₜ[K]
        ZR.map (StrataModule.basis (pair B h f).2)) := by
  rw [realize, Finsupp.linearCombination_single, cut_mk B h f]
  rfl

open GiventalRefinementPacket GiventalRefinementEnumeration

/-- The realized expansion preserves codimension in the even Künneth grading
for every input, through all common refinements and signed orbit coefficients. -/
theorem realize_rawBasis_degree {g : ℕ} (h : left B ≠ right B) (x : TautologicalStratum g S) :
    realize B ZL ZR h (extend K (rawBasis x B)) ∈ tensorDegree
      (C.H (B.graph.genus (left B)) (Option (Mark B (left B))))
      (C.H (B.graph.genus (right B)) (Option (Mark B (right B)))) x.codimension := by
  classical
  rw [realize, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro q hq
  have hmem : q ∈ (onStratum x B).support := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp hq
    rw [extend_apply, rawBasis, Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hn,
      smul_zero, map_zero]
  obtain ⟨lr, hc, he⟩ := cut_on_support B h x q hmem
  apply Submodule.smul_mem
  rw [hc, ← he]
  exact tmul_mem_tensorDegree _ _ (ZL.map_basis_degree lr.1) (ZR.map_basis_degree lr.2)

/-- The raw input contributes zero above the dimension of the normalization.
One of the two homogeneous factors must vanish in every surviving tensor. -/
theorem realize_rawBasis_of_dimension_lt {g : ℕ} (h : left B ≠ right B)
    (sL : StableArity (B.graph.genus (left B)) (Option (Mark B (left B))))
    (sR : StableArity (B.graph.genus (right B)) (Option (Mark B (right B))))
    (x : TautologicalStratum g S)
    (hd : StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B))) < x.codimension) :
    realize B ZL ZR h (extend K (rawBasis x B)) = 0 := by
  exact GiventalDimensionOneSewing.tensor_zero_above_dimensions sL sR hd
    (realize_rawBasis_degree B ZL ZR h x)

/-- Above the normalization dimension the geometric pullback of every input stratum
equals the full realized common-refinement sum. Both vanish by their proved gradings. -/
theorem pullback_eq_refinement_of_dimension_lt (h : left B ≠ right B)
    (Z : StrataRealization C B.graph.totalGenus S) (x : TautologicalStratum B.graph.totalGenus S)
    (hd : StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B))) < x.codimension) :
    geometricPullback B C h (Z.map (StrataModule.basis x)) =
      realize B ZL ZR h (extend K (rawBasis x B)) := by
  let sL := factor_stable B h B.first
  let sR := factor_stable B h (Equiv.swap 0 1 B.first)
  rw [realize_rawBasis_of_dimension_lt B ZL ZR h sL sR x hd]
  exact GiventalDimensionOneSewing.tensor_zero_above_dimensions sL sR hd
    (geometricPullback_degree B h (Z.map_basis_degree x))

end AxiomaticGW.GKM.GiventalRefinementSeparatingRealization
