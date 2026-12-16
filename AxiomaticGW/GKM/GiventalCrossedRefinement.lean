/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementSeparatingRealization
public import AxiomaticGW.GKM.GiventalRationalTailDecoratedCrossing
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness

/-! # Incompatible labelled separating boundaries in the finite refinement sum

Contracting a common refinement to its input can merge the endpoints of only
the one distinguished boundary edge. Thus two different input vertices cannot
both carry markings on opposite sides of the specified boundary. The resulting
whole raw-basis expansion vanishes before evaluating any graph decorations.
For an input with a rational wing, positive genus can replace complementary
markings. The realized expansion then agrees with geometric restriction for
a relabelled bridge decorated by arbitrary labelled psi and positive kappa powers.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCrossedRefinement

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementEnumeration GiventalRefinementSupport GiventalRefinementPacket
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S} {B : OrderedBoundary S}

/-- Two markings at this input vertex lie on distinct boundary components. -/
def Across (H : DecoratedStableGraph S) (B : OrderedBoundary S) (v : Vertex H) : Prop :=
  ∃ a b : S, H.graph.legVertex a = v ∧ H.graph.legVertex b = v ∧
    B.graph.legVertex a ≠ B.graph.legVertex b

/-- Four labelled markings witness an incompatible pair of vertex partitions. -/
def Crossed (H : DecoratedStableGraph S) (B : OrderedBoundary S) : Prop :=
  ∃ v w : Vertex H, v ≠ w ∧ Across H B v ∧ Across H B w

/-- Any fibre containing two vertices from distinct boundary components is the
fibre of the contracted distinguished edge. -/
theorem split_fibre {m : Maps G H} (f : VertexMap m) (k : B.Contraction m.boundary)
    {v w : Vertex G} (hf : f.toFun v = f.toFun w) (hk : k.vertex v ≠ k.vertex w) :
    f.toFun v = f.toFun (G.graph.endpoint m.boundary.1 0) := by
  have hne : v ≠ w := fun e ↦ hk (congrArg k.vertex e)
  obtain ⟨he, hv, _⟩ := ((fiber_iff m v w).mp ((f.same v w).mpr hf)).resolve_left hne
  exact (f.same ..).mp ((fiber_iff m _ _).mpr (Or.inr ⟨he, hv, Or.inl rfl⟩))

private theorem across_at {m : Maps G H} (f : VertexMap m) (k : B.Contraction m.boundary)
    (marks : ∀ s : S, f.toFun (G.graph.legVertex s) = H.graph.legVertex s)
    {v : Vertex H} (cross : Across H B v) :
    v = f.toFun (G.graph.endpoint m.boundary.1 0) := by
  obtain ⟨a, b, ha, hb, split⟩ := cross
  have va := (marks a).trans ha
  have vb := (marks b).trans hb
  apply va.symm.trans (split_fibre f k (va.trans vb.symm) ?_)
  simpa only [k.markings] using split

/-- Every candidate common refinement fails at least one of the two contractions
when the input and prescribed boundary exhibit four crossed markings. -/
theorem no_admissible (cross : Crossed H B) (m : Maps G H) (hc : ContractsTo m)
    (k : B.Contraction m.boundary) : False := by
  obtain ⟨v, w, hvw, hvc, hwc⟩ := cross
  obtain ⟨f, marks, _⟩ := hc
  exact hvw ((across_at f k marks hvc).trans (across_at f k marks hwc).symm)

/-- An empty admissible correspondence annihilates the entire orbit-normalized
expansion, at every marked decorated output. -/
theorem onStratum_of_no_admissible (H : DecoratedStableGraph S) (B : OrderedBoundary S) {g : ℕ}
    (hg : H.graph.totalGenus = g)
    (hn : ∀ (G : DecoratedStableGraph S) (m : Maps G H), ContractsTo m →
      B.Contraction m.boundary → False) :
    onStratum (TautologicalStratum.mk H hg) B = 0 := by
  subst g
  rw [onStratum_mk]
  ext q
  change expansion H B q = 0
  by_contra h
  obtain ⟨_, _, ⟨w⟩⟩ := expansion_witness H B q (Finsupp.mem_support_iff.mpr h)
  exact hn _ w.maps w.contracts w.boundary

/-- The full formal sum for the decorated input is zero on a crossed boundary. -/
theorem onStratum_eq_zero (H : DecoratedStableGraph S) (B : OrderedBoundary S) {g : ℕ}
    (hg : H.graph.totalGenus = g) (cross : Crossed H B) :
    onStratum (TautologicalStratum.mk H hg) B = 0 :=
  onStratum_of_no_admissible H B hg fun _ m ↦ no_admissible cross m

/-- Vanishing persists in the raw convention used by the imported packet. -/
theorem rawBasis_eq_zero (H : DecoratedStableGraph S) (B : OrderedBoundary S) {g : ℕ}
    (hg : H.graph.totalGenus = g) (cross : Crossed H B) :
    rawBasis (TautologicalStratum.mk H hg) B = 0 := by
  rw [rawBasis, onStratum_eq_zero H B hg cross, smul_zero]

/-- Every retained input edge has at least one branch away from this vertex.
This includes every vertex of a separating one-edge input. -/
def NoLoopAt (H : DecoratedStableGraph S) (v : Vertex H) : Prop :=
  ∀ t : Flag H, ¬ (atFlag H t = v ∧ atFlag H (mate t) = v)

/-- A side has a tail marking, together with either positive arithmetic genus
or an old marking off the tail. -/
def MeetsComplement (H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (v : Vertex H) (w : B.Vertex) : Prop :=
  (∃ s, H.graph.legVertex s = v ∧ B.graph.legVertex s = w) ∧
    (0 < B.graph.genus w ∨ ∃ s, H.graph.legVertex s ≠ v ∧ B.graph.legVertex s = w)

/-- Two boundary components each meet the rational wing and require part of
the other input vertex. No condition is placed on the genus of that vertex. -/
def RationalCrossed (H : DecoratedStableGraph S) (B : OrderedBoundary S) : Prop :=
  ∃ tail main : Vertex H, H.graph.genus tail = 0 ∧ NoLoopAt H tail ∧
    (∀ v, v ≠ tail → v = main) ∧ ∃ l r : B.Vertex, l ≠ r ∧
      MeetsComplement H B tail l ∧ MeetsComplement H B tail r

/-- If a boundary component lies entirely in a genus-zero input fibre, its
arithmetic genus is zero unless an input loop at that vertex survives there. -/
private theorem rational_component {m : Maps G H} (f : VertexMap m)
    (k : B.Contraction m.boundary) {tail : Vertex H} (hgen : f.arithmeticGenus tail = 0)
    (hl : NoLoopAt H tail) {w : B.Vertex} (inside : ∀ v, k.vertex v = w → f.toFun v = tail) :
    B.graph.genus w = 0 := by
  classical
  let vs := Finset.univ.filter (fun v : Vertex G ↦ k.vertex v = w)
  let es := Finset.univ.filter (fun j : Fin G.graph.edgeCount ↦
    j ≠ m.boundary.1 ∧ k.vertex (G.graph.endpoint j 0) = w)
  have no_edges : es = ∅ := by
    apply Finset.filter_false_of_mem
    intro j _ hj
    obtain ⟨t, ht⟩ := (in_range_input m (j, 0)).mpr
      ((m.jointCover j).resolve_left hj.1)
    have hmate : m.input (mate t) = (j,1) :=
      (m.paired t).trans (show mate (m.input t) = (j,1) by rw [ht]; rfl)
    have hw1 : k.vertex (G.graph.endpoint j 1) = w := ((k.same _ _).mp
      (.single ⟨⟨j, hj.1⟩, Or.inr ⟨rfl, rfl⟩⟩)).trans hj.2
    apply hl t
    constructor
    · rw [← f.incident t, ht]
      exact inside _ hj.2
    · rw [← f.incident (mate t), hmate]
      exact inside _ hw1
  have gen : ∑ v ∈ vs, G.graph.genus v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hin := (f.mem_verticesOver _ _).mpr (inside v (Finset.mem_filter.mp hv).2)
    have le : G.graph.genus v ≤ ∑ u ∈ f.verticesOver tail, G.graph.genus u :=
      Finset.single_le_sum (fun u _ ↦ Nat.zero_le (G.graph.genus u)) hin
    unfold VertexMap.arithmeticGenus at hgen
    omega
  obtain ⟨v, hv⟩ := k.onto w
  have pos : 0 < vs.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  rw [← k.genera]
  change (∑ v ∈ vs, G.graph.genus v) + (es.card + 1 - vs.card) = 0
  rw [gen, no_edges, Finset.card_empty]
  omega

private theorem outside {m : Maps G H} (f : VertexMap m) (k : B.Contraction m.boundary)
    (marks : ∀ s : S, f.toFun (G.graph.legVertex s) = H.graph.legVertex s)
    {tail : Vertex H} (hgen : f.arithmeticGenus tail = 0) (hl : NoLoopAt H tail) {w : B.Vertex}
    (meet : MeetsComplement H B tail w) :
    ∃ v, k.vertex v = w ∧ f.toFun v ≠ tail := by
  by_contra! inside
  rcases meet.2 with hg | ⟨s, hnot, hside⟩
  · exact hg.ne' (rational_component f k hgen hl inside)
  · exact hnot ((marks s).symm.trans (inside _ ((k.markings s).trans hside)))

/-- Positive genus can replace a missing complementary marking on either
side of a split rational input vertex. All admissible refinements disappear. -/
theorem no_rational_admissible (cross : RationalCrossed H B) (m : Maps G H)
    (hc : ContractsTo m) (k : B.Contraction m.boundary) : False := by
  obtain ⟨tail, main, ht, hl, other, l, r, hne, hleft, hright⟩ := cross
  obtain ⟨f, marks, genera⟩ := hc
  have hz := (genera tail).trans ht
  obtain ⟨v, kv, fv⟩ := outside f k marks hz hl hleft
  obtain ⟨w, kw, fw⟩ := outside f k marks hz hl hright
  obtain ⟨a, ha, hla⟩ := hleft.1
  obtain ⟨b, hb, hrb⟩ := hright.1
  have fromTail := across_at f k marks (show Across H B tail from
    ⟨a, b, ha, hb, fun eq ↦ hne (hla.symm.trans (eq.trans hrb))⟩)
  have fromMain := split_fibre f k ((other _ fv).trans (other _ fw).symm)
    (fun eq ↦ hne (kv.symm.trans (eq.trans kw)))
  exact fv (fromMain.trans fromTail.symm)

/-- The full normalized expansion vanishes for a crossed rational wing, including
when a positive-genus side carries no marking outside the wing. -/
theorem onStratum_rational_eq_zero (H : DecoratedStableGraph S) (B : OrderedBoundary S) {g : ℕ}
    (hg : H.graph.totalGenus = g) (cross : RationalCrossed H B) :
    onStratum (TautologicalStratum.mk H hg) B = 0 :=
  onStratum_of_no_admissible H B hg fun _ m ↦ no_rational_admissible cross m

theorem rawBasis_rational_eq_zero (H : DecoratedStableGraph S) (B : OrderedBoundary S) {g : ℕ}
    (hg : H.graph.totalGenus = g) (cross : RationalCrossed H B) :
    rawBasis (TautologicalStratum.mk H hg) B = 0 := by
  rw [rawBasis, onStratum_rational_eq_zero H B hg cross, smul_zero]

section Tail
open GiventalRefinementSeparatingRealization GiventalNodeFactorization

variable {d : ℕ} {M T : Type} [Fintype M] [Fintype T]
variable (B : OrderedBoundary S) (h : left B ≠ right B)
variable (m : StableArity d (Option M)) (k : StableArity 0 (Option T)) (q : M ⊕ T ≃ S)

include h in
/-- A literal relabelled rational-tail graph satisfies the combinatorial criterion
with arbitrary decorations on its vertices, old legs and node branches. -/
theorem rationalCrossed_bridge (H : DecoratedStableGraph S)
    (shape : H.graph = (bridge m k).graph.graph.relabel q)
    (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
    (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
    (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
    (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
    RationalCrossed H B := by
  cases H with
  | mk graph kp lp hp =>
    cases shape
    have oldM (a : M) :
        ((bridge m k).graph.graph.relabel q).legVertex (q (.inl a)) = (0 : Fin 2) := by
      change (bridge m k).graph.graph.legVertex (q.symm (q (.inl a))) = (0 : Fin 2)
      rw [Equiv.symm_apply_apply]
      rfl
    have oldT (t : T) :
        ((bridge m k).graph.graph.relabel q).legVertex (q (.inr t)) = (1 : Fin 2) := by
      change (bridge m k).graph.graph.legVertex (q.symm (q (.inr t))) = (1 : Fin 2)
      rw [Equiv.symm_apply_apply]
      rfl
    refine ⟨(1 : Fin 2), (0 : Fin 2), rfl, ?_, ?_, left B, right B, h, ?_, ?_⟩
    · rintro ⟨i, b⟩
      change Fin 1 at i
      fin_cases i
      fin_cases b
      · exact fun hflag ↦ Fin.zero_ne_one hflag.1
      · exact fun hflag ↦ Fin.zero_ne_one hflag.2
    · intro v hv
      change Fin 2 at v
      fin_cases v
      · rfl
      · exact (hv rfl).elim
    · obtain ⟨t, ht⟩ := xl
      refine ⟨⟨_, oldT t, ht⟩, ml.imp_right ?_⟩
      exact fun ⟨a, ha⟩ ↦ ⟨_, fun eq ↦ Fin.zero_ne_one ((oldM a).symm.trans eq), ha⟩
    · obtain ⟨t, ht⟩ := xr
      refine ⟨⟨_, oldT t, ht⟩, mr.imp_right ?_⟩
      exact fun ⟨a, ha⟩ ↦ ⟨_, fun eq ↦ Fin.zero_ne_one ((oldM a).symm.trans eq), ha⟩

open PsiBoundaryExpansion GiventalRationalTailDecorations

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (D : GluingForgetfulCompatibility F N)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (htail : TailForgetCompatible C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)

open scoped TensorProduct

include D Q Kψ hK htail in
private theorem transported_pullback_zero {L R : Type} [Fintype L] [Fintype R] {g j : ℕ}
    (l : StableArity g (Option L)) (r : StableArity j (Option R)) (e : d = g + j)
    (f : S ≃ L ⊕ R) (a : C.H d (Option M)) (w : MvPolynomial (Option T ⊕ ℕ+) K)
    (xl : ∃ t s, f (q (.inr t)) = .inl s) (xr : ∃ t v, f (q (.inr t)) = .inr v)
    (ml : 0 < g ∨ ∃ i s, f (q (.inl i)) = .inl s)
    (mr : 0 < j ∨ ∃ i v, f (q (.inl i)) = .inr v) :
    C.separating g j L R l r (C.rename _ _ _ ((StableArity.equiv f.symm).mp (l.separating r))
      (l.separating r) f (EvenGradedAlgebra.congr (congrArg (fun n ↦ C.H n S) e)
        (C.rename d _ _ (m.separating k) ((StableArity.equiv q).mp (m.separating k)) q
          (F.push d 0 M T m k (a ⊗ₜ[K] evaluate U P k w))))) = 0 := by
  subst d
  change C.separating g j L R l r (C.rename _ _ _ _ _ f (C.rename _ _ _ _ _ q
    (F.push (g+j) 0 M T m k _))) = 0
  rw [← AlgEquiv.trans_apply, ← C.rename_trans]
  exact GiventalRationalTailDecoratedCrossing.vanishing
    U F P D Q Kψ hK htail l r m k (q.trans f) a w xl xr ml mr

include D Q Kψ hK htail in
private theorem geometric_zero (m : StableArity B.graph.totalGenus (Option M))
    (a : C.H B.graph.totalGenus (Option M)) (w : MvPolynomial (Option T ⊕ ℕ+) K)
    (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
    (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
    (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
    (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
    geometricPullback B C h (C.rename _ _ _ (m.separating k)
      ((StableArity.equiv q).mp (m.separating k)) q
      (F.push _ 0 M T m k (a ⊗ₜ[K] evaluate U P k w))) = 0 := by
  have here {s : S} (hs : B.graph.legVertex s = left B) :
      (labels B h).symm s = .inl ⟨s, hs⟩ := (labels B h).symm_apply_eq.mpr rfl
  have there {s : S} (hs : B.graph.legVertex s = right B) :
      (labels B h).symm s = .inr ⟨s, hs⟩ := (labels B h).symm_apply_eq.mpr rfl
  exact transported_pullback_zero m k q U F P D Q Kψ hK htail
    (factor_stable B h B.first) (factor_stable B h (Equiv.swap 0 1 B.first)) (genus_sum B h).symm
    (labels B h).symm a w (xl.imp fun t ht ↦ ⟨_, here ht⟩)
    (xr.imp fun t ht ↦ ⟨_, there ht⟩) (ml.imp_right fun v ↦ v.imp fun a ha ↦ ⟨_, here ha⟩)
    (mr.imp_right fun v ↦ v.imp fun a ha ↦ ⟨_, there ha⟩)

include D Q Kψ hK htail in
/-- For an independently cotangent-decorated rational tail, the ambient geometric
pullback and the realized full raw expansion agree on every crossed separating
presentation, even when positive genus replaces missing complementary markings. -/
theorem pullback_eq_realize (m : StableArity B.graph.totalGenus (Option M))
    (p : Option M → ℕ) (b : Option T → ℕ)
    (hc : ((bridge m k).relabel q).Compatible Z F N)
    (hp : ((bridge m k).relabel q).CotangentCompatible Z P)
    (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
    (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
    (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
    (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
    let x := ((bridge m k).relabel q).decoratedStratum (p, b)
    geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) =
      realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) := by
  dsimp only
  let y := (bridge m k).relabel q
  let input := y.decoratedGraph (p, b)
  have cross := rationalCrossed_bridge B h m k q input rfl xl xr ml mr
  rw [GluingExpression.decoratedStratum, rawBasis_rational_eq_zero _ _ _ cross,
    extend, Finsupp.mapRange_zero, map_zero]
  have replay := GluingExpression.map_decoratedStratum_eq_classValue Z F N P y (p, b) hc hp
  refine (congrArg (geometricPullback B C h) replay).trans ?_
  simpa only [y, bridge, GluingExpression.decoratedClassValue, evaluate_cotangents] using
    geometric_zero B h k q U F P D Q Kψ hK htail m
    (P.monomial _ _ m p) (cotangents K b) xl xr ml mr

include D Q Kψ hK htail in
/-- Agreement of the two actual restrictions for a submitted bridge with independent
positive kappa and psi powers on both vertices. Only the genus-zero realization
needs the universal corolla laws since every main-vertex class is permitted. -/
theorem pullback_eq_realize_kappa (m : StableArity B.graph.totalGenus (Option M))
    (α β : ℕ+ →₀ ℕ) (p : Option M → ℕ) (b : Option T → ℕ)
    (hs : (Z _ (Option M)).SeparatingCompatible (Z 0 (Option T)) (Z _ (M ⊕ T)) F m k)
    (hr : (Z _ (M ⊕ T)).RelabelCompatible (Z _ S) (m.separating k)
      ((StableArity.equiv q).mp (m.separating k)) q)
    (hc : ∀ (V : Type) [Fintype V] (s : StableArity 0 V),
      (Z 0 V).CorollaForgetfulCompatible (Z 0 (Option V)) U s)
    (hψ : ∀ (V : Type) [Fintype V] (s : StableArity 0 V), (Z 0 V).LegPsiCompatible P s)
    (h₁ : ∀ (V : Type) [Fintype V] (s : StableArity 0 V),
      (Z 0 V).map (StrataModule.basis (TautologicalStratum.fundamental 0 V s)) = 1)
    (xl : ∃ t, B.graph.legVertex (q (.inr t)) = left B)
    (xr : ∃ t, B.graph.legVertex (q (.inr t)) = right B)
    (ml : 0 < B.graph.genus (left B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = left B)
    (mr : 0 < B.graph.genus (right B) ∨ ∃ a, B.graph.legVertex (q (.inl a)) = right B) :
    let main := TautologicalStratum.oneVertex _ _ m α p
    let tail := TautologicalStratum.oneVertex 0 _ k β b
    let x := (main.separating tail).relabel q
    geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) =
      realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) := by
  dsimp only
  let x := DecoratedStableGraph.oneVertex _ _ m α p
  let y := DecoratedStableGraph.oneVertex 0 _ k β b
  let input := (x.separating y).relabel q
  have cross := rationalCrossed_bridge B h m k q input rfl xl xr ml mr
  have hg : input.graph.totalGenus = B.graph.totalGenus := calc
    _ = x.graph.totalGenus + y.graph.totalGenus := x.graph.separating_totalGenus y.graph
    _ = B.graph.totalGenus + 0 := congrArg₂ (· + ·)
      (DecoratedStableGraph.oneVertex_totalGenus _ _ m α p)
      (DecoratedStableGraph.oneVertex_totalGenus _ _ k β b)
    _ = _ := Nat.add_zero _
  have hz := rawBasis_rational_eq_zero input B hg cross
  have raw : rawBasis (((TautologicalStratum.oneVertex _ _ m α p).separating
      (TautologicalStratum.oneVertex 0 _ k β b)).relabel q) B = 0 := hz
  rw [raw, extend, Finsupp.mapRange_zero, map_zero]
  let main := TautologicalStratum.oneVertex _ _ m α p
  let tail := TautologicalStratum.oneVertex _ _ k β b
  let ren := C.rename _ _ _ (m.separating k) ((StableArity.equiv q).mp (m.separating k)) q
  have replay := (hr (main.separating tail)).trans (congrArg ren (hs main tail))
  refine (congrArg (geometricPullback B C h) replay).trans ?_
  dsimp only [ren, tail]
  rw [StrataRealization.map_decorated_corolla (Z 0) U P hc hψ h₁ N Q Kψ hK htail]
  let w := cotangents K b * β.prod (fun i n ↦ MvPolynomial.X (.inr i) ^ n)
  have hw : evaluate U P k w =
      P.monomial _ _ k b * β.prod (fun i n ↦ P.kappa U 0 _ k i.val ^ n) := by
    rw [show w = _ from rfl, map_mul, evaluate_cotangents]
    simp only [Finsupp.prod, map_prod, map_pow, evaluate, MvPolynomial.aeval_X, Sum.elim_inr]
  rw [← hw]
  exact geometric_zero B h k q U F P D Q Kψ hK htail m _ w xl xr ml mr

end Tail

end AxiomaticGW.GKM.GiventalCrossedRefinement
