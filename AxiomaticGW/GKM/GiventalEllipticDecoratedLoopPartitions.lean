/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleDecoratedLoop
public import AxiomaticGW.GKM.GiventalEllipticHandlePartitions
public import AxiomaticGW.Tautological.DecoratedGluing

/-! # The elliptic single-node cotangent on labelled transverse partitions

A fixed ordered cut leaves one internal edge. Summing its two branch
decorations descends through marked graph isomorphism. The free action on
cut flags cancels the parallel graph's automorphism order, leaving each
left and right attaching cotangent once on every labelled normalization divisor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticDecoratedLoopPartitions

open GiventalNodeOrbits GiventalRefinementTerms GiventalRefinementOrbits GiventalRefinementTransport
open GiventalRefinementEnumeration GiventalHandleTransverse GiventalEllipticHandleExpansion
open GiventalEllipticSelfPullback GiventalEllipticHandlePartitions GiventalHandleCutInjective
open GiventalHandleDecoratedLoop GiventalRefinementDecoration
variable {S : Type} [Fintype S]

/-- Power one at the retained attaching flag on the left (zero) or right (one). -/
def nodeStratum {V : Type} [Fintype V] (q : Split V) (d : Fin 2) : TautologicalStratum 0 V :=
  q.expression.decoratedStratum
    (Option.elim' (if d = 0 then 1 else 0) (fun _ ↦ 0),
     Option.elim' (if d = 1 then 1 else 0) (fun _ ↦ 0))

private theorem other_equiv {n m : ℕ} (h : n = 2) (k : m = 2) (f : Fin n ≃ Fin m) (j : Fin n) :
    f (other h j) = other k (f j) := by
  subst n; subst m
  exact (show ∀ (f : Equiv.Perm (Fin 2)) (j : Fin 2), f (other rfl j) = other rfl (f j)
    by decide +kernel) f j

private def placements (Γ : StableGraphCode S) (t : Flag (bare Γ)) : MarkedClass S →₀ ℚ :=
  if he : Γ.edgeCount = 2 then
    ∑ d : Fin 2, Finsupp.single (term (bare Γ) t (Finsupp.single (.flag (other he t.1,d)) 1)) 1
  else 0

private theorem placements_iso {Γ Δ : StableGraphCode S} (a : Γ.Iso Δ) (t : Flag (bare Γ)) :
    placements Γ t = placements Δ (flags (bareIso a) t) := by
  unfold placements
  by_cases he : Γ.edgeCount = 2
  · have hd := a.edgeCount_eq.symm.trans he
    rw [dif_pos he, dif_pos hd]
    let j := other he t.1
    apply Fintype.sum_equiv (a.branchEquiv j)
    intro d
    apply congrArg (fun q : MarkedClass S ↦ Finsupp.single q (1 : ℚ))
    have hi := term_iso (bareIso a) t (Finsupp.single (.flag (j,d)) 1)
    rw [Finsupp.mapDomain_single] at hi
    change term (bare Δ) _ (Finsupp.single (.flag (a.edgeEquiv j,a.branchEquiv j d)) 1) = _ at hi
    have hj : a.edgeEquiv j = other hd ((flags (bareIso a)) t).1 := other_equiv he hd a.edgeEquiv _
    rw [hj] at hi
    exact hi.symm
  · rw [dif_neg he, dif_neg (fun h ↦ he (a.edgeCount_eq.trans h))]

private def placed (q : MarkedClass S) : MarkedClass S →₀ ℚ :=
  Quotient.liftOn q (fun z ↦ placements z.graph.graph z.boundary) fun z w ⟨a,ht⟩ ↦ by
    exact (placements_iso a.graphIso z.boundary).trans (congrArg (placements _) ht)

private theorem parallel_weight (Γ : StableGraphCode S) (he : Γ.edgeCount = 2)
    (hp : ∀ j, Function.Bijective (Γ.endpoint j)) :
    weight Γ = ∑ q ∈ markings Γ, placed q := by
  classical
  let G := bare Γ
  let f (t : Flag G) := term G t 0
  have aut : (G.automorphismCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne'
  have maps : ∀ t ∈ (Finset.univ : Finset (Flag G)), f t ∈ markings Γ :=
    fun t ht ↦ Finset.mem_image_of_mem f ht
  rw [weight, dif_pos he]
  have eq (t : Flag G) : (∑ d : Fin 2, Finsupp.single (term G t
      (Finsupp.single (.flag (other he t.1,d)) 1)) (1 : ℚ)) = placements Γ t :=
    by rw [placements, dif_pos he]
  refine Eq.trans (congrArg (fun z : MarkedClass S →₀ ℚ ↦ (G.automorphismCount : ℚ)⁻¹ • z)
    (Finset.sum_congr rfl (fun t _ ↦ eq t))) ?_
  rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
  have same : ∀ u ∈ Finset.univ.filter (fun u : Flag G ↦ f u = f t),
      placements Γ u = placed (f t) := fun u hu ↦ congrArg placed (Finset.mem_filter.mp hu).2
  rw [Finset.sum_congr rfl same, Finset.sum_const, GiventalHandleParallel.fibre_card Γ he hp t,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ aut, one_smul]

private theorem labelled_placement (n : ℕ) (e : Old n ≃ S) (i : Index n) (d : Fin 2) :
    let q := labelled n e i
    let Γ := q.expression.nonseparating.graph.graph
    term (bare Γ) (gluedFlag n e i) (Finsupp.single (.flag ((0 : Fin 2),d)) 1) =
      reglueClass (nodeStratum q d) := by
  classical
  let q := labelled n e i
  let p : q.expression.CotangentDecoration :=
    (Option.elim' (if d = 0 then 1 else 0) (fun _ ↦ 0),
     Option.elim' (if d = 1 then 1 else 0) (fun _ ↦ 0))
  let D := q.expression.decoratedGraph p
  let G := bare q.expression.nonseparating.graph.graph
  let u : Symbol G →₀ ℕ := Finsupp.single (.flag ((0 : Fin 2),d)) 1
  have leg (j : Option (Option S)) : D.legPsiPower j = 0 := by
    change ((GiventalNodeFactorization.bridge q.hl q.hr).decoratedGraph p).legPsiPower
      (q.labels.symm j) = 0
    cases q.labels.symm j <;> rfl
  apply Quotient.sound
  refine ⟨{ graphIso := StableGraphCode.Iso.refl G.graph
            kappaPower_comm := ?_
            legPsiPower_comm := ?_
            halfEdgePsiPower_comm := ?_ }, rfl⟩
  · intro v j
    change D.kappaPower v j = u (.kappa v j)
    rw [show u (.kappa v j) = 0 from Finsupp.single_eq_of_ne (by intro eq; cases eq)]
    change Fin 2 at v
    fin_cases v <;> rfl
  · intro j
    exact (leg (some (some j))).trans (Finsupp.single_eq_of_ne (by intro eq; cases eq)).symm
  · intro j b
    change D.nonseparating.halfEdgePsiPower j b = u (.flag (j,b))
    change Fin 2 at j
    fin_cases j
    · change D.nonseparating.halfEdgePsiPower (Fin.castSucc (0 : Fin 1)) b = _
      rw [DecoratedStableGraph.nonseparating_halfEdgePsi_castSucc]
      fin_cases b <;> fin_cases d <;> simp [u] <;> rfl
    · have zero (c : Fin 2) : u (.flag ((1 : Fin 2),c)) = 0 := by
        apply Finsupp.single_eq_of_ne
        intro eq
        have z := congrArg Prod.fst (Variable.flag.inj eq)
        exact (by decide : (1 : Fin 2) ≠ 0) z
      fin_cases b
      · exact D.nonseparating_halfEdgePsi_last_zero.trans ((leg none).trans (zero 0).symm)
      · exact D.nonseparating_halfEdgePsi_last_one.trans ((leg (some none)).trans (zero 1).symm)

private theorem placed_incidence (n : ℕ) (e : Old n ≃ S) (i : Index n) :
    placed (incidence n e i) =
      ∑ d : Fin 2, Finsupp.single (reglueClass (nodeStratum (labelled n e i) d)) 1 := by
  let q := labelled n e i
  let Γ := q.expression.nonseparating.graph.graph
  change placements Γ (gluedFlag n e i) = _
  have he : Γ.edgeCount = 2 := rfl
  rw [placements, dif_pos he]
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg (fun z : MarkedClass S ↦ Finsupp.single z (1 : ℚ)) (labelled_placement n e i d)

open Classical in
/-- The transverse part of the formal pullback is indexed by the labelled
partitions, with the retained psi placed once on either original attaching flag. -/
theorem sum_labelled (Δ : StableGraphCode S) (he : Δ.edgeCount = 1) (hg : Δ.totalGenus = 1)
    (n : ℕ) (e : Old n ≃ S) :
    ∑ y ∈ (candidates (bare Δ)).filter (fun y ↦ Shape y.out.1.graph), weight y.out.1.graph =
      ∑ i : Index n, ∑ d : Fin 2,
        Finsupp.single (reglueClass (nodeStratum (labelled n e i) d)) 1 := by
  classical
  have collect : (∑ q ∈ transverse Δ, placed q) =
      ∑ y ∈ (candidates (bare Δ)).filter (fun y ↦ Shape y.out.1.graph), weight y.out.1.graph := by
    rw [transverse, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro y hy
      have sh := (Finset.mem_filter.mp hy).2
      have par := (elliptic (G := bare y.out.1.graph) sh (y.out.2.trans hg)).1
      exact (parallel_weight _ sh.1 par).symm
    · intro y hy z hz hn
      exact disjoint_markings (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hn
  rw [← collect, sum_transverse Δ he hg n e]
  exact Finset.sum_congr rfl (fun i _ ↦ placed_incidence n e i)

/-- Complete marked expansion of the elliptic loop with a single branch cotangent
for either orientation of the input and any numbering of the old labels. -/
theorem raw_labelled (s : StableArity 1 S) (b : Fin 2) (n : ℕ) (e : Old n ≃ S) :
    GiventalRefinementPacket.rawBasis (TautologicalStratum.mk (source s b)
        (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).graph_totalGenus)
        (.handle s) =
      normal s + ∑ i : Index n, ∑ d : Fin 2,
        Finsupp.single (reglueClass (nodeStratum (labelled n e i) d)) 1 := by
  rw [rawBasis_source]
  exact congrArg (normal s + ·) (sum_labelled (source s b).graph rfl
    (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).graph_totalGenus n e)

end AxiomaticGW.GKM.GiventalEllipticDecoratedLoopPartitions
