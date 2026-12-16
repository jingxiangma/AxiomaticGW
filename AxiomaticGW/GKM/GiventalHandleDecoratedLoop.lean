/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalHandleTransverseExpansion
public import AxiomaticGW.GKM.GiventalHandleSelfNormal

/-! # Ordered handle pullback of a loop carrying one internal cotangent

On the shared node, the input cotangent can land on either ordered branch.
Each such identification contributes the usual negative normal factor. On
a transverse refinement the input cotangent stays on the other edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleDecoratedLoop
open GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType GiventalNodeOrbits
open GiventalRefinementTerms GiventalRefinementOrbits GiventalRefinementTransport
open GiventalRefinementEnumeration GiventalRefinementPacket GiventalRefinementDecoration
open GiventalSharedEdgeExpansion GiventalHandleTransverse
open GiventalHandleSelfNormal (loopGraph)
variable {S : Type} [Fintype S] {g : ℕ} (s : StableArity (g + 1) S)

/-- Raw nonseparating incidence decorated by one cotangent at the specified branch. -/
def source (b : Fin 2) : DecoratedStableGraph S :=
  decorate (loopGraph s) (Finsupp.single (.flag ((0 : Fin 1),b)) 1)

/-- The distinguished new marking corresponding to the branch of the raw loop. -/
def branchLabel (b : Fin 2) : Option (Option S) := if b = 0 then none else some none

/-- This input is the raw gluing of the fundamental corolla with the specified
new marking decorated by one cotangent. -/
theorem source_eq_gluing [DecidableEq S] (b : Fin 2) :
    TautologicalStratum.mk (source s b)
        (GiventalNodeFactorization.loop (StableArity.double_option_iff.mpr s)).graph_totalGenus =
      (TautologicalStratum.oneVertex g _ (StableArity.double_option_iff.mpr s) 0
        (Pi.single (branchLabel b) 1)).nonseparating := by
  classical
  let G := DecoratedStableGraph.oneVertex g _ (StableArity.double_option_iff.mpr s) 0
    (Pi.single (branchLabel b) 1)
  apply Quotient.sound
  refine ⟨{ graphIso := StableGraphCode.Iso.refl (source s b).graph
            kappaPower_comm := ?_
            legPsiPower_comm := ?_
            halfEdgePsiPower_comm := ?_ }⟩
  · intro v i
    exact (Finsupp.single_eq_of_ne (by intro h; cases h)).symm
  · intro t
    change Pi.single (branchLabel b) 1 (some (some t)) = Finsupp.single
      (.flag ((0 : Fin 1),b) : Symbol (loopGraph s)) 1 (.leg t)
    rw [Finsupp.single_eq_of_ne (by intro h; cases h)]
    fin_cases b <;> exact Pi.single_eq_of_ne (by intro h; cases h) _
  · intro j d
    have hj : j = (Fin.last 0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
    subst j
    change G.nonseparating.halfEdgePsiPower (Fin.last 0) d =
      Finsupp.single (.flag ((0 : Fin 1),b) : Symbol (loopGraph s)) 1 (.flag (Fin.last 0,d))
    fin_cases d
    · refine (DecoratedStableGraph.nonseparating_halfEdgePsi_last_zero G).trans ?_
      fin_cases b <;> simp [G, branchLabel, DecoratedStableGraph.oneVertex]
    · refine (DecoratedStableGraph.nonseparating_halfEdgePsi_last_one G).trans ?_
      fin_cases b <;> simp [G, branchLabel, DecoratedStableGraph.oneVertex]

/-- The marked power breaks the branch-exchange symmetry of the input divisor. -/
theorem source_automorphisms (b : Fin 2) : (source s b).automorphismCount = 1 := by
  classical
  let H := source s b
  letI := DecoratedStableGraph.isoFintype H H
  have refl (a : H.Iso H) : a = DecoratedStableGraph.Iso.refl H := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · exact Equiv.ext (fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _)
    · exact Equiv.ext (fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _)
    · funext e
      obtain rfl : e = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ _ _
      let σ := a.graphIso.branchEquiv (0 : Fin 1)
      have h := a.halfEdgePsiPower_comm (0 : Fin 1) b
      change Finsupp.single (.flag ((0 : Fin 1),b) : Symbol H) 1
        (.flag (a.graphIso.edgeEquiv (0 : Fin 1), σ b)) = Finsupp.single
          (.flag ((0 : Fin 1),b) : Symbol H) 1 (.flag ((0 : Fin 1),b)) at h
      rw [Finsupp.single_eq_same] at h
      have hb : σ b = b := by
        by_contra hn
        rw [Finsupp.single_eq_of_ne (fun eq ↦ hn (congrArg Prod.snd (Variable.flag.inj eq)))] at h
        contradiction
      exact (show ∀ (σ : Equiv.Perm (Fin 2)) (b : Fin 2), σ b = b → σ = Equiv.refl _
        by decide +kernel) σ b hb
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  exact Fintype.card_eq_one_iff.mpr ⟨DecoratedStableGraph.Iso.refl H, refl⟩

attribute [local instance] StableGraphCode.isoFintype

/-- The signed contribution when the submitted cotangent lands on branch d of the cut. -/
def signedBranch (d : Fin 2) : MarkedClass S →₀ ℚ :=
  let B := OrderedBoundary.handle s
  let G := bare B.graph
  let t : Flag G := (B.edge,B.first)
  let u : Symbol G →₀ ℕ := Finsupp.single (.flag (B.edge,d)) 1
  Neg.neg (Finsupp.single (term G t (u + Finsupp.single (.flag t) 1)) 1 +
    Finsupp.single (term G t (u + Finsupp.single (.flag (mate t)) 1)) 1)

/-- Sum over both placements on the ordered cut, representing the negative square
of the sum of the two new cotangents. -/
def normal : MarkedClass S →₀ ℚ := ∑ d, signedBranch s d

private theorem exponent (b : Fin 2) (i : (source s b).graph.Iso (OrderedBoundary.handle s).graph) :
    exponents (H := source s b) (OrderedBoundary.handle s) i =
      Finsupp.single (.flag ((OrderedBoundary.handle s).edge,i.branchEquiv (0 : Fin 1) b)) 1 := by
  have hi : indices (source s b) = Finsupp.single (.flag ((0 : Fin 1),b)) 1 :=
    indices_decorate _ _
  rw [exponents, hi]
  refine Finsupp.mapDomain_single.trans ?_
  exact congrArg (fun j ↦ Finsupp.single
    (Variable.flag (Γ := (OrderedBoundary.handle s).graph) (j,i.branchEquiv (0 : Fin 1) b)) 1)
    (@Subsingleton.elim (Fin 1) _ (i.edgeEquiv (0 : Fin 1)) (OrderedBoundary.handle s).edge)

private def orientation (b : Fin 2) :
    ((source s b).graph.Iso (OrderedBoundary.handle s).graph) ≃ Fin 2 :=
  Equiv.ofBijective (fun i ↦ i.branchEquiv (0 : Fin 1) b)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun d ↦
      ⟨{ vertexEquiv := Equiv.refl _
         edgeEquiv := Equiv.refl _
         branchEquiv := fun _ ↦ Equiv.swap b d
         legVertex_comm := fun _ ↦ rfl
         endpoint_comm := fun _ _ ↦ @Subsingleton.elim (Fin 1) _ _ _
         genus_comm := fun _ ↦ rfl }, Equiv.swap_apply_left _ _⟩,
      (GiventalHandleSelfNormal.card_identifications s).trans (Fintype.card_fin 2).symm⟩)

/-- Exchanging the two input branches preserves the isomorphism class of the
singly decorated *unordered* loop. The ordered output still distinguishes them. -/
theorem source_stratum_eq (b c : Fin 2) {l : ℕ} (h : (source s b).graph.totalGenus = l) :
    TautologicalStratum.mk (source s b) h = TautologicalStratum.mk (source s c) h := by
  let B := OrderedBoundary.handle s
  let i := (orientation s b).symm c
  have bi := (orientation s b).apply_symm_apply c
  change i.branchEquiv (0 : Fin 1) b = c at bi
  have iso := decorationIso B (source s b) i
  rw [exponent, bi] at iso
  exact Quotient.sound ⟨iso⟩

/-- Shared-edge identifications transport the input power once to each ordered branch. -/
theorem sum_identifications (b : Fin 2) :
    let B := OrderedBoundary.handle s
    (∑ i : (source s b).graph.Iso B.graph, signedExcess (H := source s b) B i (B.edge,B.first)) =
      normal s := by
  classical
  dsimp only
  apply Fintype.sum_equiv (orientation s b)
  intro i
  unfold signedExcess
  rw [exponent]
  rfl

/-- A transverse lift preserves the single input power on the image of the input flag. -/
theorem transverseContribution (b : Fin 2) {G : DecoratedStableGraph S}
    (m : Maps G (source s b)) (f : VertexMap m) (ht : m.boundary.1 ∉ Set.range m.inputEdges) :
    markedContribution m =
      Finsupp.single (term G m.boundary
        (Finsupp.single (.flag (m.input ((0 : Fin 1),b))) 1)) 1 := by
  classical
  let H := source s b
  let u : Flag H := ((0 : Fin 1),b)
  have leg (a : S) : H.legPsiPower a = 0 :=
    Finsupp.single_eq_of_ne (by intro h; cases h)
  have kappa (v : Vertex H) : H.kappaPower v = 0 :=
    Finsupp.ext (fun _ ↦ Finsupp.single_eq_of_ne (by intro h; cases h))
  have flag (a : Flag H) : H.halfEdgePsiPower a.1 a.2 = if u = a then 1 else 0 := by
    change Finsupp.single (.flag u : Symbol H) 1 (.flag a) = _
    rw [Finsupp.single_apply]
    simp only [Variable.flag.injEq]
  have hp : polynomial m f = MvPolynomial.X (.flag (m.input u)) := by
    rw [polynomial, transfer, excess, if_neg ht, mul_one]
    change monomial H _ = _
    simp only [monomial, leg, pow_zero, kappa, Finsupp.prod_zero_index, Finset.prod_const_one,
      one_mul, mul_one, flag]
    rw [Finset.prod_eq_single_of_mem u (Finset.mem_univ _) (fun a _ ha ↦ by
      rw [if_neg ha.symm, pow_zero]), if_pos rfl, pow_one]
    rfl
  rw [markedContribution_eq m f]
  change Finsupp.mapDomain.addMonoidHom (term G m.boundary)
    (AddMonoidAlgebra.coeff (polynomial m f)) = _
  rw [hp]
  exact Finsupp.mapDomain_single

/-- Sum over cut flags and the two possible placements of the input
cotangent on the retained edge. -/
def weight (Γ : StableGraphCode S) : MarkedClass S →₀ ℚ :=
  if h : Γ.edgeCount = 2 then
    ((bare Γ).automorphismCount : ℚ)⁻¹ • ∑ t : Flag (bare Γ), ∑ d : Fin 2,
      Finsupp.single (term (bare Γ) t (Finsupp.single (.flag (other h t.1,d)) 1)) 1
  else 0

/-- The raw contribution of a transverse incidence with its automorphism denominator. -/
theorem raw_numbered_transverse (b : Fin 2) (Γ : StableGraphCode S) (sh : Shape Γ)
    (gh : Γ.totalGenus = (source s b).graph.totalGenus) :
    ((source s b).automorphismCount : ℚ) • numbered (bare Γ) (source s b) (.handle s) =
      weight Γ := by
  classical
  let H := source s b
  let G := bare Γ
  let B := OrderedBoundary.handle s
  rw [numbered_twoEdge _ sh.1 rfl, smul_smul, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'), one_mul, weight,
    dif_pos sh.1]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  let e : Equiv.Perm (Fin 2) ≃ Fin 2 := Equiv.ofBijective (fun σ ↦ σ b)
    ((show ∀ a : Fin 2, Function.Bijective (fun σ : Equiv.Perm (Fin 2) ↦ σ a) by decide +kernel) b)
  apply Fintype.sum_equiv e
  intro σ
  let m := twoEdgeMap (G := G) (H := H) sh.1 rfl t σ
  have h := eligible sh m B rfl rfl rfl gh gh
  obtain ⟨f,_⟩ := h.1
  exact (if_pos h).trans (transverseContribution s b m f (transverse_of_two m sh.1 rfl))

private theorem ineligible (b : Fin 2) (Γ : StableGraphCode S)
    (ec : Γ.edgeCount = 2) (hs : ¬ Shape Γ) :
    numbered (bare Γ) (source s b) (.handle s) = 0 := by
  classical
  unfold numbered
  suffices (∑ m : Maps (bare Γ) (source s b) with
      ContractsTo m ∧ Nonempty ((OrderedBoundary.handle s).Contraction m.boundary),
        markedContribution m) = 0 by rw [this, smul_zero]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨⟨f,_⟩,⟨c⟩⟩ := (Finset.mem_filter.mp hm).2
  exact (hs (shape m f c rfl rfl rfl (transverse_of_two m ec rfl))).elim

open Classical in
/-- Complete raw pullback of a singly decorated nonseparating divisor in every genus.
The transverse contributions are indexed by the eligible two-edge incidence shapes. -/
theorem rawBasis_source (b : Fin 2) {l : ℕ} (h : (source s b).graph.totalGenus = l) :
    rawBasis (TautologicalStratum.mk (source s b) h) (.handle s) =
      normal s + ∑ y ∈ (candidates (source s b)).filter (fun y ↦ Shape y.out.1.graph),
        weight y.out.1.graph := by
  classical
  subst l
  let H := source s b
  let B := OrderedBoundary.handle s
  rw [rawBasis_eq_shared_add_transverse _ rfl rfl, sum_identifications, Finset.smul_sum]
  congr 1
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  have ec : y.edgeCount = y.out.1.graph.edgeCount := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  have cf : coefficient y H B = numbered (bare y.out.1.graph) H B := by
    conv_lhs => rw [← Quotient.out_eq y]
    rfl
  rw [ec, cf]
  by_cases hs : Shape y.out.1.graph
  · rw [if_pos hs, if_pos hs.1, raw_numbered_transverse s b _ hs y.out.2]
  · rw [if_neg hs]
    split_ifs with he
    · rw [ineligible s b _ he hs, smul_zero]
    · rfl

open GiventalSharedEdgeRealization GiventalCorollaHandleRealization
open GiventalRefinementHandleRealization

private theorem handleSide_single [DecidableEq S] (b : Fin 2) :
    handleSide s (Finsupp.single (.flag ((0 : Fin 1),b)) 1) =
      TautologicalStratum.oneVertex g _ (StableArity.double_option_iff.mpr s) 0
        (Pi.single (branchLabel b) 1) := by
  unfold handleSide
  congr 1
  · ext i
    exact Finsupp.single_eq_of_ne (by intro h; cases h)
  · funext v
    fin_cases b <;> rcases v with _ | (_ | v) <;>
      simp [branchLabel, cutPowers, StableGraphCode.cutMark]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

/-- Realizing the shared terms on the normalized corolla gives the negative square of
the sum of its two new cotangents. -/
theorem realize_normal (Z : StrataRealization C g (Option (Option S))) (P : PsiClasses C)
    (hp : Z.LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (h₁ : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental g _ (StableArity.double_option_iff.mpr s))) = 1) :
    let ψ := P.psi g (Option (Option S)) (StableArity.double_option_iff.mpr s)
    realize Z (extend K (normal s)) = -(ψ none + ψ (some none)) ^ 2 := by
  classical
  let sn := StableArity.double_option_iff.mpr s
  let ψ := P.psi g (Option (Option S)) sn
  let B := OrderedBoundary.handle s
  let one := TautologicalStratum.fundamental g _ sn
  have value (b : Fin 2) :
      realize Z (extend K (signedBranch s b)) =
        -(ψ (branchLabel b) * (ψ none + ψ (some none))) := by
    let i := (orientation s b).symm b
    have bi := (orientation s b).apply_symm_apply b
    change i.branchEquiv (0 : Fin 1) b = b at bi
    have eq : signedExcess B (H := source s b) i (B.edge,B.first) = signedBranch s b := by
      rw [signedExcess, exponent, bi]
      rfl
    rw [← eq, handle_psi s Z P hp, exponent, bi]
    change -(Z.map (StrataModule.basis (handleSide s (Finsupp.single
      (.flag ((0 : Fin 1),b)) 1))) * _) = _
    rw [handleSide_single]
    have hv := Z.map_addLegPsi_single P sn hp one (branchLabel b) 1
    rw [h₁, one_mul, pow_one] at hv
    simpa only [one, TautologicalStratum.fundamental, TautologicalStratum.addLegPsi_oneVertex,
      ← Pi.zero_def, zero_add] using congrArg (fun z ↦ -(z * (ψ none + ψ (some none)))) hv
  have add (x y : MarkedClass S →₀ ℚ) : extend K (x + y) = extend K x + extend K y :=
    Finsupp.mapRange_add (map_add (algebraMap ℚ K)) x y
  rw [normal, Fin.sum_univ_two, add, map_add, value, value]
  change -(ψ none * _) + -(ψ (some none) * _) = -(ψ none + ψ (some none)) ^ 2
  ring

end AxiomaticGW.GKM.GiventalHandleDecoratedLoop
