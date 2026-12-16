/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementPacket
public import AxiomaticGW.GKM.GiventalRefinementHandleRealization
public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion

/-! # Branch-swap normalization, ordered cuts, and a split kappa square -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace AxiomaticGWTest.GKM.RefinementPacket

open AxiomaticGW AxiomaticGW.GKM
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementDecoration GiventalRefinementOrbits
open GiventalRefinementTransport GiventalRefinementEnumeration GiventalRefinementPacket
open GiventalGraphAction

/-- One genus-one vertex with a single loop and one labelled marking. -/
abbrev loop : DecoratedStableGraph (Fin 1) where
  graph := {
    vertexCount := 1, edgeCount := 1, vertexCount_pos := by decide
    legVertex := fun _ ↦ 0, endpoint := fun _ _ ↦ 0, genus := fun _ ↦ 1
    connected := fun v w ↦ Subsingleton.elim v w ▸ .refl
    stable := by decide +kernel }
  kappaPower := 0
  legPsiPower := 0
  halfEdgePsiPower := 0

abbrev boundary : OrderedBoundary (Fin 1) :=
  ⟨loop.graph, 0, 0, fun _ ↦ Subsingleton.elim _ _⟩

private theorem branchSwaps : loop.automorphismCount = 2 := by decide +kernel

/-- A one-colour packet with edge weight one half and unit vertex and leg factors. -/
def jet : Factors 1 ℚ (Fin 1) Unit where
  vertex _ _ _ := 1
  leg _ _ _ := 1
  edge _ _ _ _ := 1 / 2
  swap _ _ _ _ _ := rfl

abbrev insertions : Fin 1 → Unit := fun _ ↦ ()

private theorem colorWeight : (∑ c, jet.colored loop c insertions) = 1 / 2 := by
  simp [Factors.colored, jet, loop]

private theorem inputWeight : jet.coefficient loop insertions = 1 / 4 := by
  rw [Factors.coefficient, branchSwaps, colorWeight]
  norm_num

private def contraction (m : Maps loop loop) : VertexMap m where
  toFun := id
  incident _ := Subsingleton.elim _ _
  same v w := by
    have h : v = w := Subsingleton.elim _ _
    subst w
    exact iff_of_true .refl rfl
  onto := Function.surjective_id

private theorem retained (m : Maps loop loop) : m.boundary.1 ∈ Set.range m.inputEdges :=
  ⟨0, Subsingleton.elim _ _⟩

private theorem eligible (m : Maps loop loop) :
    ContractsTo m ∧ Nonempty (boundary.Contraction m.boundary) := by
  refine ⟨⟨contraction m, fun _ ↦ rfl, fun w ↦ ?_⟩, ⟨{
    vertex := id, onto := Function.surjective_id, same := ?_, first := ?_, second := ?_,
    markings := fun _ ↦ rfl, genera := ?_ }⟩⟩
  · rw [(contraction m).arithmeticGenus_eq, if_neg (fun h ↦ h.1 (retained m)), Nat.add_zero]
    have hv : (contraction m).verticesOver w = {w} := by
      ext u
      rw [VertexMap.mem_verticesOver, Finset.mem_singleton]
      rfl
    rw [hv, Finset.sum_singleton]
  · intro v w
    have h : v = w := Subsingleton.elim _ _
    subst w
    exact iff_of_true .refl rfl
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · intro w
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim _ _
    have genus : ∀ t : Flag loop, boundary.genusOver t id 0 = 1 := by decide +kernel
    exact genus m.boundary

private def numbering (a b : Fin 2) : Maps loop loop where
  boundary := (0, a)
  input := ((Equiv.refl (Fin 1)).prodCongr
    (if b = 0 then Equiv.refl _ else Equiv.swap 0 1)).toEmbedding
  paired := by
    revert b
    decide +kernel
  cover j := Or.inl (Subsingleton.elim _ _)

private def numberingsEquiv : Maps loop loop ≃ Fin 2 × Fin 2 where
  toFun m := (m.boundary.2, (m.input (0, 0)).2)
  invFun t := numbering t.1 t.2
  left_inv m := by
    apply Maps.ext
    · exact Prod.ext (Subsingleton.elim _ _) rfl
    · apply Function.Embedding.ext
      rintro ⟨j, i⟩
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
      have init : (numbering m.boundary.2 (m.input (0, 0)).2).input (0, 0) = m.input (0, 0) := by
        apply Prod.ext (Subsingleton.elim _ _)
        generalize (m.input (0, 0)).2 = b
        fin_cases b <;> rfl
      fin_cases i
      · exact init
      · change (numbering _ _).input (mate ((0, 0) : Flag loop)) =
          m.input (mate ((0, 0) : Flag loop))
        rw [Maps.paired, Maps.paired, init]
  right_inv := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl

/-- The first boundary branch and the image of input branch zero can each be chosen freely. -/
private theorem four_maps : Fintype.card (Maps loop loop) = 4 := by
  rw [Fintype.card_congr numberingsEquiv, Fintype.card_prod, Fintype.card_fin]

/-- Each marked class is assigned −1/2. The shared-node excess has two terms of
coefficient −1, so this functional assigns one to each admissible numbered map. -/
abbrev evaluate : (MarkedClass (Fin 1) →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ ↦ -1 / 2)

private theorem testContribution (m : Maps loop loop) : evaluate (markedContribution m) = 1 := by
  let f := contraction m
  rw [markedContribution_eq _ f, collect, map_sum]
  have coeffSum := eval_polynomial m f (fun _ ↦ (1 : ℚ))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at coeffSum
  simp only [one_pow, Finset.prod_const_one, mul_one] at coeffSum
  have excessValue : transfer m f (fun _ ↦ (1 : ℚ)) = -2 := by
    rw [transfer, excess, if_pos (retained m)]
    norm_num [monomial, loop]
  rw [excessValue] at coeffSum
  simp only [evaluate, Finsupp.linearCombination_single, smul_eq_mul, ← Finset.sum_mul]
  change (∑ u ∈ _, algebraMap ℚ ℚ ((polynomial m f).coeff u)) * _ = _
  rw [coeffSum]
  norm_num

private theorem testIncidence : evaluate (numbered loop loop boundary) = 1 := by
  classical
  rw [numbered, map_smul, map_sum, branchSwaps]
  simp [eligible, testContribution, four_maps]
  norm_num

/-- The raw input convention cancels the branch-swap factor already in the jet. -/
theorem raw_and_normalized :
    jet.coefficient loop insertions *
        evaluate ((loop.automorphismCount : ℚ) • numbered loop loop boundary) = 1 / 2 ∧
    jet.coefficient loop insertions * evaluate (numbered loop loop boundary) = 1 / 4 := by
  rw [map_smul, testIncidence, branchSwaps, inputWeight]
  norm_num

/-- The public packet identity gives the same colour weight on the entire formal expansion. -/
theorem full_expansion (q : MarkedClass (Fin 1)) :
    jet.coefficient loop insertions * rawBasis (TautologicalStratum.mk loop rfl) boundary q =
      (1 / 2 : ℚ) * expansion loop boundary q := by
  have h := congrArg (fun w : MarkedClass (Fin 1) →₀ ℚ ↦ w q)
    (coefficient_rawBasis jet loop insertions boundary)
  rw [colorWeight] at h
  exact h

namespace OrderedHandle

open GiventalRefinementHandleRealization

/-- The two branches of this loop have unequal positive cotangent powers.
Their sum is the dimension of the three-marked elliptic normalization. -/
abbrev decorated : DecoratedStableGraph (Fin 1) := {
  loop with halfEdgePsiPower := fun _ b ↦ if b = 0 then 1 else 2 }

private theorem connected : decorated.graph.ConnectedAway 0 :=
  fun v w ↦ Subsingleton.elim v w ▸ .refl

private theorem genus : decorated.graph.totalGenus = 2 := by decide +kernel

abbrev marked (b : Fin 2) : MarkedClass (Fin 1) := Quotient.mk _ ⟨decorated, 0, b⟩

/-- Read the two ordered exponents and the old exponent on a stratum class. -/
def powers (q : TautologicalStratum 1 (Option (Option (Fin 1)))) : ℕ × ℕ × ℕ :=
  Quotient.liftOn q (fun x ↦
    (x.1.legPsiPower none, x.1.legPsiPower (some none), x.1.legPsiPower (some (some 0))))
    (by
      rintro x y ⟨e⟩
      rw [e.legPsiPower_comm, e.legPsiPower_comm, e.legPsiPower_comm])

/-- Reversing the distinguished flag reverses the exponents at the two new
markings on the actual quotient cut. The old marking stays in place. -/
theorem ordered_powers :
    (cutStratum 1 (marked 0)).map powers = some (1, 2, 0) ∧
    (cutStratum 1 (marked 1)).map powers = some (2, 1, 0) := by
  constructor
  · rw [cutStratum_mk 1 decorated (0, 0) genus connected]
    rfl
  · rw [cutStratum_mk 1 decorated (0, 1) genus connected]
    rfl

/-- The ordered cuts give genuinely different labelled strata. -/
theorem different_ordered_cuts : cutStratum 1 (marked 0) ≠ cutStratum 1 (marked 1) := by
  intro he
  have hp := congrArg (Option.map powers) he
  rw [ordered_powers.1, ordered_powers.2] at hp
  contradiction

/-- Swap both the branch numbering and its attached cotangent powers. -/
abbrev reindexed : DecoratedStableGraph (Fin 1) := {
  loop with halfEdgePsiPower := fun _ b ↦ if b = 0 then 2 else 1 }

private def reindex : decorated.Iso reindexed where
  graphIso := { vertexEquiv := Equiv.refl _, edgeEquiv := Equiv.refl _
                branchEquiv := fun _ ↦ Equiv.swap 0 1
                legVertex_comm := fun _ ↦ rfl, endpoint_comm := fun _ _ ↦ rfl
                genus_comm := fun _ ↦ rfl }
  kappaPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := fun _ ↦ rfl
  halfEdgePsiPower_comm := by intro _ b; fin_cases b <;> rfl

/-- Interchanging the numbering and carrying the flag with it yields exactly
the same quotient cut and the same ordered powers. -/
theorem reindexed_cut :
    cutStratum 1 (Quotient.mk _ ⟨reindexed, 0, 1⟩) = cutStratum 1 (marked 0) := by
  apply congrArg (cutStratum 1)
  exact Quotient.sound ⟨reindex.symm, rfl⟩

end OrderedHandle

namespace KappaSquare

theorem stable : StableArity 1 (Option Empty) := by
  simp only [StableArity, Fintype.card_option, Fintype.card_ofIsEmpty]
  decide
abbrev divisor := OrderedBoundary.bridge stable stable
abbrev graph := bare divisor.graph
abbrev leftKappa : Symbol graph := .kappa (0 : Fin 2) 1
abbrev rightKappa : Symbol graph := .kappa (1 : Fin 2) 1
abbrev mixedPowers := Finsupp.single leftKappa 1 + Finsupp.single rightKappa 1
abbrev square : ℕ+ →₀ ℕ := Finsupp.single 1 2

/-- Restricting the smooth square of kappa one to the two elliptic components
gives coefficient two in the actual isomorphism-class expansion for one copy of
kappa one on each component. The two identical genera retain their ordered node. -/
theorem mixed_coefficient :
    onStratum (TautologicalStratum.oneVertex 2 (Empty ⊕ Empty)
      (stable.separating stable) square 0) divisor
      (term graph (divisor.edge, divisor.first) mixedPowers) = 2 := by
  classical
  have hg : divisor.graph.totalGenus = 2 :=
    (GiventalNodeFactorization.bridge stable stable).graph_totalGenus
  rw [GiventalCorollaGeometricExpansion.smooth_coefficient divisor
    (stable.separating stable) square 0 hg mixedPowers]
  rw [polynomial, GiventalRefinementGeometricComparison.smooth_transfer]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  rw [square, Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦
    (∑ v, (MvPolynomial.X (.kappa v j) : MvPolynomial (Symbol graph) ℚ)) ^ n) (pow_zero _)]
  change MvPolynomial.coeff mixedPowers ((∑ v : Fin 2,
    (MvPolynomial.X (.kappa v 1) : MvPolynomial (Symbol graph) ℚ)) ^ 2) = 2
  rw [Fin.sum_univ_two]
  change MvPolynomial.coeff mixedPowers
    ((MvPolynomial.X leftKappa + MvPolynomial.X rightKappa) ^ 2 : MvPolynomial _ ℚ) = 2
  rw [add_sq, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial]
  have hxy : leftKappa ≠ rightKappa :=
    fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Variable.kappa.inj h).1
  have xu : Finsupp.single leftKappa 2 ≠ mixedPowers := by
    intro h
    have h' := DFunLike.congr_fun h rightKappa
    simp only [mixedPowers, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy.symm,
      Finsupp.single_eq_same, zero_add] at h'
    contradiction
  have yu : Finsupp.single rightKappa 2 ≠ mixedPowers := by
    intro h
    have h' := DFunLike.congr_fun h leftKappa
    simp only [mixedPowers, Finsupp.add_apply, Finsupp.single_eq_of_ne hxy,
      Finsupp.single_eq_same, add_zero] at h'
    contradiction
  simp only [MvPolynomial.coeff_monomial, if_neg xu, if_neg yu, zero_add, add_zero]
  rw [show (2 * MvPolynomial.X leftKappa * MvPolynomial.X rightKappa : MvPolynomial _ ℚ) =
    (MvPolynomial.X leftKappa * MvPolynomial.X rightKappa) +
      (MvPolynomial.X leftKappa * MvPolynomial.X rightKappa) by ring]
  simp only [MvPolynomial.coeff_add, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
    mixedPowers, MvPolynomial.coeff_monomial]
  norm_num

end KappaSquare

end AxiomaticGWTest.GKM.RefinementPacket
