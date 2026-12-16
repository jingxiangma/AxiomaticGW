/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopFrameLabels
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # Boundary weights in codimension two on the five-point rational curve

Evaluate a bridge decorated on its four-point component and a tree with
two edges on the labelled graph representatives. All five markings are
fixed, so neither shape has an automorphism exchanging its components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopWeights

open GiventalFivePointTopFrame
open GiventalFivePointLabels (main choose)
open GiventalGraphAction GiventalNodeFactorization
open StableArity (zero_option_fin_two)

/-- Only the undecorated legs case carries a kappa insertion. -/
def kappa (d : Option (Option (Fin 3))) : ℕ+ →₀ ℕ :=
  if d = none then Finsupp.single 1 1 else 0

/-- Power at one of the four markings on the main component, including its node. -/
def power (d : Option (Option (Fin 3))) (t : Option (Fin 3)) : ℕ :=
  if d = some t then 1 else 0

private def mainGraph (d : Option (Option (Fin 3))) :=
  (DecoratedStableGraph.oneVertex 0 _ main (kappa d) (power d)).separating
    (DecoratedStableGraph.oneVertex 0 _ zero_option_fin_two 0 (fun _ ↦ 0))

private def path : GluingExpression 0 (Fin 3 ⊕ Fin 2) :=
  ((bridge zero_option_fin_two (GiventalRationalTailNested.middleStable (Fin 1))).relabel
    (GiventalRationalTailRestriction.rightLabels (choose 0))).separating
    (.fundamental 0 _ zero_option_fin_two)

private theorem decoration_eq (d : Option (Option (Fin 3))) :
    decoration main d = TautologicalStratum.oneVertex 0 _ main (kappa d) (power d) := by
  cases d with
  | none =>
    rw [decoration, TautologicalStratum.kappaGenerator]
    apply congrArg (TautologicalStratum.oneVertex 0 _ main (Finsupp.single 1 1))
    funext t
    simp only [power, reduceCtorEq, if_false]
  | some s =>
    rw [decoration]
    apply congrArg (TautologicalStratum.oneVertex 0 _ main 0)
    funext t
    simp only [power, Option.some.injEq, Pi.single_apply, eq_comm]

private theorem rigid {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (h : G.graph.automorphismCount = 1) : G.automorphismCount = 1 := by
  letI := StableGraphCode.isoFintype G.graph G.graph
  letI := DecoratedStableGraph.isoFintype G G
  rw [StableGraphCode.automorphismCount_eq_card] at h
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  obtain ⟨_, unique⟩ := Fintype.card_eq_one_iff.mp h
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨DecoratedStableGraph.Iso.refl G, fun f ↦ ?_⟩
  apply DecoratedStableGraph.Iso.ext
  exact (unique _).trans (unique _).symm

private theorem main_data (d : Option (Option (Fin 3))) :
    (mainGraph d).codimension ≤ 2 ∧ (mainGraph d).automorphismCount = 1 := by
  constructor
  · rw [mainGraph, DecoratedStableGraph.separating_codimension,
      DecoratedStableGraph.oneVertex_codimension, DecoratedStableGraph.oneVertex_codimension]
    simp only [Finsupp.sum_zero_index, Finset.sum_const_zero, add_zero]
    cases d with
    | none =>
      simp only [kappa, if_true, Finsupp.sum_single_index, mul_zero, PNat.one_coe, mul_one, power,
        reduceCtorEq, if_false, Finset.sum_const_zero, add_zero, Nat.le_refl]
    | some s =>
      simp only [kappa, reduceCtorEq, if_false, Finsupp.sum_zero_index, zero_add, power,
        Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.le_refl]
  · apply rigid
    change (mainGraph none).graph.automorphismCount = 1
    decide +kernel

set_option maxRecDepth 10000 in
private theorem path_data :
    path.graph.codimension ≤ 2 ∧ path.graph.automorphismCount = 1 := by
  decide +kernel

variable {K ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι] (J : Factors 2 K ι W)

/-- A decorated bridge contributes a double colour sum. The node cotangent on
the four-point vertex acts on the first flag, independently of the old legs. -/
theorem onMain_weight (p : Pair) (d : Option (Option (Fin 3))) (a : Fin 5 → W) :
    J.stratumCoefficient (onMain p d) a =
      ∑ i, ∑ j, J.edge (power d none) 0 i j *
        (J.vertex i 0 (kappa d) * ∏ t, J.leg (power d (some t)) i (a (labels p (.inl t)))) *
        (J.vertex j 0 0 * ∏ t, J.leg 0 j (a (labels p (.inr t)))) := by
  rw [onMain, Factors.stratumCoefficient_relabel, decoration_eq]
  let G := mainGraph d
  change (if G.codimension ≤ 2 then J.coefficient G (a ∘ labels p) else 0) = _
  rw [if_pos (main_data d).1, Factors.coefficient, (main_data d).2, Nat.cast_one, inv_one,
    map_one, one_mul, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv ι)
  intro c
  change ((∏ v : Fin 2, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
    (∏ t, J.leg (G.legPsiPower t) (c (G.graph.legVertex t)) (a (labels p t)))) *
    (∏ e : Fin 1, J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1))) = _
  rw [Fin.prod_univ_two, Fintype.prod_sum_type, Fin.prod_univ_one]
  change J.vertex (c 0) 0 (kappa d) * J.vertex (c 1) 0 0 *
    ((∏ t, J.leg (power d (some t)) (c 0) (a (labels p (.inl t)))) *
     ∏ t, J.leg 0 (c 1) (a (labels p (.inr t)))) * J.edge (power d none) 0 (c 0) (c 1) =
    J.edge (power d none) 0 (c 0) (c 1) *
      (J.vertex (c 0) 0 (kappa d) *
        ∏ t, J.leg (power d (some t)) (c 0) (a (labels p (.inl t)))) *
      (J.vertex (c 1) 0 0 * ∏ t, J.leg 0 (c 1) (a (labels p (.inr t))))
  ac_rfl

/-- In a two-node tree the centre has colour `s`, with colours `t` and `u`
on the two outer vertices. Both edges are oriented away from the centre. -/
theorem tree_weight (k : Fin 5) (i : Fin 3) (a : Fin 5 → W) :
    J.stratumCoefficient (tree k i) a =
      ∑ s, ∑ t, ∑ u, J.edge 0 0 s t * J.edge 0 0 s u *
        (J.vertex s 0 0 * J.leg 0 s (a (treeLabels k i (.inl 0)))) *
        (J.vertex t 0 0 * (J.leg 0 t (a (treeLabels k i (.inl 2))) *
          J.leg 0 t (a (treeLabels k i (.inl 1))))) *
        (J.vertex u 0 0 * ∏ m, J.leg 0 u (a (treeLabels k i (.inr m)))) := by
  rw [tree, Factors.stratumCoefficient_relabel]
  let G := path.graph
  let b := a ∘ treeLabels k i
  change (if G.codimension ≤ 2 then J.coefficient G b else 0) = _
  rw [if_pos path_data.1, Factors.coefficient, path_data.2, Nat.cast_one, inv_one, map_one,
    one_mul]
  change (∑ c : Fin 3 → ι, J.colored G c b) = _
  rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ ι)).sum_comp, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv ι)
  intro c
  let v := (Fin.consEquiv (fun _ : Fin 3 ↦ ι)) (t, c)
  change ((∏ j : Fin 3, J.vertex (v j) (G.graph.genus j) (G.kappaPower j)) *
    (∏ m, J.leg (G.legPsiPower m) (v (G.graph.legVertex m)) (b m))) *
    (∏ e : Fin 2, J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (v (G.graph.endpoint e 0)) (v (G.graph.endpoint e 1))) = _
  rw [Fin.prod_univ_three, Fin.prod_univ_two, Fintype.prod_sum_type, Fin.prod_univ_three]
  change J.vertex t 0 0 * J.vertex (c 0) 0 0 * J.vertex (c 1) 0 0 *
    (J.leg 0 (c 0) (b (.inl 0)) * J.leg 0 t (b (.inl 1)) * J.leg 0 t (b (.inl 2)) *
      ∏ m, J.leg 0 (c 1) (b (.inr m))) * (J.edge 0 0 t (c 0) * J.edge 0 0 (c 0) (c 1)) =
    J.edge 0 0 (c 0) t * J.edge 0 0 (c 0) (c 1) *
      (J.vertex (c 0) 0 0 * J.leg 0 (c 0) (b (.inl 0))) *
      (J.vertex t 0 0 * (J.leg 0 t (b (.inl 2)) * J.leg 0 t (b (.inl 1)))) *
      (J.vertex (c 1) 0 0 * ∏ m, J.leg 0 (c 1) (b (.inr m)))
  rw [J.swap 0 0 (by decide) t (c 0)]
  ac_rfl

end AxiomaticGW.GKM.GiventalFivePointTopWeights
