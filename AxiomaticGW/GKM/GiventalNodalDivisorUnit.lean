/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnit
public import AxiomaticGW.GKM.GiventalDivisorStrata

/-! # Flat-unit placements on the two nodal divisors

External markings are fixed. Adding the unit leaves the loop symmetry intact.
On a bridge it distinguishes the two endpoints, including when the original
unmarked components could be exchanged.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction GiventalGraphAction
open GiventalNodeFactorization GiventalDivisorStrata

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E
variable {S V : Type} [Fintype S] [Fintype V] {l r : ℕ}

/-- Putting a unit on a one-loop graph preserves its packet coefficient,
including the order-two branch stabilizer. -/
theorem loop_insert (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity l (Option (Option S))) (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (loop st.option).stratum (fun t ↦ Option.elim t 1 a) =
      (factors c).stratumCoefficient (loop st).stratum a := by
  simp only [loop_coefficient _ hn, Fintype.prod_option, Option.elim, leg_zero c,
    Pi.one_apply, map_one, one_mul]

/-- The two placements of a unit on a stable bridge, with the original label order. -/
def leftPlacement (s : StableArity l (Option S)) (t : StableArity r (Option V)) :=
  (bridge s.option t).relabel (optionSumEquivLeft S V).symm

/-- The placement on the second component. -/
def rightPlacement (s : StableArity l (Option S)) (t : StableArity r (Option V)) :=
  (bridge s t.option).relabel (optionSumEquivRight S V).symm

/-- Each placement has the old unnormalized coefficient. The only nontrivial
index between the old and new stabilizers is two for equal unmarked genera. -/
theorem bridge_insert (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (s : StableArity l (Option S)) (t : StableArity r (Option V))
    (a : S ⊕ V → I → NovikovSeries D K) :
    let w := (bridge s t).graph.automorphismCount •
      (factors c).stratumCoefficient (bridge s t).stratum a
    (factors c).stratumCoefficient (leftPlacement s t).stratum (fun x ↦ Option.elim x 1 a) = w ∧
      (factors c).stratumCoefficient (rightPlacement s t).stratum
        (fun x ↦ Option.elim x 1 a) = w := by
  dsimp only
  simp only [leftPlacement, rightPlacement, GluingExpression.stratum_relabel,
    Factors.stratumCoefficient_relabel, bridge_coefficient _ hn, bridge_automorphisms,
    Fintype.card_option, Nat.add_one_ne_zero, false_and, and_false, if_false,
    Nat.cast_one, inv_one, map_one, one_mul, Fintype.prod_option, Function.comp_apply]
  change (∑ i, ∑ j, (factors c).edge 0 0 i j *
      ((factors c).vertex i l 0 * ((factors c).leg 0 i 1 *
        ∏ x, (factors c).leg 0 i (a (.inl x)))) *
      ((factors c).vertex j r 0 * ∏ y, (factors c).leg 0 j (a (.inr y)))) = _ ∧
    (∑ i, ∑ j, (factors c).edge 0 0 i j *
      ((factors c).vertex i l 0 * ∏ x, (factors c).leg 0 i (a (.inl x))) *
      ((factors c).vertex j r 0 * ((factors c).leg 0 j 1 *
        ∏ y, (factors c).leg 0 j (a (.inr y))))) = _
  simp only [leg_zero c, Pi.one_apply, map_one, one_mul, and_self]
  split
  · simp only [Nat.cast_ofNat, nsmul_eq_mul]
    rw [← mul_assoc, ← map_ofNat (algebraMap ℚ (Coefficients D K E)) 2, ← map_mul]
    norm_num
  · simp only [Nat.cast_one, inv_one, map_one, one_mul, one_smul]


/-- The two marked presentations give the same graph orbit exactly when the old
bridge had the vertex-exchanging automorphism. -/
theorem placements_eq_iff (s : StableArity l (Option S)) (t : StableArity r (Option V)) :
    (leftPlacement s t).stratum = (rightPlacement s t).stratum ↔
      l = r ∧ Fintype.card S = 0 ∧ Fintype.card V = 0 := by
  classical
  let e := (optionSumEquivLeft S V).symm
  let f := (optionSumEquivRight S V).symm
  change TautologicalStratum.mk ((bridge s.option t).graph.relabel e) _ =
    TautologicalStratum.mk ((bridge s t.option).graph.relabel f) _ ↔ _
  rw [bridge_stratum_eq_iff s.option t s t.option e f rfl rfl, partition, partition, Sym2.eq_iff]
  have labels {i j : Fin 2} (q : part l r e i = part l r f j) (x : Option (S ⊕ V)) :
      side e x = i ↔ side f x = j := by
    have he := congrArg (fun z : ℕ × Finset (Option (S ⊕ V)) ↦ x ∈ z.2) q
    simpa only [part, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] using he
  constructor
  · rintro (⟨h₀,_⟩|⟨h₀,h₁⟩)
    · exact ((show (1 : Fin 2) ≠ 0 by decide) ((labels h₀ none).mp rfl)).elim
    · refine ⟨congrArg Prod.fst h₀, Fintype.card_eq_zero_iff.mpr ⟨fun x ↦ ?_⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun y ↦ ?_⟩⟩
      · exact Fin.zero_ne_one ((labels h₀ (some (.inl x))).mp rfl)
      · exact (show (1 : Fin 2) ≠ 0 by decide) ((labels h₁ (some (.inr y))).mp rfl)
  · rintro ⟨rfl,hS,hV⟩
    haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp hS
    haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    right
    constructor <;> refine Prod.ext ?_ ?_ <;> first | rfl | skip
    all_goals
      ext x
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases x with _ | (x|y)
    · change (0 : Fin 2) = 0 ↔ (1 : Fin 2) = 1
      decide
    · exact isEmptyElim x
    · exact isEmptyElim y
    · change (0 : Fin 2) = 1 ↔ (1 : Fin 2) = 0
      decide
    · exact isEmptyElim x
    · exact isEmptyElim y


section Geometry
variable {C : StableCurveCohomology K} {J : StableCurveIntegration C}
    (F : SeparatingPushforward C J) (NS : NonseparatingPushforward C J)
    (geom : GluingForgetfulCompatibility F NS)

include geom
private theorem bridge_pullback (s : StableArity l (Option S)) (t : StableArity r (Option V)) :
    C.forget (l+r) (S ⊕ V) (s.separating t) ((bridge s t).classValue F NS) =
      (leftPlacement s t).classValue F NS + (rightPlacement s t).classValue F NS := by
  rw [← GluingExpression.sum_classValue_addMarking F NS geom (bridge s t)]
  simp only [bridge, leftPlacement, rightPlacement, GluingExpression.addMarking,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, GluingExpression.classValue, map_one]

/-- Nodal flat-unit comparison for a handle: the actual packet terms on both
sides agree after pulling back, with no choice of a node ordering. -/
theorem forget_loop (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (out : Coefficients D K E →+ K) (s : StableArity l (Option (Option S)))
    (a : S → I → NovikovSeries D K) :
    C.forget (l+1) S (loop s).stable
      (out ((factors c).stratumCoefficient (loop s).stratum a) • (loop s).classValue F NS) =
    out ((factors c).stratumCoefficient (loop s.option).stratum (fun x ↦ Option.elim x 1 a)) •
      (loop s.option).classValue F NS := by
  rw [map_smul, loop_insert c hn s a,
    ← GluingExpression.sum_classValue_addMarking F NS geom (loop s)]
  simp only [loop, GluingExpression.addMarking, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, GluingExpression.classValue, map_one]

open scoped Classical in
/-- Nodal flat-unit comparison on an arbitrary stable separating divisor.
The finite set counts each labelled placement orbit once. If the unmarked
vertices can be exchanged, their two placements coincide and the old weight
of one half accounts for the two terms in the geometric pullback. -/
theorem forget_bridge (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (out : Coefficients D K E →+ K) (s : StableArity l (Option S)) (t : StableArity r (Option V))
    (a : S ⊕ V → I → NovikovSeries D K)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (hL : (leftPlacement s t).Compatible Z F NS) (hR : (rightPlacement s t).Compatible Z F NS) :
    C.forget (l+r) (S ⊕ V) (s.separating t)
      (out ((factors c).stratumCoefficient (bridge s t).stratum a) • (bridge s t).classValue F NS) =
    ∑ x ∈ {(leftPlacement s t).stratum, (rightPlacement s t).stratum},
      out ((factors c).stratumCoefficient x (fun x ↦ Option.elim x 1 a)) •
        (Z (l+r) (Option (S ⊕ V))).map (StrataModule.basis x) := by
  classical
  have hL' := GluingExpression.map_stratum_eq_classValue Z F NS _ hL
  have hR' := GluingExpression.map_stratum_eq_classValue Z F NS _ hR
  rw [map_smul, bridge_pullback F NS geom, ← hL', ← hR', smul_add]
  obtain ⟨wl,wr⟩ := bridge_insert c hn s t a
  by_cases he : (leftPlacement s t).stratum = (rightPlacement s t).stratum
  · have ha := (placements_eq_iff s t).mp he
    rw [he, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, wr,
      bridge_automorphisms, if_pos ha, two_nsmul, map_add, add_smul]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using he), Finset.sum_singleton,
      wl, wr, bridge_automorphisms, if_neg (fun h ↦ he ((placements_eq_iff s t).mpr h)),
      one_smul]

end Geometry
end AxiomaticGW.GKM.GiventalDivisorUnit
