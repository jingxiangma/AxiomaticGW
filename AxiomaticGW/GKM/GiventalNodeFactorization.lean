/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovTopological
public import AxiomaticGW.Tautological.GluingExpression

/-! # Factorization of the two undecorated one-edge coefficients

Cutting an internal edge inserts two idempotents into the topological theory.
The edge joins their labels with the mixed linear loop bivector. External
markings retain their labels. The graph coefficient includes the reciprocal
order of its automorphism group. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNodeFactorization
open Matrix TautologicalStratum GiventalGraphAction GiventalNovikovJet GiventalNovikovEdge
open GiventalNovikovGraphAction

variable {S T : Type} [Fintype S] [Fintype T] {l r : ℕ}

/-- Glue the distinguished markings of two fundamental components. -/
def bridge (s : StableArity l (Option S)) (t : StableArity r (Option T)) :=
  GluingExpression.separating (.fundamental _ _ s) (.fundamental _ _ t)

/-- Glue the two distinguished markings of a single fundamental component. -/
def loop (s : StableArity l (Option (Option S))) :=
  GluingExpression.nonseparating (.fundamental _ _ s)

private theorem bridge_endpoint (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (e : Fin 1) (b : Fin 2) : (bridge s t).graph.graph.endpoint e b = b := by
  fin_cases e; fin_cases b <;> rfl

private theorem bridge_genus (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (v : Fin 2) : (bridge s t).graph.graph.genus v = (![l,r] : Fin 2 → ℕ) v := by
  fin_cases v <;> rfl

private theorem bridge_half (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (e : Fin 1) (b : Fin 2) : (bridge s t).graph.halfEdgePsiPower e b = 0 := by
  fin_cases e; fin_cases b <;> rfl

private theorem bridge_kappa (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (v : Fin 2) : (bridge s t).graph.kappaPower v = 0 := by
  fin_cases v <;> rfl

private theorem loop_half (s : StableArity l (Option (Option S))) (e : Fin 1) (b : Fin 2) :
    (loop s).graph.halfEdgePsiPower e b = 0 := by
  fin_cases e; fin_cases b <;> rfl

private theorem bridge_iso_ext (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (f h : (bridge s t).graph.Iso (bridge s t).graph)
    (hv : f.graphIso.vertexEquiv = h.graphIso.vertexEquiv) : f = h := by
  apply DecoratedStableGraph.Iso.ext
  apply StableGraphCode.Iso.ext hv
  · apply Equiv.ext
    intro e
    exact @Subsingleton.elim (Fin 1) _ _ _
  · funext e
    apply Equiv.ext
    intro b
    have hf := f.graphIso.endpoint_comm e b
    have hh := h.graphIso.endpoint_comm e b
    simp only [bridge_endpoint] at hf hh
    rw [← hf, ← hh, hv]

/-- A loop has one automorphism for each permutation of its two branches. -/
theorem loop_automorphisms (s : StableArity l (Option (Option S))) :
    (loop s).graph.automorphismCount = 2 := by
  let G := (loop s).graph
  letI := DecoratedStableGraph.isoFintype G G
  let e : G.Iso G ≃ Equiv.Perm (Fin 2) := {
    toFun f := f.graphIso.branchEquiv (0 : Fin 1)
    invFun σ := {
      graphIso := {
        vertexEquiv := Equiv.refl _
        edgeEquiv := Equiv.refl _
        branchEquiv := fun _ ↦ σ
        legVertex_comm := fun _ ↦ rfl
        endpoint_comm := fun _ _ ↦ @Subsingleton.elim (Fin 1) _ _ _
        genus_comm := fun _ ↦ rfl }
      kappaPower_comm := fun _ _ ↦ rfl
      legPsiPower_comm := fun _ ↦ rfl
      halfEdgePsiPower_comm := fun e b ↦ (loop_half s e (σ b)).trans (loop_half s e b).symm }
    left_inv f := by
      apply DecoratedStableGraph.Iso.ext
      apply StableGraphCode.Iso.ext
      · apply Equiv.ext; intro v; exact @Subsingleton.elim (Fin 1) _ _ _
      · apply Equiv.ext; intro j; exact @Subsingleton.elim (Fin 1) _ _ _
      · funext j
        exact congrArg f.graphIso.branchEquiv (@Subsingleton.elim (Fin 1) _ 0 j)
    right_inv _ := rfl }
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  exact (Fintype.card_congr e).trans (by decide +kernel)

/-- The exchange of vertices requires equal genera and empty exterior label sets. -/
theorem bridge_automorphisms (s : StableArity l (Option S)) (t : StableArity r (Option T)) :
    (bridge s t).graph.automorphismCount =
      if l = r ∧ Fintype.card S = 0 ∧ Fintype.card T = 0 then 2 else 1 := by
  classical
  let G := (bridge s t).graph
  letI := DecoratedStableGraph.isoFintype G G
  rw [DecoratedStableGraph.automorphismCount_eq_card]
  split
  · rename_i h
    haveI : IsEmpty S := Fintype.card_eq_zero_iff.mp h.2.1
    haveI : IsEmpty T := Fintype.card_eq_zero_iff.mp h.2.2
    have constant (v : Fin 2) : G.graph.genus v = l := by
      rw [bridge_genus, h.1]; fin_cases v <;> rfl
    let e : G.Iso G ≃ Equiv.Perm (Fin 2) := {
      toFun f := f.graphIso.vertexEquiv
      invFun σ := {
        graphIso := {
          vertexEquiv := σ
          edgeEquiv := Equiv.refl _
          branchEquiv := fun _ ↦ σ
          legVertex_comm := fun a ↦ isEmptyElim a
          endpoint_comm := fun e b ↦ by simp only [G, bridge_endpoint, Equiv.refl_apply]; rfl
          genus_comm := fun v ↦ (constant (σ v)).trans (constant v).symm }
        kappaPower_comm := fun v k ↦ congrFun (congrArg DFunLike.coe
          ((bridge_kappa s t (σ v)).trans (bridge_kappa s t v).symm)) k
        legPsiPower_comm := fun _ ↦ rfl
        halfEdgePsiPower_comm := fun e b ↦ (bridge_half s t e (σ b)).trans
          (bridge_half s t e b).symm }
      left_inv f := bridge_iso_ext s t _ f rfl
      right_inv _ := rfl }
    exact (Fintype.card_congr e).trans (by decide +kernel)
  · rename_i h
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨DecoratedStableGraph.Iso.refl G, fun f ↦ bridge_iso_ext s t _ _ ?_⟩
    let σ : Equiv.Perm (Fin 2) := f.graphIso.vertexEquiv
    have alternatives (π : Equiv.Perm (Fin 2)) : π = Equiv.refl _ ∨ (π 0 = 1 ∧ π 1 = 0) := by
      revert π
      decide +kernel
    rcases alternatives σ with he | hs
    · exact he
    · exfalso
      apply h
      have hg := f.graphIso.genus_comm (0 : Fin 2)
      change G.graph.genus (σ 0) = G.graph.genus (0 : Fin 2) at hg
      rw [hs.1, bridge_genus, bridge_genus] at hg
      refine ⟨hg.symm, Fintype.card_eq_zero_iff.mpr ⟨fun a ↦ ?_⟩,
        Fintype.card_eq_zero_iff.mpr ⟨fun a ↦ ?_⟩⟩
      · have ha := f.graphIso.legVertex_comm (Sum.inl a)
        change σ 0 = 0 at ha
        rw [hs.1] at ha
        exact (by decide : (1 : Fin 2) ≠ 0) ha
      · have ha := f.graphIso.legVertex_comm (Sum.inr a)
        change σ 1 = 1 at ha
        rw [hs.2] at ha
        exact (by decide : (0 : Fin 2) ≠ 1) ha

variable {A I W : Type*} [CommRing A] [Algebra ℚ A] [Fintype I] {N : ℕ}

/-- The coefficient with ordered endpoints factors into the two labelled vertex contributions. -/
theorem bridge_coefficient (J : Factors N A I W) (hn : 1 ≤ N)
    (s : StableArity l (Option S)) (t : StableArity r (Option T)) (a : S ⊕ T → W) :
    J.stratumCoefficient (bridge s t).stratum a =
      algebraMap ℚ A ((bridge s t).graph.automorphismCount : ℚ)⁻¹ *
        ∑ i, ∑ j, J.edge 0 0 i j *
          (J.vertex i l 0 * ∏ x, J.leg 0 i (a (.inl x))) *
          (J.vertex j r 0 * ∏ y, J.leg 0 j (a (.inr y))) := by
  classical
  let G := (bridge s t).graph
  have hd : G.codimension = 1 := by
    change ((TautologicalStratum.fundamental l (Option S) s).separating
      (TautologicalStratum.fundamental r (Option T) t)).codimension = 1
    rw [TautologicalStratum.separating_codimension, fundamental_codimension,
      fundamental_codimension]
  change (if G.codimension ≤ N then J.coefficient G a else 0) = _
  rw [hd, if_pos hn, Factors.coefficient]
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv I)
  intro c
  change ((∏ v : Fin 2, J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
    (∏ x : S ⊕ T, J.leg (G.legPsiPower x) (c (G.graph.legVertex x)) (a x))) *
    (∏ e : Fin 1, J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1))) = _
  rw [Fin.prod_univ_two, Fintype.prod_sum_type, Fin.prod_univ_one]
  change (J.vertex (c 0) l 0 * J.vertex (c 1) r 0) *
    ((∏ x : S, J.leg 0 (c 0) (a (.inl x))) * ∏ y : T, J.leg 0 (c 1) (a (.inr y))) *
    J.edge 0 0 (c 0) (c 1) = J.edge 0 0 (c 0) (c 1) *
      (J.vertex (c 0) l 0 * ∏ x : S, J.leg 0 (c 0) (a (.inl x))) *
      (J.vertex (c 1) r 0 * ∏ y : T, J.leg 0 (c 1) (a (.inr y)))
  ac_rfl

/-- Rejoining the two ordered flags of a single vertex contributes its diagonal edge value. -/
theorem loop_coefficient (J : Factors N A I W) (hn : 1 ≤ N)
    (s : StableArity l (Option (Option S))) (a : S → W) :
    J.stratumCoefficient (loop s).stratum a =
      algebraMap ℚ A (2 : ℚ)⁻¹ * ∑ i, J.edge 0 0 i i * (J.vertex i l 0 * ∏ x, J.leg 0 i (a x)) := by
  classical
  let G := (loop s).graph
  have hd : G.codimension = 1 := by
    change (TautologicalStratum.fundamental l (Option (Option S)) s).nonseparating.codimension = 1
    rw [TautologicalStratum.nonseparating_codimension, fundamental_codimension]
  change (if G.codimension ≤ N then J.coefficient G a else 0) = _
  rw [hd, if_pos hn, Factors.coefficient, loop_automorphisms, Nat.cast_ofNat]
  congr 1
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) I)
  intro c
  change ((∏ v : Fin 1, J.vertex (c v) l 0) * ∏ x : S, J.leg 0 (c 0) (a x)) *
    (∏ e : Fin 1, J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1))) = _
  rw [Fin.prod_univ_one, Fin.prod_univ_one]
  change (J.vertex (c 0) l 0 * ∏ x : S, J.leg 0 (c 0) (a x)) * J.edge 0 0 (c 0) (c 0) =
    J.edge 0 0 (c 0) (c 0) * (J.vertex (c 0) l 0 * ∏ x : S, J.leg 0 (c 0) (a x))
  rw [mul_comm]

variable {B K : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [DecidableEq I] {D : EffectiveCurveMonoid B} {E : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {U : ℕ → I → NovikovSeries D K}
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The mixed linear loop with its first index raised by the moving inverse metric. -/
def bivector (h : I → NovikovSeries D K) (R : ℕ → Matrix I I (NovikovSeries D K))
    (i j : I) : Coefficients D K E := project D E (h i * R 1 j i)

theorem edge_eq_bivector (c : Certified D E N g h R U) (i j : I) :
    (factors c).edge 0 0 i j = bivector h R i j := by
  change GiventalMetricEdge.edge _ _ _ 0 0 i j = _
  rw [GiventalMetricEdge.axis_right, GiventalMetricEdge.numerator, normalized c]
  simp only [zero_add, Nat.add_zero, one_ne_zero, false_and, if_false, pow_one, zero_sub,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.map_apply, bivector, map_mul]
  calc _ = (project D E (h j) * project D E (g j)) *
      (project D E (h i) * project D E (R 1 j i)) := by ring
    _ = _ := by rw [(laws c).reciprocal j, one_mul]

/-- Swapping the cut flags transposes all colors of the mixed bivector. -/
theorem bivector_symmetric (c : Certified D E N g h R U) (hn : 1 ≤ N) (i j : I) :
    bivector (E := E) h R i j = bivector h R j i := by
  rw [← edge_eq_bivector c i j, ← edge_eq_bivector c j i]
  exact (factors c).swap 0 0 hn i j

/-- Insert one labelled primitive idempotent at the distinguished branch of a cut node. -/
def insertFlag {A : Type*} [CommRing A] (i : I) (a : S → I → A) :
    Option S → I → A := Option.elim' (Pi.single i 1) a

omit [Algebra ℚ K] in
/-- Evaluation of a cut vertex by the actual moving Frobenius theory. -/
theorem vertex_with_flag (c : Certified D E N g h R U)
    (st : StableArity l (Option S)) (i : I) (a : S → I → Coefficients D K E) :
    (topological c).omega l (Option S) st (insertFlag i a) =
      project D E (g i) * project D E (h i)^l * ∏ x, a x i := by
  change (FixedPointAlgebra.algebra c.inverseMetricUnit).correlator l (Option S) _ = _
  rw [FixedPointTFT.correlator_eq]
  simp only [Fintype.prod_option, insertFlag, Option.elim'_none, Option.elim'_some,
    Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

private theorem vertex_zero (c : Certified D E N g h R U) (i : I) (genus : ℕ) :
    (factors c).vertex i genus 0 = project D E (g i) * project D E (h i)^genus := by
  simp only [GiventalNovikovGraphAction.factors, GiventalGraphAction.translation_zero, mul_one]

/-- The separating node of the actual packet is the sum of the two cut TFT correlators,
contracted against the mixed bivector. The denominator includes vertex exchange exactly
in the symmetric unmarked case. -/
theorem separating_factorization (c : Certified D E N g h R U) (hn : 1 ≤ N)
    (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (a : S ⊕ T → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (bridge s t).stratum a =
      algebraMap ℚ (Coefficients D K E)
        ((if l = r ∧ Fintype.card S = 0 ∧ Fintype.card T = 0 then 2 else 1 : ℕ) : ℚ)⁻¹ *
      ∑ i, ∑ j, bivector h R i j *
        (topological c).omega l (Option S) s (insertFlag i (fun x k ↦ project D E (a (.inl x) k))) *
        (topological c).omega r (Option T) t
          (insertFlag j (fun y k ↦ project D E (a (.inr y) k))) := by
  rw [bridge_coefficient _ hn, bridge_automorphisms]
  simp only [vertex_with_flag, vertex_zero, GiventalNovikovGraphAction.leg_zero, edge_eq_bivector]

/-- Cutting the nonseparating edge introduces two ordered flags on the same TFT vertex.
Its two branch orderings give the factor one half. -/
theorem nonseparating_factorization (c : Certified D E N g h R U) (hn : 1 ≤ N)
    (s : StableArity l (Option (Option S))) (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (loop s).stratum a =
      algebraMap ℚ (Coefficients D K E) (2 : ℚ)⁻¹ *
      ∑ i, ∑ j, bivector h R i j * (topological c).omega l (Option (Option S)) s
        (insertFlag i (insertFlag j (fun x k ↦ project D E (a x k)))) := by
  rw [loop_coefficient _ hn]
  simp only [vertex_zero, GiventalNovikovGraphAction.leg_zero, edge_eq_bivector, vertex_with_flag]
  simp only [Fintype.prod_option,
    insertFlag, Option.elim'_none, Option.elim'_some, Pi.single_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end AxiomaticGW.GKM.GiventalNodeFactorization
