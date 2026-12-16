/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMarkedExternalPsi
public import AxiomaticGW.GKM.GiventalRefinementSeparatingRealization
public import AxiomaticGW.Tautological.LegPsiRealization
public import AxiomaticGW.CohFT.PsiGluing

/-! # External powers on both factors of an ordered separating cut

A labelled monomial restricts to the two subsets of the original markings. Each
attaching point retains its independently decorated branch of the cut edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalMarkedExternalPsi
open GiventalRefinementOrbits GiventalNodeOrbits GiventalRefinementSeparatingRealization
open GiventalBoundaryType
open scoped TensorProduct
variable {S : Type} [Fintype S] {G : DecoratedStableGraph S} (B : OrderedBoundary S)

/-- The original markings over the selected component carry exactly their old powers. -/
abbrev sidePowers (w : B.Vertex) (k : S → ℕ) : Option (Mark B w) → ℕ :=
  Option.elim' 0 (fun j ↦ k j.val)

private def addContraction (k : S → ℕ) {t : Flag G} (f : B.Contraction t) :
    B.Contraction (G := G.addLegPsi k) t :=
  ⟨f.vertex, f.onto, f.same, f.first, f.second, f.markings, f.genera⟩

private theorem pair_add (k : S → ℕ) {t : Flag G} (h : left B ≠ right B)
    (f : B.Contraction t) :
    pair B h (addContraction B k f) =
      ((pair B h f).1.addLegPsi (sidePowers B (left B) k),
       (pair B h f).2.addLegPsi (sidePowers B (right B) k)) := by
  have side (b : Fin 2) {w : B.Vertex} (hw : f.vertex (G.graph.endpoint t.1 b) = w) :
      component B (addContraction B k f) (partition B (addContraction B k f) h) b hw =
        (component B f (partition B f h) b hw).addLegPsi (sidePowers B w k) := by
    apply Quotient.sound
    refine ⟨{ graphIso := StableGraphCode.Iso.refl _
              kappaPower_comm := fun _ _ ↦ rfl
              halfEdgePsiPower_comm := fun _ _ ↦ rfl
              legPsiPower_comm := ?_ }⟩
    rintro (_ | s) <;> rfl
  exact Prod.ext (side _ f.first) (side _ f.second)

/-- Cutting a shifted graph orbit restricts the monomial to its ordered components.
Ineligible orbits still give the empty option. -/
theorem separating_cut_add (h : left B ≠ right B) (k : S → ℕ) (q : MarkedClass S) :
    cut B h (add k q) = (cut B h q).map (fun lr ↦
      (lr.1.addLegPsi (sidePowers B (left B) k), lr.2.addLegPsi (sidePowers B (right B) k))) := by
  classical
  induction q using Quotient.inductionOn with
  | h m =>
    obtain ⟨G, t⟩ := m
    change cut B h (Quotient.mk _ ⟨G.addLegPsi k, t⟩) =
      (cut B h (Quotient.mk _ ⟨G, t⟩)).map _
    by_cases hf : Nonempty (B.Contraction t)
    · rw [cut_mk B h (addContraction B k hf.some), cut_mk B h hf.some, Option.map_some]
      exact congrArg some (pair_add B k h hf.some)
    · have hk : ¬ Nonempty (B.Contraction (G := G.addLegPsi k) t) := by
        rintro ⟨f⟩
        exact hf ⟨⟨f.vertex, f.onto, f.same, f.first, f.second, f.markings, f.genera⟩⟩
      simp only [cut, Quotient.liftOn_mk, dif_neg hk, dif_neg hf, Option.map_none]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
attribute [local instance] strataRealizationModule

/-- The geometric separating pullback acts on an arbitrary externally
labelled monomial by exactly the two component restrictions of the formal cut. -/
theorem geometricPullback_monomial (h : left B ≠ right B) (P : PsiClasses C)
    (s : StableArity B.graph.totalGenus S) (k : S → ℕ) :
    geometricPullback B C h (P.monomial _ _ s k) =
      (P.monomial _ _ (factor_stable B h B.first) (sidePowers B (left B) k) ⊗ₜ[K]
       P.monomial _ _ (factor_stable B h (Equiv.swap 0 1 B.first)) (sidePowers B (right B) k)) := by
  let l := factor_stable B h B.first
  let r := factor_stable B h (Equiv.swap 0 1 B.first)
  have transport {a b : ℕ} (e : a = b) (st : StableArity a S) :
      EvenGradedAlgebra.congr (congrArg (fun i ↦ C.H i S) e) (P.monomial _ _ st k) =
        P.monomial _ _ (e ▸ st) k := by cases e; rfl
  change C.separating _ _ _ _ l r (C.rename _ S _ _ _ (labels B h).symm
    (EvenGradedAlgebra.congr _ (P.monomial _ _ s k))) = _
  rw [transport (genus_sum B h).symm, P.rename_monomial, P.separating_monomial]
  have hl : PsiClasses.separatingLeftPowers (k ∘ labels B h) = sidePowers B (left B) k := by
    funext m
    cases m <;> rfl
  have hr : PsiClasses.separatingRightPowers (k ∘ labels B h) = sidePowers B (right B) k := by
    funext m
    cases m <;> rfl
  exact congrArg₂ (fun a b ↦ a ⊗ₜ[K] b) (congrArg (P.monomial _ _ l) hl)
    (congrArg (P.monomial _ _ r) hr)

/-- The geometric realization of the shifted sum is multiplication by the external
cotangent monomials on the two components, with the node labelling preserved. -/
theorem realize_separating_shift
    (ZL : StrataRealization C (B.graph.genus (left B)) (Option (Mark B (left B))))
    (ZR : StrataRealization C (B.graph.genus (right B)) (Option (Mark B (right B))))
    (h : left B ≠ right B) (P : PsiClasses C)
    (hL : ZL.LegPsiCompatible P (factor_stable B h B.first))
    (hR : ZR.LegPsiCompatible P (factor_stable B h (Equiv.swap 0 1 B.first)))
    (k : S → ℕ) (r : MarkedClass S →₀ K) :
    realize B ZL ZR h (shift K k r) = realize B ZL ZR h r *
      (P.monomial _ _ (factor_stable B h B.first) (sidePowers B (left B) k) ⊗ₜ[K]
       P.monomial _ _ (factor_stable B h (Equiv.swap 0 1 B.first)) (sidePowers B (right B) k)) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mul]
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | single q a =>
    rw [shift_single]
    simp only [realize, Finsupp.linearCombination_single, separating_cut_add]
    cases cut B h q <;>
      simp only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, smul_zero,
        zero_mul, ZL.map_addLegPsi P _ hL, ZR.map_addLegPsi P _ hR,
        Algebra.TensorProduct.tmul_mul_tmul, smul_mul_assoc]

end AxiomaticGW.GKM.GiventalMarkedExternalPsi
