/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMarkedExternalPsi
public import AxiomaticGW.GKM.GiventalRefinementHandleRealization
public import AxiomaticGW.Tautological.LegPsiRealization
public import AxiomaticGW.CohFT.PsiGluing

/-! # External cotangent powers on a connected normalization

Cutting at the distinguished ordered flag retains the added exponents at exactly
the original markings. Both new markings keep their pre-existing branch powers.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalMarkedExternalPsi

open GiventalRefinementOrbits GiventalRefinementHandleRealization GiventalNodeOrbits
open PsiClasses (nonseparatingPowers)
variable {S : Type} [Fintype S] {G : DecoratedStableGraph S}

/-- The same edge and branch produce the same labelled cut with the old powers added. -/
private def orderedCut_add (k : S → ℕ) (t : Flag G) (h : G.graph.ConnectedAway t.1) :
    (orderedCut (G := G.addLegPsi k) t h).Iso
      ((orderedCut t h).addLegPsi (nonseparatingPowers k)) where
  graphIso := StableGraphCode.Iso.refl _
  kappaPower_comm := fun _ _ ↦ rfl
  halfEdgePsiPower_comm := fun _ _ ↦ rfl
  legPsiPower_comm := by
    intro m
    change (orderedCut t h).legPsiPower m + nonseparatingPowers k m =
      (orderedCut (G := G.addLegPsi k) t h).legPsiPower m
    rw [orderedCut_legPsi, orderedCut_legPsi]
    rcases m with _ | (_ | s) <;> rfl

/-- Adding external powers commutes with the partial ordered cut, including rejected cuts. -/
theorem cutStratum_add (g : ℕ) (k : S → ℕ) (q : MarkedClass S) :
    cutStratum g (add k q) = (cutStratum g q).map (·.addLegPsi (nonseparatingPowers k)) := by
  classical
  induction q using Quotient.inductionOn with
  | h m =>
    obtain ⟨G, t⟩ := m
    change cutRepresentative g (G.addLegPsi k) t = (cutRepresentative g G t).map _
    by_cases h : G.graph.totalGenus = g + 1 ∧ G.graph.ConnectedAway t.1
    · have hk : (G.addLegPsi k).graph.totalGenus = g + 1 ∧
          (G.addLegPsi k).graph.ConnectedAway t.1 := h
      simp only [cutRepresentative, dif_pos h, dif_pos hk, Option.map_some]
      exact congrArg some (TautologicalStratum.mk_eq_mk _ _ ⟨orderedCut_add k t h.2⟩)
    · have hk : ¬ ((G.addLegPsi k).graph.totalGenus = g + 1 ∧
          (G.addLegPsi k).graph.ConnectedAway t.1) := h
      simp only [cutRepresentative, dif_neg h, dif_neg hk, Option.map_none]

/-- The complete raw cut intertwines arbitrary external powers on weighted orbit sums. -/
theorem cut_shift (g : ℕ) (k : S → ℕ) (r : MarkedClass S →₀ ℚ) :
    cut g (shift ℚ k r) = StrataModule.mulLegPsi (nonseparatingPowers k) (cut g r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q a =>
    rw [shift_single, cut_single, cut_single, cutStratum_add, map_smul]
    cases cutStratum g q <;>
      simp only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, map_zero,
        StrataModule.mulLegPsi_basis]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K} {g : ℕ}
attribute [local instance] strataRealizationModule

/-- In a compatible realization the marked shift multiplies the whole cut by the
original cotangent monomial, with zero additional power at each ordered branch. -/
theorem realize_shift (Z : StrataRealization C g (Option (Option S))) (P : PsiClasses C)
    (s : StableArity g (Option (Option S))) (hp : Z.LegPsiCompatible P s)
    (k : S → ℕ) (r : MarkedClass S →₀ K) :
    realize Z (shift K k r) = realize Z r * P.monomial g _ s (nonseparatingPowers k) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_mul]
  | add a b ha hb => simp only [map_add, ha, hb, add_mul]
  | single q a =>
    rw [shift_single, realize_single, realize_single, cutStratum_add]
    cases cutStratum g q <;>
      simp only [Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, smul_zero,
        zero_mul, Z.map_addLegPsi P s hp, smul_mul_assoc]

end AxiomaticGW.GKM.GiventalMarkedExternalPsi
