/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.GraphEnumeration
public import AxiomaticGW.Tautological.KappaRealization
public import AxiomaticGW.Tautological.WDVV

/-! # The nine formal strata of the four-pointed rational curve in degrees zero and one

The corollas are distinguished by total codimension and the cotangent powers
on the four fixed labels. The one-edge graphs are distinguished by their
labelled partitions. The kernel checks the size of the bounded graph enumeration. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFourPointFrame
open TautologicalStratum

private abbrev Stratum := TautologicalStratum 0 (Fin 4)
private abbrev fund := fundamental 0 (Fin 4) WDVV.stableArity
private abbrev kappa := kappaGenerator 0 (Fin 4) WDVV.stableArity 1
private abbrev psi (s : Fin 4) := oneVertex 0 (Fin 4) WDVV.stableArity 0 (Pi.single s 1)

/-- The undecorated corolla, the translated corolla, and the four cotangent corollas. -/
private def corolla : Option (Option (Fin 4)) → Stratum
  | none => fund
  | some none => kappa
  | some (some s) => psi s

private def signature : Option (Option (Fin 4)) → ℕ × (Fin 4 → ℕ)
  | none => (0, 0)
  | some none => (1, 0)
  | some (some s) => (1, Pi.single s 1)

private def legPowers (x : Stratum) : Fin 4 → ℕ :=
  Quotient.liftOn x (fun G ↦ G.1.legPsiPower) fun _ _ ⟨e⟩ ↦ funext fun j ↦
    (e.legPsiPower_comm j).symm

private theorem corolla_signature (i : Option (Option (Fin 4))) :
    ((corolla i).codimension, legPowers (corolla i)) = signature i := by
  rcases i with _ | (_ | s)
  · exact Prod.ext (fundamental_codimension ..) rfl
  · exact Prod.ext (kappaGenerator_codimension ..) rfl
  · change ((psi s).codimension, legPowers (psi s)) = (1, Pi.single s 1)
    refine Prod.ext ?_ rfl
    simp [psi, Pi.single_apply]

private theorem corolla_injective : Function.Injective corolla := by
  have hinj : ∀ i j, signature i = signature j → i = j := by decide +kernel
  intro i j h
  exact hinj i j ((corolla_signature i).symm.trans
    ((congrArg (fun x : Stratum ↦ (x.codimension, legPowers x)) h).trans (corolla_signature j)))

private theorem corolla_ne_boundary (i : Option (Option (Fin 4))) (t : Fin 3) :
    corolla i ≠ WDVV.columns t := by
  have he : (corolla i).edgeCount = 0 := by rcases i with _ | (_ | s) <;> rfl
  intro h
  have hz := he.symm.trans (congrArg edgeCount h)
  exact (by decide : (0 : ℕ) ≠ 1) hz

private abbrev Index := Option (Option (Fin 4)) ⊕ Fin 3
private def column : Index → Stratum := Sum.elim corolla WDVV.columns

private theorem column_injective : Function.Injective column := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (corolla_injective h)
  · exact (corolla_ne_boundary i j h).elim
  · exact (corolla_ne_boundary j i h.symm).elim
  · exact congrArg Sum.inr (WDVV.columns_injective h)

set_option maxRecDepth 10000 in
private theorem bounded_card : (boundedStrata (Fin 4) 0 1).card = 9 := by
  simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
    StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
    DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

private theorem frame : Finset.univ.image column = boundedStrata (Fin 4) 0 1 := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    apply (mem_boundedStrata ..).mpr
    rcases i with i | t
    · change (corolla i).codimension ≤ 1
      have hd : (corolla i).codimension = (signature i).1 := congrArg Prod.fst (corolla_signature i)
      rw [hd]
      rcases i with _ | (_ | s) <;> norm_num [signature]
    · exact (WDVV.graph_codimension t).le
  · rw [bounded_card, Finset.card_image_of_injective _ column_injective, Finset.card_univ]
    decide +kernel

/-- Sum over all nine bounded formal strata before imposing any geometric relations. -/
theorem sum_frame {A : Type*} [AddCommMonoid A] (f : TautologicalStratum 0 (Fin 4) → A) :
    ∑ x ∈ boundedStrata (Fin 4) 0 1, f x =
      f (fundamental 0 (Fin 4) WDVV.stableArity) + f (kappaGenerator 0 (Fin 4) WDVV.stableArity 1) +
        (∑ s : Fin 4, f (oneVertex 0 _ WDVV.stableArity 0 (Pi.single s 1))) +
        ∑ t, f (WDVV.columns t) := by
  rw [← frame, Finset.sum_image (fun i _ j _ h ↦ column_injective h)]
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  change f fund + (f kappa + ∑ s, f (psi s)) + (∑ t, f (WDVV.columns t)) = _
  ac_rfl

end AxiomaticGW.GKM.GiventalFourPointFrame
