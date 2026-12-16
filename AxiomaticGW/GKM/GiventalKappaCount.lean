/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalKappaInsert

/-! # Symmetries of a distinguished kappa insertion

A choice of a supported vertex of G and an identification of the lowered
graph with H is equivalent to a vertex of H and an identification of G with
the raised graph. Each identification retains every branch permutation.
The resulting count exchanges the two decorated automorphism denominators.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalKappaCount

open GiventalPrimitiveKappa (lower lowerIso)
open GiventalKappaInsert (raise raiseIso support)
open TautologicalStratum (mk mk_eq_mk)

variable {S : Type} [Fintype S] {g : ℕ} (G H : DecoratedStableGraph S) (r : ℕ+)

local notation "Site" => {v // r ∈ Finsupp.support (G.kappaPower v)}
local notation "Removal" => Σ v : Site, DecoratedStableGraph.Iso (lower G (Subtype.val v) r) H
local notation "Insertion" => Σ w : Fin H.graph.vertexCount, G.Iso (raise H w r)

private def insertAt (v : Site) (φ : (lower G v.val r).Iso H) :
    G.Iso (raise H (φ.graphIso.vertexEquiv v.val) r) where
  graphIso := φ.graphIso
  kappaPower_comm := by
    intro u n
    have hm : Finsupp.single r 1 ≤ G.kappaPower v.val :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp v.property))
    have h := (raiseIso φ v.val r).kappaPower_comm u n
    simp only [raiseIso, raise, lower, Function.update_self, tsub_add_cancel_of_le hm,
      Function.update_idem, Function.update_eq_self] at h
    exact h
  legPsiPower_comm := φ.legPsiPower_comm
  halfEdgePsiPower_comm := φ.halfEdgePsiPower_comm

private def pullSite (w : Fin H.graph.vertexCount) (φ : G.Iso (raise H w r)) : Site :=
  ⟨φ.graphIso.vertexEquiv.symm w, by
    change r ∈ (G.kappaPower (φ.symm.graphIso.vertexEquiv w)).support
    rw [Finsupp.ext (φ.symm.kappaPower_comm w)]
    exact support H w r⟩

private def removeAt (w : Fin H.graph.vertexCount) (φ : G.Iso (raise H w r)) :
    (lower G (pullSite G H r w φ).val r).Iso H where
  graphIso := φ.graphIso
  kappaPower_comm := by
    intro u n
    have h := (lowerIso φ (φ.graphIso.vertexEquiv.symm w) r).kappaPower_comm u n
    dsimp only [lowerIso] at h
    rw [Equiv.apply_symm_apply] at h
    simp only [lower, raise, Function.update_self,
      add_tsub_cancel_right, Function.update_idem, Function.update_eq_self] at h
    exact h
  legPsiPower_comm := φ.legPsiPower_comm
  halfEdgePsiPower_comm := φ.halfEdgePsiPower_comm

private theorem removal_ext (x y : Removal) (hv : x.1 = y.1)
    (hφ : x.2.graphIso = y.2.graphIso) : x = y := by
  rcases x with ⟨v, φ⟩
  rcases y with ⟨w, ψ⟩
  change v = w at hv
  subst w
  exact Sigma.ext rfl (heq_of_eq (DecoratedStableGraph.Iso.ext hφ))

private theorem insertion_ext (x y : Insertion) (hv : x.1 = y.1)
    (hφ : x.2.graphIso = y.2.graphIso) : x = y := by
  rcases x with ⟨v, φ⟩
  rcases y with ⟨w, ψ⟩
  change v = w at hv
  subst w
  exact Sigma.ext rfl (heq_of_eq (DecoratedStableGraph.Iso.ext hφ))

/-- The same underlying incidence identification transports the distinguished
vertex from the decorated target to the graph before insertion. -/
private def pointed : (Removal) ≃ (Insertion) where
  toFun x := ⟨x.2.graphIso.vertexEquiv x.1.val, insertAt G H r x.1 x.2⟩
  invFun y := ⟨pullSite G H r y.1 y.2, removeAt G H r y.1 y.2⟩
  left_inv x := removal_ext G H r _ _
    (Subtype.ext (x.2.graphIso.vertexEquiv.symm_apply_apply x.1.val)) rfl
  right_inv y := insertion_ext G H r _ _ (y.2.graphIso.vertexEquiv.apply_symm_apply y.1) rfl

-- Fixing one identification makes all others a torsor for the source automorphisms.
private def toAut (φ : G.Iso H) : G.Iso H ≃ G.Iso G where
  toFun ψ := ψ.trans φ.symm
  invFun ψ := ψ.trans φ
  left_inv ψ := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · exact Equiv.ext fun v ↦ φ.graphIso.vertexEquiv.apply_symm_apply _
    · exact Equiv.ext fun e ↦ φ.graphIso.edgeEquiv.apply_symm_apply _
    · funext e
      apply Equiv.ext
      intro b
      simp only [DecoratedStableGraph.Iso.trans, DecoratedStableGraph.Iso.symm,
        StableGraphCode.Iso.trans, StableGraphCode.Iso.symm, Equiv.trans_apply,
        Equiv.apply_symm_apply]
  right_inv ψ := by
    apply DecoratedStableGraph.Iso.ext
    apply StableGraphCode.Iso.ext
    · exact Equiv.ext fun v ↦ φ.graphIso.vertexEquiv.symm_apply_apply _
    · exact Equiv.ext fun e ↦ φ.graphIso.edgeEquiv.symm_apply_apply _
    · funext e
      apply Equiv.ext
      intro b
      simp only [DecoratedStableGraph.Iso.trans, DecoratedStableGraph.Iso.symm,
        StableGraphCode.Iso.trans, StableGraphCode.Iso.symm, Equiv.trans_apply,
        Equiv.symm_apply_apply]

attribute [local instance] DecoratedStableGraph.isoFintype

open Classical in
private theorem card_iso (hg : G.graph.totalGenus = g) (hh : H.graph.totalGenus = g) :
    (Fintype.card (G.Iso H) : ℚ) =
        (if mk G hg = mk H hh then 1 else 0) * (H.automorphismCount : ℚ) ∧
      (Fintype.card (G.Iso H) : ℚ) =
        (if mk G hg = mk H hh then 1 else 0) * (G.automorphismCount : ℚ) := by
  by_cases h : mk G hg = mk H hh
  · obtain ⟨φ⟩ : Nonempty (G.Iso H) := Quotient.exact h
    rw [if_pos h, one_mul, ← φ.automorphismCount_eq, G.automorphismCount_eq_card,
      Fintype.card_congr (toAut G H φ)]
    exact ⟨rfl, (one_mul _).symm⟩
  · have he : IsEmpty (G.Iso H) := ⟨fun φ ↦ h (mk_eq_mk hg hh ⟨φ⟩)⟩
    simp only [if_neg h, Fintype.card_eq_zero_iff.mpr he, Nat.cast_zero, zero_mul, and_self]

open Classical in
/-- Weighted count for removing one supported kappa index versus inserting it.
The original decoration on each side determines its own symmetry denominator.
The count distinguishes vertices, even when their kappa powers coincide. -/
theorem duality (G H : DecoratedStableGraph S)
    (hg : G.graph.totalGenus = g) (hh : H.graph.totalGenus = g) (r : ℕ+) :
    (G.automorphismCount : ℚ)⁻¹ *
        (∑ v : {v // r ∈ (G.kappaPower v).support},
          if mk (lower G v.val r) hg = mk H hh then (1 : ℚ) else 0) =
      (H.automorphismCount : ℚ)⁻¹ *
        (∑ w : Fin H.graph.vertexCount,
          if mk G hg = mk (raise H w r) hh then (1 : ℚ) else 0) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Fintype.card_congr (pointed G H r))
  rw [Fintype.card_sigma, Fintype.card_sigma, Nat.cast_sum, Nat.cast_sum] at h
  rw [inv_mul_eq_div, inv_mul_eq_div,
    div_eq_div_iff (Nat.cast_ne_zero.mpr G.automorphismCount_pos.ne')
      (Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'), Finset.sum_mul, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun v _ ↦ (card_iso (lower G v.val r) H hg hh).1.symm).trans
    (h.trans (Finset.sum_congr rfl fun w _ ↦ (card_iso G (raise H w r) hg hh).2))

end AxiomaticGW.GKM.GiventalKappaCount
