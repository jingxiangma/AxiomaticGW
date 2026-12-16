/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveMetric

/-! # Removing a distinguished kappa factor

The graph incidence, external powers and both flags of every edge are
unchanged. The vertex is distinguished before taking the automorphism
quotient. Its removal need not preserve the full automorphism group.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveKappa

open GiventalGraphAction (Factors kappaDegree)
open GiventalPrimitiveMetric (insertOne)

variable {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (v : Fin G.graph.vertexCount) (r : ℕ+)

/-- Remove one occurrence at a specified vertex. Only indices in the
support of that vertex enter the insertion formula below. -/
def lower : DecoratedStableGraph S :=
  { G with kappaPower := Function.update G.kappaPower v (G.kappaPower v - Finsupp.single r 1) }

/-- Transport removal of one kappa occurrence to the corresponding vertex. -/
def lowerIso {G H : DecoratedStableGraph S} (φ : G.Iso H)
    (v : Fin G.graph.vertexCount) (r : ℕ+) :
    (lower G v r).Iso (lower H (φ.graphIso.vertexEquiv v) r) where
  graphIso := φ.graphIso
  kappaPower_comm := by
    intro (w : Fin G.graph.vertexCount) t
    have hk (u) : H.kappaPower (φ.graphIso.vertexEquiv u) = G.kappaPower u :=
      Finsupp.ext (φ.kappaPower_comm u)
    change (lower H (φ.graphIso.vertexEquiv v) r).kappaPower (φ.graphIso.vertexEquiv w) t =
      (lower G v r).kappaPower w t
    simp only [lower, Function.update_apply, Equiv.apply_eq_iff_eq, hk]
  legPsiPower_comm := φ.legPsiPower_comm
  halfEdgePsiPower_comm := φ.halfEdgePsiPower_comm

/-- Removing an existing occurrence decreases the total degree by its index. -/
theorem codimension (hr : r ∈ (G.kappaPower v).support) :
    (lower G v r).codimension + r.val = G.codimension := by
  have hm : Finsupp.single r 1 ≤ G.kappaPower v :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr))
  have hk : kappaDegree (G.kappaPower v - Finsupp.single r 1) + r.val =
      kappaDegree (G.kappaPower v) := by
    have h : kappaDegree (Finsupp.single r 1) = r.val := by
      exact (show kappaDegree (Finsupp.single r 1) = r.val * 1 from
        Finsupp.sum_single_index (Nat.mul_zero _)).trans (Nat.mul_one _)
    calc
      _ = kappaDegree (G.kappaPower v - Finsupp.single r 1) +
            kappaDegree (Finsupp.single r 1) := by rw [h]
      _ = kappaDegree (G.kappaPower v - Finsupp.single r 1 + Finsupp.single r 1) :=
        (Finsupp.sum_add_index' (fun _ ↦ Nat.mul_zero _)
          (fun _ _ _ ↦ Nat.mul_add ..)).symm
      _ = _ := by rw [tsub_add_cancel_of_le hm]
  have hsum : (lower G v r).kappaCodimension + r.val = G.kappaCodimension := by
    let f := fun w : Fin G.graph.vertexCount ↦ kappaDegree ((lower G v r).kappaPower w)
    let g := fun w ↦ kappaDegree (G.kappaPower w)
    change (∑ w, f w) + r.val = ∑ w, g w
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ v),
      ← Finset.sum_erase_add _ g (Finset.mem_univ v), add_assoc]
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [f, g, lower, Function.update_of_ne (Finset.mem_erase.mp hw).1]
    · simpa only [f, g, lower, Function.update_self] using hk
  change G.graph.edgeCount + (lower G v r).kappaCodimension +
    G.legPsiCodimension + G.halfEdgePsiCodimension + r.val = _
  unfold DecoratedStableGraph.codimension
  omega

variable {K ι W : Type*} [CommRing K] {N : ℕ} (J : Factors N K ι W) (i : ι)
    (a : S → W) (u : ℕ+ → K)

/-- The response of a vertex product to a pure translation is a sum of
ordinary weights on graphs with one kappa power removed. The original
graph supplies the denominator, outside this formula. -/
theorem colored :
    insertOne (fun w ↦ J.vertex i (G.graph.genus w) (G.kappaPower w))
      (fun w ↦ ∑ t ∈ (G.kappaPower w).support, u t *
        J.vertex i (G.graph.genus w) (G.kappaPower w - Finsupp.single t 1)) *
      (∏ s, J.leg (G.legPsiPower s) i (a s)) *
      (∏ e, J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1) i i) =
    ∑ w, ∑ t ∈ (G.kappaPower w).support, u t * J.colored (lower G w t) (fun _ ↦ i) a := by
  simp only [insertOne, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  let f := fun v ↦ J.vertex i (G.graph.genus v) ((lower G w t).kappaPower v)
  have hp : ∏ v, f v = J.vertex i (G.graph.genus w) (G.kappaPower w - Finsupp.single t 1) *
      ∏ v ∈ Finset.univ.erase w, J.vertex i (G.graph.genus v) (G.kappaPower v) := by
    rw [← Finset.mul_prod_erase _ f (Finset.mem_univ w)]
    apply congrArg₂ (· * ·)
    · simp only [f, lower, Function.update_self]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      simp only [f, lower, Function.update_of_ne (Finset.mem_erase.mp hv).1]
  simp only [Factors.colored, mul_assoc]
  refine congrArg (u t * ·) ?_
  rw [← mul_assoc, ← hp]
  rfl

end AxiomaticGW.GKM.GiventalPrimitiveKappa
