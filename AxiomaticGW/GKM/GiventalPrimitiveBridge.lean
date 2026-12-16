/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveVariation
public import AxiomaticGW.GKM.GiventalPrimitiveColor

/-! # Off-diagonal primitive contributions come from separating edges

A change of color forces the corresponding classical edge coefficient
to vanish. The primitive product rule therefore permits just one change.
It must separate the graph, and either side has one constant color.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveBridge

open GiventalNovikovEdge (Coefficients rationalAlgebra)
open GiventalNovikovGraphAction (coeffAt)
open GiventalNovikovClassical (zeroCoeff)
open GiventalPrimitiveVariation (split edge edgeTerm complement)
open GiventalPrimitiveColor (Away pair pair_endpoint sum_connected sum_separating)
open GiventalGraphAction (Factors jet_bounds)

variable {B K ι W : Type*} [AddCancelCommMonoid B] [CommRing K]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {β : B} (hb : β ∈ D.bounded E)
    (J : Factors N (Coefficients D K E) ι W)
    {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (c : Fin G.graph.vertexCount → ι) (a : S → W)

local notation "z" => zeroCoeff (K := K) D E

/-- The diagonality required only at the zero curve, through the jet order. -/
def Diagonal : Prop :=
  ∀ p q, p + q + 1 ≤ N → ∀ i j, i ≠ j → z (J.edge p q i j) = 0

variable (hJ : Diagonal J) (hd : G.codimension ≤ N) (e : Fin G.graph.edgeCount)

include hJ hd in
private theorem off (h : c (G.graph.endpoint e 0) ≠ c (G.graph.endpoint e 1)) :
    z (edge J G c e) = 0 :=
  hJ _ _ (((jet_bounds G).2.2 e).trans hd) _ _ h

include hJ hd in
/-- One more color change annihilates the complement, even on parallel edges. -/
theorem complement_zero (hc : ¬ Away G.graph e c) : complement J G c a e = 0 := by
  unfold Away at hc
  push Not at hc
  obtain ⟨k, hk, h⟩ := hc
  rw [complement, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    (off J G c hJ hd k h), mul_zero]

private theorem crossing_of_not_constant
    (hc : c ∉ Set.range (fun i : ι ↦ fun _ : Fin G.graph.vertexCount ↦ i)) :
    ∃ j, c (G.graph.endpoint j 0) ≠ c (G.graph.endpoint j 1) := by
  by_contra! hf
  apply hc
  let v : Fin G.graph.vertexCount := ⟨0, G.graph.vertexCount_pos⟩
  refine ⟨c v, ?_⟩
  funext w
  change c v = c w
  induction G.graph.connected v w with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := step
    · exact ih.trans (hf j)
    · exact ih.trans (hf j).symm

variable [DecidableEq ι]

/-- The part of the distinguished-edge contribution with different colors. -/
def crossing : K :=
  if c (G.graph.endpoint e 0) = c (G.graph.endpoint e 1) then 0 else edgeTerm hb J G c a e

variable [DecidableEq B] (hne : β ≠ 0) (hs : D.splittings β = {(0, β), (β, 0)})

include hJ hd hne hs in
/-- A nonconstant assignment receives no positive vertex or leg correction. -/
theorem nonconstant
    (hc : c ∉ Set.range (fun i : ι ↦ fun _ : Fin G.graph.vertexCount ↦ i)) :
    coeffAt ⟨β, hb⟩ (J.colored G c a) = ∑ k, crossing hb J G c a k := by
  obtain ⟨j, hj⟩ := crossing_of_not_constant G c hc
  rw [split hb J G c a hne hs, Finset.prod_eq_zero (Finset.mem_univ j)
    (off J G c hJ hd j hj), mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold crossing
  split
  · rename_i h
    have he : j ≠ k := fun hjk ↦ hj (hjk.symm ▸ h)
    rw [edgeTerm, complement_zero J G c a hJ hd k (fun hf ↦ hj (hf j he)), zero_mul]
  · rfl

variable [Fintype ι]

include hJ hd hne hs in
/-- Separate all constant assignments before summing over the distinguished edge. -/
theorem colors :
    (∑ c, coeffAt ⟨β, hb⟩ (J.colored G c a)) =
      (∑ i, coeffAt ⟨β, hb⟩ (J.colored G (fun _ ↦ i) a)) +
      ∑ k, ∑ c, crossing hb J G c a k := by
  rw [← sub_eq_iff_eq_add, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k c ↦ crossing hb J G c a k), ← Finset.sum_sub_distrib]
  symm
  apply Fintype.sum_of_injective (fun i (_ : Fin G.graph.vertexCount) ↦ i)
  · exact fun _ _ h ↦ congrFun h ⟨0, G.graph.vertexCount_pos⟩
  · intro c hc
    exact sub_eq_zero.mpr (nonconstant hb J G c a hJ hd hne hs hc)
  · intro i
    simp only [crossing, if_true, Finset.sum_const_zero, sub_zero]

/-- A bridge contributes one ordered pair of distinct colors. The automorphism
denominator belongs to the original graph and is applied after this sum. -/
def bridge : K := by
  classical
  exact if h : G.graph.ConnectedAway e then 0 else
    ∑ i, ∑ j, if i = j then 0 else edgeTerm hb J G (pair G.graph e h i j) a e

omit [DecidableEq B] in
include hJ hd in
/-- The ordered pair comes from the given flags, so there is no extra factor of two. -/
theorem colors_at_edge :
    (∑ c, crossing hb J G c a e) = bridge hb J G a e := by
  have hf (c) (hc : ¬ Away G.graph e c) : crossing hb J G c a e = 0 := by
    simp only [crossing, edgeTerm, complement_zero J G c a hJ hd e hc, zero_mul, ite_self]
  unfold bridge
  split
  · rename_i h
    rw [sum_connected _ _ h _ hf]
    simp only [crossing, if_true, Finset.sum_const_zero]
  · rename_i h
    rw [sum_separating _ _ h _ hf]
    simp only [crossing, pair_endpoint, Matrix.cons_val_zero, Matrix.cons_val_one]

end AxiomaticGW.GKM.GiventalPrimitiveBridge
