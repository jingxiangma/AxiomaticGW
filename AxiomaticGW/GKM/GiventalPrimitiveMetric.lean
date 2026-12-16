/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalPrimitiveVariation

/-! # The metric contribution on a connected graph

A vertex of genus h carries the inverse metric to the power h − 1.
A diagonal edge carries it once. In a primitive variation their total
weight is therefore the genus of the graph minus one. The calculation
uses products with one site omitted and never divides by a graph factor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveMetric

open GiventalNovikovEdge (Coefficients)
open GiventalNovikovGraphAction (coeffAt)
open GiventalNovikovClassical (zeroCoeff)
open GiventalGraphAction (Factors)
open GiventalPrimitiveVariation (vertex leg edge edgeTerm complement)

variable {K A : Type*} [CommRing K] [Fintype A] [DecidableEq A]

/-- Insert a single variation into a product of classical values. -/
def insertOne (f u : A → K) : K :=
  ∑ x, u x * ∏ y ∈ Finset.univ.erase x, f y

private theorem rescale (f w : A → K) (r : K) :
    insertOne f (fun x ↦ r * w x * f x) = r * (∑ x, w x) * ∏ x, f x := by
  rw [insertOne, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [mul_assoc _ (f x), Finset.mul_prod_erase _ f (Finset.mem_univ x)]

private theorem rescale_add (f w u : A → K) (r : K) :
    insertOne f (fun x ↦ r * w x * f x + u x) =
      r * (∑ x, w x) * (∏ x, f x) + insertOne f u := by
  rw [← rescale]
  simp only [insertOne, add_mul, Finset.sum_add_distrib]

variable {S : Type} [Fintype S] (G : DecoratedStableGraph S)

/-- The Euler characteristic identity also holds in genus zero. -/
theorem exponent :
    (∑ v, ((G.graph.genus v : K) - 1)) + (G.graph.edgeCount : K) =
      (G.graph.totalGenus : K) - 1 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, StableGraphCode.totalGenus, StableGraphCode.firstBetti,
    Nat.cast_add, Nat.cast_sub G.graph.vertexCount_le_edgeCount_add_one, Nat.cast_add,
    Nat.cast_one, Nat.cast_sum]
  ring

variable [DecidableEq S]

/-- The three possible changes of a single-color graph. The first term includes
every vertex and edge metric variation. The others keep translations and legs separate. -/
def response (r : K) (V T : Fin G.graph.vertexCount → K) (L M : S → K)
    (E : Fin G.graph.edgeCount → K) : K :=
  r * ((G.graph.totalGenus : K) - 1) * ((∏ v, V v) * (∏ s, L s) * ∏ e, E e) +
    (insertOne V T * (∏ s, L s) + (∏ v, V v) * insertOne L M) * ∏ e, E e

variable {B ι W : Type*} [AddCancelCommMonoid B] [DecidableEq B]
    {D : EffectiveCurveMonoid B} {b N : ℕ} {β : B} (hb : β ∈ D.bounded b)
    (J : Factors N (Coefficients D K b) ι W)
    (i : ι) (a : S → W) (hne : β ≠ 0) (hs : D.splittings β = {(0, β), (β, 0)})

local notation "z" => zeroCoeff (K := K) D b
local notation "vtx" => vertex J G (fun _ ↦ i)
local notation "mark" => leg J G (fun _ ↦ i) a
local notation "node" => edge J G (fun _ ↦ i)

include hne hs in
/-- If all diagonal edges vary with the inverse metric, the only remaining
changes are the variation of the vertex translation and each marked input. -/
theorem colored (r : K) (T : Fin G.graph.vertexCount → K)
    (hv : ∀ v, coeffAt ⟨β, hb⟩ (vtx v) =
      r * ((G.graph.genus v : K) - 1) * z (vtx v) + T v)
    (he : ∀ e, coeffAt ⟨β, hb⟩ (node e) = r * z (node e)) :
    coeffAt ⟨β, hb⟩ (J.colored G (fun _ ↦ i) a) =
      response G r (fun v ↦ z (vtx v)) T (fun s ↦ z (mark s))
        (fun s ↦ coeffAt ⟨β, hb⟩ (mark s)) (fun e ↦ z (node e)) := by
  let V := fun v ↦ z (vtx v)
  let L := fun s ↦ z (mark s)
  let E := fun e ↦ z (node e)
  have eh (e) : edgeTerm hb J G (fun _ ↦ i) a e =
      r * ((∏ v, V v) * (∏ s, L s) * ∏ k, E k) := by
    rw [edgeTerm, he, complement]
    change ((∏ v, V v) * (∏ s, L s) * ∏ k ∈ Finset.univ.erase e, E k) * (r * E e) = _
    rw [mul_left_comm, mul_assoc _ _ (E e), Finset.prod_erase_mul _ E (Finset.mem_univ e)]
  rw [GiventalPrimitiveVariation.colored hb J G _ a hne hs, response, ← exponent G]
  simp only [hv, eh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ v, (r * ((G.graph.genus v : K) - 1) * V v + T v) *
        ∏ w ∈ Finset.univ.erase v, V w) = _ from
      rescale_add V (fun v ↦ (G.graph.genus v : K) - 1) T r]
  dsimp only [insertOne, V, L, E]
  ring

end AxiomaticGW.GKM.GiventalPrimitiveMetric
