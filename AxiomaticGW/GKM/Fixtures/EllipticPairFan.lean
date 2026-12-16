/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairCover
public import AxiomaticGW.GKM.EllipticCoverInventory
public import AxiomaticGW.GKM.Fixtures.EllipticCoverFan

/-! # Two original labels on the primitive elliptic fan

Refine each one-marked placement by the two possible images of the new
label. The ordering of rows can vary independently of the ordering of
the labels. Each row contains the original exponents and all upstairs
coefficients, including those that will integrate to zero.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairFan

open EquivariantCoefficients PrimitiveCalibrationEdges SemisimpleCalibration
open EllipticPairCover
open EllipticCoverContribution (Term)
open BlowupQuantumIdempotents (Index Direction)
open EquivariantCalibrationReplay (request)

/-- Wall, reversed flag, then two membership bits for the elliptic vertex. -/
abbrev Address := Fin 3 × Bool × Bool × Bool

/-- A row binds all the toric data to its entire smoothing expansion. -/
abbrev Row := Factors × List Term

variable (X : SurfaceTarget) (d : Direction X) (j l : Index X) (a b : ℕ)

/-- The eight labelled placements for every wall in the prescribed curve class. -/
def addresses : List Address :=
  (EllipticCoverFan.addresses X d).flatMap fun (t, rev, r) ↦
    [(t, rev, r, false), (t, rev, r, true)]

/-- The image of the contracted component of genus one. -/
def elliptic (z : Address) : Index X :=
  let edge := (fan X).edges (wall X z.1)
  if z.2.1 then edge.target else edge.source

/-- The opposite endpoint, possibly a stable contracted rational component. -/
def opposite (z : Address) : Index X :=
  let edge := (fan X).edges (wall X z.1)
  if z.2.1 then edge.source else edge.target

/-- Native numbering puts the rational vertex first. Original labels are one-based. -/
def incidence (z : Address) : SingleCoverInventory.Incidence :=
  let marks (v : Bool) :=
    (if z.2.2.1 = v then [1] else []) ++ (if z.2.2.2 = v then [2] else [])
  ([(0, (opposite X z).val, marks false), (1, (elliptic X z).val, marks true)], [(0, 1, 1)])

/-- Toric factors of a labelled placement. The moving edge has its table
orientation even when the outward flag has the opposite sign. -/
def factors (z : Address) : Factors :=
  let p := elliptic X z
  let q := opposite X z
  let v := (request X).restrictions
  let w := tangent X z.1
  ⟨z.2.2, a, b, if z.2.1 then -w else w, (request X).euler p, (request X).tangentSum p,
    (presentation X).weights d z.1 * w,
    v (if z.2.2.1 then p else q) j * v (if z.2.2.2 then p else q) l⟩

/-- All submitted factors must agree with the fan, including the degree-one
deformation factor computed from the normal bundle. -/
theorem factors_eq (z : Address) (f : Factors) (ha : Active X d z.1)
    (hr : f.retained = z.2.2) (h₁ : f.first = a) (h₂ : f.second = b)
    (hw : (if z.2.1 then -tangent X z.1 else tangent X z.1) = f.weight)
    (he : (request X).euler (elliptic X z) = f.euler)
    (ht : (request X).tangentSum (elliptic X z) = f.tangentSum)
    (hi : (request X).restrictions (if z.2.2.1 then elliptic X z else opposite X z) j *
      (request X).restrictions (if z.2.2.2 then elliptic X z else opposite X z) l = f.insertion)
    (hm : SurfaceLocalizationEdge.atEdge? (fan X) (wall X z.1) 1 = some f.edge) :
    factors X d j l a b z = f := by
  rw [deformation X d z.1 ha, Option.some.injEq] at hm
  simp only [factors, hw, he, ht, hi, hm]
  rw [← hr, ← h₁, ← h₂]

theorem weight_ne (z : Address) : (factors X d j l a b z).weight ≠ 0 := by
  simp only [factors]
  split
  · exact neg_ne_zero.mpr (tangent_ne_zero X z.1)
  · exact tangent_ne_zero X z.1

/-- The complete expansion associated to a specified labelled placement. -/
def row (z : Address) : Row :=
  let f := factors X d j l a b z
  (f, expansion f)

/-- Match the producer order before transporting sums by a permutation.
This applies to the unintegrated cohomology classes and their linear tests. -/
theorem of_inventory {M : Type*} [AddCommMonoid M] (φ : Row → M)
    (order : List Address) (rows : List Row) (hp : order.Perm (addresses X d))
    (hr : order.map (row X d j l a b) = rows) :
    (rows.map φ).sum = ((addresses X d).map (fun z ↦ φ (row X d j l a b z))).sum := by
  have h := (hp.map (row X d j l a b)).map φ
  rw [hr, List.map_map] at h
  exact h.sum_eq

end AxiomaticGW.GKM.EllipticPairFan
