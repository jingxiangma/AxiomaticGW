/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFrame
public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutGeometry

/-! # Geometric representatives of all cubic unmarked columns

Indices 0–16 follow the admcycles monomial order. The remaining seven
are formal strata whose decoration exceeds one component dimension.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.UnmarkedGenusTwo

open TautologicalStratum
open GiventalEllipticTwoFrame (handleStable)
open GiventalGenusTwoHandleCut (labels)
open EllipticPairTopFrame (kappaPower)

local notation "s" => GiventalGenusTwoHandle.stable (Fin 0)
local notation "t" => handleStable

/-- Glue two elliptic flags and return to the canonical empty label set. -/
def bridge (x y : TautologicalStratum 1 (Option (Fin 0))) : TautologicalStratum 2 (Fin 0) :=
  (x.separating y).relabel finSumFinEquiv

/-- Glue both flags on one elliptic curve in their declared order. -/
def close (i : Fin 19) : TautologicalStratum 2 (Fin 0) :=
  ((EllipticPairTopFrame.columns i).relabel labels).nonseparating

/-- Monomial κ₁κ₂. -/
def mixed := DecoratedStableGraph.kappaVector 2 (fun _ ↦ 1)

/-- Raw gluing classes, with the seven dimensionally forced zeros last. -/
def columns : Fin 24 → TautologicalStratum 2 (Fin 0) :=
  let smooth := oneVertex 2 _ s
  let elliptic := oneVertex 1 _ t
  let k := kappaGenerator 1 _ t 1
  let p := elliptic 0 (Pi.single none 1)
  let u := fundamental 1 _ t
  ![kappaGenerator 2 _ s 3, smooth mixed 0, smooth (Finsupp.single 1 3) 0,
    bridge k k, bridge k p, bridge p p,
    close 0, close 1, close 2, close 4, close 6, close 11, close 12,
    close 7, close 8, close 17, close 18,
    bridge (kappaGenerator 1 _ t 2) u, bridge (elliptic (Finsupp.single 1 2) 0) u,
    bridge (elliptic (Finsupp.single 1 1) (Pi.single none 1)) u,
    bridge (elliptic 0 (Pi.single none 2)) u, close 13, close 14, close 15]

/-- Representative with computable kappa exponents at every vertex. -/
def representative : Fin 24 → DecoratedStableGraph (Fin 0) :=
  let attach (x y : DecoratedStableGraph (Option (Fin 0))) :=
    (x.separating y).relabel (finSumFinEquiv : Fin 0 ⊕ Fin 0 ≃ Fin 0)
  let glue (i : Fin 19) := ((EllipticPairTopFrame.representative i).relabel labels).nonseparating
  let smooth := DecoratedStableGraph.oneVertex 2 _ s
  let elliptic := DecoratedStableGraph.oneVertex 1 _ t
  let k := elliptic (kappaPower 1 1) 0
  let p := elliptic 0 (Pi.single none 1)
  let u := elliptic 0 0
  ![smooth (kappaPower 3 1) 0, smooth mixed 0, smooth (kappaPower 1 3) 0,
    attach k k, attach k p, attach p p,
    glue 0, glue 1, glue 2, glue 4, glue 6, glue 11, glue 12,
    glue 7, glue 8, glue 17, glue 18, attach (elliptic (kappaPower 2 1) 0) u,
    attach (elliptic (kappaPower 1 2) 0) u,
    attach (elliptic (kappaPower 1 1) (Pi.single none 1)) u,
    attach (elliptic 0 (Pi.single none 2)) u, glue 13, glue 14, glue 15]

theorem genus (j : Fin 24) : (representative j).graph.totalGenus = 2 := by
  fin_cases j <;> decide +kernel

private theorem single_eq (j : ℕ+) (m : ℕ) : Finsupp.single j m = kappaPower j m := by
  have h : ∀ i : ℕ+, j.val < i.val → (Finsupp.single j m : ℕ+ →₀ ℕ) i = 0 := by
    intro i hi
    exact Finsupp.single_eq_of_ne (ne_of_gt hi)
  simpa only [Finsupp.single_apply, kappaPower] using
    (DecoratedStableGraph.kappaVector_truncate _ _ h).symm

set_option maxRecDepth 5000 in
theorem columns_eq (j : Fin 24) : TautologicalStratum.mk (representative j) (genus j) =
    columns j := by
  simp only [columns, close, ← EllipticPairTopFrame.columns_eq, kappaGenerator, single_eq]
  fin_cases j <;> rfl

theorem columns_codimension : ∀ j, (columns j).codimension = 3 := by
  simp only [← columns_eq]
  decide +kernel

theorem columns_injective : Function.Injective columns := by
  have h : Function.Injective (fun j ↦ TautologicalStratum.mk (representative j) (genus j)) := by
    decide +kernel
  exact (funext columns_eq) ▸ h

/-- The frame contains exactly the full formal top sector. -/
theorem complete_frame : Finset.univ.image columns =
    (boundedStrata (Fin 0) 2 3).filter (fun x ↦ x.codimension = 3) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(mem_boundedStrata ..).mpr (columns_codimension j).le,
      columns_codimension j⟩
  · rw [top_count, Finset.card_image_of_injective _ columns_injective,
      Finset.card_univ, Fintype.card_fin]

end AxiomaticGW.GKM.UnmarkedGenusTwo
