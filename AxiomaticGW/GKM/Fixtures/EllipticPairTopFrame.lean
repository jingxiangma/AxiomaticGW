/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # Top-degree graph frame on the twice-marked elliptic curve

Seven smooth monomials, four decorated loops, six decorated separating
tails and two undecorated two-node graphs exhaust codimension two. The
marks remain labelled. No dimension vanishing on a rational component
or tautological relation is imposed in this formal graph frame.
-/

@[expose] public section
namespace AxiomaticGW.GKM.EllipticPairTopFrame

open TautologicalStratum
open GiventalEllipticTwoFrame (stable handleStable labels)
open StableArity (zero_option_fin_two)

local notation "normalization" => StableArity.double_option_iff.mpr stable

/-- Geometric columns in the order of smooth, irreducible, separating and
two-node strata. Labels zero and one on the WDVV curve become the two
branches of the last node. They lie together for the loop on a bridge
and on opposite vertices for the two parallel edges. -/
noncomputable def columns : Fin 19 → TautologicalStratum 1 (Fin 2) :=
  let attach (a : TautologicalStratum 1 (Option (Fin 0)))
      (b : TautologicalStratum 0 (Option (Fin 2))) :=
    (a.separating b).relabel (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
  let handle := fundamental 1 _ handleStable
  let tail := fundamental 0 _ zero_option_fin_two
  ![kappaGenerator 1 _ stable 2,
    oneVertex 1 _ stable (Finsupp.single 1 2) 0,
    oneVertex 1 _ stable (Finsupp.single 1 1) (Pi.single 0 1),
    oneVertex 1 _ stable (Finsupp.single 1 1) (Pi.single 1 1),
    oneVertex 1 _ stable 0 (Pi.single 0 2),
    oneVertex 1 _ stable 0 (Pi.single 1 2),
    oneVertex 1 _ stable 0 (fun _ ↦ 1),
    (kappaGenerator 0 _ normalization 1).nonseparating,
    (oneVertex 0 _ normalization 0 (Pi.single (some (some 0)) 1)).nonseparating,
    (oneVertex 0 _ normalization 0 (Pi.single (some (some 1)) 1)).nonseparating,
    (oneVertex 0 _ normalization 0 (Pi.single none 1)).nonseparating,
    attach (kappaGenerator 1 _ handleStable 1) tail,
    attach (oneVertex 1 _ handleStable 0 (Pi.single none 1)) tail,
    attach handle (kappaGenerator 0 _ zero_option_fin_two 1),
    attach handle (oneVertex 0 _ zero_option_fin_two 0 (Pi.single none 1)),
    attach handle (oneVertex 0 _ zero_option_fin_two 0 (Pi.single (some 0) 1)),
    attach handle (oneVertex 0 _ zero_option_fin_two 0 (Pi.single (some 1) 1)),
    ((WDVV.columns 0).relabel labels).nonseparating,
    ((WDVV.columns 1).relabel labels).nonseparating]

/-- Computable monomial for the single positive generator κⱼ to exponent m. -/
def kappaPower (j : ℕ+) (m : ℕ) : ℕ+ →₀ ℕ :=
  DecoratedStableGraph.kappaVector j.val fun i ↦
    if j = DecoratedStableGraph.kappaIndex j.val i then m else 0

/-- Use a finite κ vector when checking decorated graph identifications. -/
theorem single_eq (j : ℕ+) (m : ℕ) : Finsupp.single j m = kappaPower j m := by
  have h : ∀ i : ℕ+, j.val < i.val → (Finsupp.single j m : ℕ+ →₀ ℕ) i = 0 := by
    intro i hi
    exact Finsupp.single_eq_of_ne (ne_of_gt hi)
  simpa only [Finsupp.single_apply, kappaPower] using
    (DecoratedStableGraph.kappaVector_truncate _ _ h).symm

/-- Computable representatives for checking the profiles of the geometric columns. -/
def representative : Fin 19 → DecoratedStableGraph (Fin 2) :=
  let attach (a : DecoratedStableGraph (Option (Fin 0)))
      (b : DecoratedStableGraph (Option (Fin 2))) :=
    (a.separating b).relabel (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
  let smooth := DecoratedStableGraph.oneVertex 1 _ stable
  let rational := DecoratedStableGraph.oneVertex 0 _ normalization
  let handle := DecoratedStableGraph.oneVertex 1 _ handleStable
  let tail := DecoratedStableGraph.oneVertex 0 _ zero_option_fin_two
  ![smooth (kappaPower 2 1) 0,
    smooth (kappaPower 1 2) 0,
    smooth (kappaPower 1 1) (Pi.single 0 1),
    smooth (kappaPower 1 1) (Pi.single 1 1),
    smooth 0 (Pi.single 0 2),
    smooth 0 (Pi.single 1 2),
    smooth 0 (fun _ ↦ 1),
    (rational (kappaPower 1 1) 0).nonseparating,
    (rational 0 (Pi.single (some (some 0)) 1)).nonseparating,
    (rational 0 (Pi.single (some (some 1)) 1)).nonseparating,
    (rational 0 (Pi.single none 1)).nonseparating,
    attach (handle (kappaPower 1 1) 0) (tail 0 0),
    attach (handle 0 (Pi.single none 1)) (tail 0 0),
    attach (handle 0 0) (tail (kappaPower 1 1) 0),
    attach (handle 0 0) (tail 0 (Pi.single none 1)),
    attach (handle 0 0) (tail 0 (Pi.single (some 0) 1)),
    attach (handle 0 0) (tail 0 (Pi.single (some 1) 1)),
    ((WDVV.graph 0).relabel labels).nonseparating,
    ((WDVV.graph 1).relabel labels).nonseparating]

theorem genus (j : Fin 19) : (representative j).graph.totalGenus = 1 := by
  fin_cases j <;> decide +kernel

theorem columns_eq (j : Fin 19) : TautologicalStratum.mk (representative j) (genus j) =
    columns j := by
  simp only [columns, kappaGenerator, single_eq]
  fin_cases j <;> rfl

/-- Distinct columns are inequivalent even after forgetting the graph presentation. -/
theorem columns_injective : Function.Injective columns := by
  have h : Function.Injective (fun j ↦ TautologicalStratum.mk (representative j) (genus j)) := by
    decide +kernel
  exact (funext columns_eq) ▸ h

theorem columns_codimension : ∀ j, (columns j).codimension = 2 := by
  simp only [← columns_eq]
  decide +kernel

set_option maxRecDepth 25000 in
/-- Exhaustion at codimension two by the full stable decorated graph enumerator. -/
theorem complete_frame : Finset.univ.image columns =
    (boundedStrata (Fin 2) 1 2).filter (fun x ↦ x.codimension = 2) := by
  have count : ((boundedStrata (Fin 2) 1 2).filter (fun x ↦ x.codimension = 2)).card = 19 := by
    simp only [boundedStrata, strataAtSize_eq_semantic, StableGraphCode.validCandidates_eq_standard,
      StableGraphCode.standardCandidates, DecoratedStableGraph.decorations_eq_standard,
      DecoratedStableGraph.toDecoration_eq_mk]
    decide +kernel
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨(mem_boundedStrata ..).mpr (columns_codimension j).le,
      columns_codimension j⟩
  · rw [count, Finset.card_image_of_injective _ columns_injective,
      Finset.card_univ, Fintype.card_fin]

end AxiomaticGW.GKM.EllipticPairTopFrame
