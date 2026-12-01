/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticRows
public import AxiomaticGW.GKM.GenusTwoHodgeProducts

/-! # The native top Hodge packet and the two quartic graph generators -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuartic
open RelationCertificate AdmcyclesHodgeStrataCandidates AdmcyclesHodgeStrataIsomorphisms
open GenusTwoClassicalQuarticRows GenusTwoLocalizationClass

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
-- Each actual source monomial retains its vertex, kappa, leg and node decorations.
/-- All 252 ordered occurrences in the raw (2,2) product map to their original
full-stable monomial coordinates, with graph isomorphisms checked in the kernel. -/
theorem held_columns (i : Fin 252) : raw22Degree4Columns i = columns (indices i) := by
  fin_cases i <;> first
    | rfl
    | apply TautologicalStratum.mk_eq_mk_of_isomorphic?
      simp only [DecoratedStableGraph.toDecoration_eq_mk]
      decide +kernel

set_option maxRecDepth 6000 in
/-- Grouping all native occurrences recovers the independent 92-column vector. -/
theorem interpret_hodge : interpret columns hodge = raw22Degree4 := by
  have hw : (∑ j, Pi.single (indices j) (raw22Degree4Coordinates j)) = hodge := by
    funext j
    revert j
    decide +kernel
  rw [← hw]
  exact (interpret_grouped raw22Degree4Columns columns indices raw22Degree4Coordinates
    held_columns).symm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

private theorem vanish (v : Coordinates 92) (w : Certificate 82) (hw : check rows v w = true)
    (h : ∀ j, w.weights j ≠ 0 → ev (interpret columns (rows j)) = 0) :
    ev (interpret columns v) = 0 := by
  rw [← (check_eq_true_iff rows v w).mp hw, interpret_combination, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul]
  by_cases hj : w.weights j = 0
  · rw [hj, zero_smul]
  · rw [h j hj, smul_zero]

theorem hodge_vanish
    (h : ∀ j, hodgeWitness.weights j ≠ 0 → ev (interpret columns (rows j)) = 0) :
    ev raw22Degree4 = 0 := by
  rw [← interpret_hodge]
  exact vanish ev _ _ hodge_checked h

theorem mixed_vanish
    (h : ∀ j, mixedWitness.weights j ≠ 0 → ev (interpret columns (rows j)) = 0) :
    ev (interpret columns mixed) = 0 :=
  vanish ev _ _ mixed_checked h

/-- Four repeated linear insertions agree in free strata with the top Hodge packet. -/
theorem fourth_packet : interpret columns fourth = (3456 : ℚ) • raw22Degree4 := by
  rw [fourth_checked, map_smul, interpret_hodge]

/-- The class of the original (2,2) packet agrees with the natural Hodge square,
which pulls back from the unmarked genus-two moduli space of dimension three. -/
theorem realized_hodge {C : StableCurveCohomology ℚ} (D : HodgeClasses C) (H : D.Natural)
    (A : StrataRealization C 2 (Fin 1))
    (h : ∀ j, hodgeWitness.weights j ≠ 0 → A.map (interpret columns (rows j)) = 0) :
    A.map raw22Degree4 = (D.second 1 : C.H 2 (Fin 1)) ^ 2 :=
  (hodge_vanish A.map h).trans (top_hodge_square_zero H 1).symm

end AxiomaticGW.GKM.GenusTwoClassicalQuartic
