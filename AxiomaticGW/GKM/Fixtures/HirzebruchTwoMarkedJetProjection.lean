/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetLinear
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedWeights
public import AxiomaticGW.GKM.Fixtures.MarkedProjectorLow
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor

/-! # The codimension-one part of the marked cubic packet

Project the realized tensor to the four divisor strata and distribute the
full exceptional double among the inverse metric, loop or translation, and
the moving column of the original flat state.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedJetProjection

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedDegree (part part_eq)
open HirzebruchTwoMarkedJetLinear (psi_entry kappa_entry irr_entry sep_entry)
open HirzebruchTwoMarkedWeights (entry)
open HirzebruchTwoWindow (double_mem triple_coeff)
open MarkedProjectorLow (divisors divisor_frame distinct)
open StrataModule (basis)
open TautologicalStratum (boundedStrata mem_boundedStrata)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "Stratum" => TautologicalStratum 2 (Fin 1)

variable {g h u : Fin 4 → Series} {P Q η : Mat}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D 2 3 g h R T)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 2 (Fin 1))

/-- The four ordered entries include the six possible allocations of the
curve in each threefold product. -/
theorem weight (j d : Fin 4) :
    frame.surfaceTermWeight jet β double_mem (divisors d) (fun _ ↦ Pi.single j 1) =
      entry P h R T j d := by
  -- The divisor lemmas use the localization algebra. Both rational structures are unique.
  rw [show (DivisionRing.toRatAlgebra : Algebra ℚ Coefficient) = OreLocalization.instAlgebra from
    Subsingleton.elim _ _]
  have hn : 1 ≤ 3 := by decide
  fin_cases d
  · refine (psi_entry frame jet hn j).trans ?_
    change -NovikovSeries.coeff D β (∑ i, ∑ k, h i * R 1 i k * P k j) = _
    simp only [map_sum, triple_coeff]
    rfl
  · refine (kappa_entry frame jet hn j).trans ?_
    change NovikovSeries.coeff D β (∑ i, h i * T 2 i * P i j) = _
    simp only [map_sum, triple_coeff]
    rfl
  · refine (irr_entry frame jet hn j).trans ?_
    change NovikovSeries.coeff D β (∑ i, h i * R 1 i i * P i j) / 2 = _
    simp only [map_sum, triple_coeff]
    rfl
  · refine (sep_entry frame jet hn j).trans ?_
    change NovikovSeries.coeff D β (∑ i, ∑ k, h i * R 1 k i * P i j) = _
    simp only [map_sum, triple_coeff]
    rfl

private theorem part_sum (f : Stratum → Coefficient) :
    part 1 (∑ x ∈ @boundedStrata (Fin 1) _ (Classical.decEq _) 2 3,
      f x • Z.map (basis x)) =
      ∑ d, f (divisors d) • Z.map (basis (divisors d)) := by
  have term (x : Stratum) :
      part 1 (f x • Z.map (basis x)) =
        if x.codimension = 1 then f x • Z.map (basis x) else 0 :=
    part_eq 1 (Submodule.smul_mem _ _ (Z.map_basis_degree x))
  have exactDivisors :
      (@boundedStrata (Fin 1) _ (Classical.decEq _) 2 3).filter (fun x ↦ x.codimension = 1) =
        Finset.univ.image divisors := by
    rw [divisor_frame]
    ext x
    simp only [Finset.mem_filter, mem_boundedStrata]
    omega
  rw [map_sum]
  simp only [term, ← Finset.sum_filter, exactDivisors, Finset.sum_image distinct.injOn]

/-- The one-marked cubic tensor at 2E has these four divisor terms on
each original surface basis vector, before imposing tautological relations. -/
theorem linear (j : Fin 4) :
    part 1 (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ Pi.single j 1)) =
      ∑ d : Fin 4, entry P h R T j d • Z.map (basis (divisors d)) := by
  have constant :
      (fun (_ : Fin 1) i ↦ NovikovSeries.C D ((Pi.single j 1 : Fin 4 → Coefficient) i)) =
        fun _ ↦ Pi.single j 1 := by
    funext _ i
    by_cases hi : i = j
    · subst i
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, map_zero]
  rw [frame.flatTensor_apply, constant]
  change part 1 (∑ x ∈ @boundedStrata (Fin 1) _ (Classical.decEq _) 2 3,
    frame.surfaceTermWeight jet β double_mem x (fun _ ↦ Pi.single j 1) • Z.map (basis x)) = _
  rw [part_sum]
  simp only [weight]

end AxiomaticGW.GKM.HirzebruchTwoMarkedJetProjection
