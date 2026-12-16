/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSupportFactors
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSupportMonomial
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicWeights
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedWallColors

/-! # Vanishing of the line and point coefficients in the cubic comparison

The colors numbered 1 and 3 are the endpoints of the exceptional curve.
The flat labels numbered 1 and 3 are instead the pullback line and point.
Both restrictions vanish at both endpoints. If a contributing graph stays
away from the wall, all of its factors are constant along the exceptional ray.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedCubicSupport

open HirzebruchTwoMarkedRay
open HirzebruchTwoMarkedSupportFactors
open HirzebruchTwoMarkedJetCubic (vertex leg product entry)
open HirzebruchTwoMarkedContraction (colorSum)
open HirzebruchTwoMarkedCubicWeights (weights)
open EquivariantCoefficients (Coefficient)

variable {P : Mat} {g h : Fin 4 → Series} {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (H : Supported P g h R T)

/-- The fixed sum in the two unsupported flat columns. -/
theorem weights_zero (t : Fin 4) (ht : Wall t) (d : Fin 49) :
    weights (Pi.single t 1) d = 0 := by
  have h₀ : (0 : Fin 4) ≠ t := by unfold Wall at ht; omega
  have h₂ : (2 : Fin 4) ≠ t := by unfold Wall at ht; omega
  simp only [weights, Pi.single_eq_of_ne h₀, Pi.single_eq_of_ne h₂, mul_zero, add_zero]
  fin_cases d <;> simp only [Fin.reduceFinMk, Matrix.cons_val, zero_div]

/-- Only the two colors on the exceptional curve are needed at 2E.
The curve coefficient is taken after multiplying the graph factors. -/
def restrictedEntry (P : Mat) (g h : Fin 4 → Series) (R : ℕ → Mat)
    (T : ℕ → Fin 4 → Series) (t : Fin 4) (d : Fin 49) : Coefficient :=
  colorSum (HirzebruchTwoMarkedCubicContraction.count d) (fun i j k : Fin 2 ↦
    product g h R T (fun r ↦ P r t) (![1, 3] i) (![1, 3] j) (![1, 3] k) d ![2, 0]) /
      ((GenusTwoClassicalCubicRows.profiles d).symmetry : Coefficient)

include H

/-- A graph meeting a color off the exceptional wall contributes nothing at 2E. -/
theorem entry_restrict (t : Fin 4) (d : Fin 49) :
    entry P g h R T t d = restrictedEntry P g h R T t d := by
  unfold entry restrictedEntry
  refine congrArg (fun z : Coefficient ↦ z /
    ((GenusTwoClassicalCubicRows.profiles d).symmetry : Coefficient))
    (HirzebruchTwoMarkedWallColors.restrict _
      (HirzebruchTwoMarkedCubicContraction.count_bound d)
      (fun i j k ↦ product g h R T (fun r ↦ P r t) i j k d ![2, 0]) ?_)
  intro i j k hoff
  exact (HirzebruchTwoMarkedSupportMonomial.constant_off (vertex g h T)
    (leg g h R (fun r ↦ P r t)) (GiventalMetricEdge.edge g h R)
    (fun a G m n p _ ha ↦ vertex_constant H a ha G m n p)
    (fun n a hn ha ↦ leg_constant H a ha t n hn)
    (fun p q a b hd ha hb ↦ edge_constant H a b ha hb p q hd)
    (fun p q a b hd hab ↦ edge_vanish H a b hab p q hd) i j k d hoff).2

/-- Vanishing holds for each coloring, including those with three distinct colors. -/
theorem product_constant (t : Fin 4) (ht : Wall t) (i j k : Fin 4) (d : Fin 49) :
    Constant (product g h R T (fun r ↦ P r t) i j k d) :=
  HirzebruchTwoMarkedSupportMonomial.constant (vertex g h T)
    (leg g h R (fun r ↦ P r t)) (GiventalMetricEdge.edge g h R)
    (fun a G m n p _ ha ↦ vertex_constant H a ha G m n p)
    (fun n a hn ha ↦ leg_constant H a ha t n hn)
    (fun n a hn ha ↦ leg_vanish H a ha t ht n hn)
    (fun p q a b hd ha hb ↦ edge_constant H a b ha hb p q hd)
    (fun p q a b hd hab ↦ edge_vanish H a b hab p q hd) i j k d

/-- Extracting 2E after the ordered product gives zero for the line and point. -/
theorem entry_zero (t : Fin 4) (ht : Wall t) (d : Fin 49) :
    entry P g h R T t d = 0 := by
  have hz (i j k : Fin 4) := (product_constant H t ht i j k d).2
  unfold entry colorSum
  split_ifs <;> simp only [hz, Finset.sum_const_zero, zero_div]

/-- The two remaining basis labels are the unit and exceptional divisor.
Their 98 scalar checks suffice for the complete cubic table. -/
theorem complete
    (remaining : ∀ i : Fin 2, ∀ d, restrictedEntry P g h R T (![0, 2] i) d =
      weights (Pi.single (![0, 2] i) 1) d) (j : Fin 4) (d : Fin 49) :
    entry P g h R T j d = weights (Pi.single j 1) d := by
  by_cases hj : Wall j
  · rw [entry_zero H j hj, weights_zero j hj]
  have h : j = 0 ∨ j = 2 := by unfold Wall at hj; omega
  rw [entry_restrict H]
  rcases h with rfl | rfl
  · exact remaining 0 d
  · exact remaining 1 d

end AxiomaticGW.GKM.HirzebruchTwoMarkedCubicSupport
