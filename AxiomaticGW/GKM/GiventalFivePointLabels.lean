/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailNested
public import AxiomaticGW.GKM.GiventalRationalTailCrossing
public import AxiomaticGW.GKM.GiventalNodeFactorization

/-! # Labels for the five-point rational boundary

Fix the two-point tail and index the other nine boundary divisors by their
position relative to it.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointLabels

open TautologicalStratum GiventalNodeFactorization
open GiventalRationalTailNested (outerStable middleStable ambientLabels)
open StableArity (zero_option_fin_two)

/-- The first three marks stay on the main component. -/
abbrev Marks := Fin 3 ⊕ Fin 2

/-- The main component has three old marks and the node. -/
theorem main : StableArity 0 (Option (Fin 3)) := by
  norm_num [StableArity]

/-- The five-pointed ambient curve is stable. -/
theorem total : StableArity 0 Marks := main.separating zero_option_fin_two

/-- Send the singleton to the specified old mark of the main component. -/
def choose (i : Fin 3) : Fin 2 ⊕ Fin 1 ≃ Fin 3 :=
  finSumFinEquiv.trans (Equiv.swap (2 : Fin 3) i)

/-- Send the second singleton to the specified tail mark. -/
def chooseTwo (j : Fin 2) : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv.trans (Equiv.swap (1 : Fin 2) j)

/-- Cotangent line at an ambient mark. -/
abbrev psi (t : Marks) := oneVertex 0 Marks total 0 (Pi.single t 1)

/-- Cotangent line on the main component, including the branch of the node. -/
abbrev mainPsi (t : Option (Fin 3)) := oneVertex 0 _ main 0 (Pi.single t 1)

/-- The divisor along which the class is pulled back. -/
def tail := (bridge main zero_option_fin_two).stratum

/-- The boundary with the two main marks other than `i` on their own component. -/
def nested (i : Fin 3) :=
  (bridge zero_option_fin_two (outerStable zero_option_fin_two (Fin 1))).stratum.relabel
    (ambientLabels (choose i) (Fin 2))

/-- Restriction of the nested divisor to the main component. -/
def inner (i : Fin 3) :=
  (bridge zero_option_fin_two (middleStable (Fin 1))).stratum.relabel
    (GiventalRationalTailRestriction.rightLabels (choose i))

/-- The larger side of a crossing split is stable. -/
theorem crossMain : StableArity 0 (Option (Fin 2 ⊕ Fin 1)) := by
  norm_num [StableArity]

/-- The smaller side of a crossing split is stable. -/
theorem crossTail : StableArity 0 (Option (Fin 1 ⊕ Fin 1)) := by
  norm_num [StableArity]

/-- The divisor with a two-point tail joining the chosen marks across the split. -/
def crossed (i : Fin 3) (j : Fin 2) :=
  (bridge crossMain crossTail).stratum.relabel
    (GiventalRationalTailCrossing.labels (choose i) (chooseTwo j))

end AxiomaticGW.GKM.GiventalFivePointLabels
