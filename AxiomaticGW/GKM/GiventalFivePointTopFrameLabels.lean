/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointLabels
public import AxiomaticGW.Tautological.KappaRealization

/-! # Labels and geometric columns for the top of the five-point rational curve

A pair is ordered along the shorter arc of the cyclically labelled pentagon.
For a two-node tree we choose the centre label, then the partner of its
successor. The two outer vertices are unordered in the graph quotient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopFrame

open TautologicalStratum
open GiventalFivePointLabels (main inner)
open StableArity (zero_option_fin_two)

/-- The five-point rational curve is stable. -/
theorem stable : StableArity 0 (Fin 5) := by norm_num [StableArity]

/-- The shorter directed arc starts at the first entry and has length one
for `false` or two for `true`. -/
abbrev Pair := Fin 5 × Bool

/-- The first three labels belong to the main component. At starting
label zero the orders are `[2,3,4 | 0,1]` and `[1,3,4 | 0,2]`. -/
def labels (p : Pair) : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  finSumFinEquiv.trans ((Equiv.addLeft (2 : Fin 5)).trans
    ((if p.2 then Equiv.swap 1 2 else Equiv.refl _).trans (Equiv.addLeft p.1)))

/-- At centre zero the three orders are `[0,3,4 | 1,2]`, `[0,4,2 | 1,3]`
and `[0,3,2 | 1,4]`. Translate each entry by the centre label. -/
def treeLabels (k : Fin 5) (i : Fin 3) : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  finSumFinEquiv.trans ((Equiv.swap (1 : Fin 5) 3).trans
    ((Equiv.swap 4 (Fin.natAdd 2 i)).trans (Equiv.addLeft k)))

/-- Smooth product of κ₁ with a single labelled cotangent. -/
def kappaPsi (i : Fin 5) := oneVertex 0 _ stable (Finsupp.single 1 1) (Pi.single i 1)

/-- Smooth square at a single marking. -/
def psiSq (i : Fin 5) := oneVertex 0 _ stable 0 (Pi.single i 2)

/-- Smooth product of two distinct labelled cotangents. -/
def doublePsi (p : Pair) := oneVertex 0 _ stable 0
  (Pi.single (labels p (.inr 0)) 1 + Pi.single (labels p (.inr 1)) 1)

/-- A degree-one decoration. The outer `none` is κ₁ and `some none` is
the node cotangent. The remaining entries are old cotangents. -/
def decoration {m : ℕ} (s : StableArity 0 (Option (Fin m))) :
    Option (Option (Fin m)) → TautologicalStratum 0 (Option (Fin m))
  | none => kappaGenerator 0 _ s 1
  | some i => oneVertex 0 _ s 0 (Pi.single i 1)

/-- A one-node stratum decorated on the four-point component. -/
def onMain (p : Pair) (d : Option (Option (Fin 3))) :=
  ((decoration main d).separating (fundamental 0 _ zero_option_fin_two)).relabel (labels p)

/-- A formal one-node stratum whose decoration exceeds the dimension of the tail. -/
def onTail (p : Pair) (d : Option (Option (Fin 2))) :=
  ((fundamental 0 _ main).separating (decoration zero_option_fin_two d)).relabel (labels p)

/-- A two-node tree with central label `k` and outer pair `k+1, k+2+i` modulo five. -/
def tree (k : Fin 5) (i : Fin 3) :=
  ((inner 0).separating (fundamental 0 _ zero_option_fin_two)).relabel (treeLabels k i)

end AxiomaticGW.GKM.GiventalFivePointTopFrame
