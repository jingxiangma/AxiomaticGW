/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw

/-! # Combinatorial degrees of the ordered smoothing terms

All rational vertices here have at most four special points. For two
elliptic flags, the string equation removes the old degree-zero markings
one by one. Each admissible sequence ends at a degree of 1/24. With just
one flag there is only one sequence. This computes the scalar test on the
archive separately from the class comparison.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients

/-- Multiplicity at an elliptic vertex after removing the zero cotangent powers
on the old markings. The two-flag case has at most two such markings. -/
def ways (old : ℕ) (flags : List ℕ) : ℕ :=
  match flags with
  | [a, b] => ((List.range (old+1)).map fun i ↦
      if i ≤ a ∧ old - i ≤ b then old.choose i else 0).sum
  | _ => 1

/-- Product of vertex degrees multiplied by 24. Unstable factors
already occur in the moving coefficient. The parallel cycles have no
elliptic vertex and so the overall multiplier is retained there. -/
def numerator (r : Bool) (i : Fin 20) (h : ℕ) (flags : List (List ℕ)) : ℕ :=
  let graph := incidence r i
  let scale := if graph.1.any (fun v ↦ v.1 == 1) then 1 else 24
  scale * ((graph.1.zip flags).map fun ⟨v, f⟩ ↦
    let n := v.2.2.length + f.length
    if v.1 = 0 then if f.sum = n - 3 then 1 else 0
    else if f.sum + h = n then ways v.2.2.length f else 0).prod

/-- The independent ordered degree weights on a single support. -/
def weights (r : Bool) (i : Fin 20) : List ℕ :=
  (orders r i).map fun p ↦ numerator r i p.1 p.2

/-- Contract each scalar in its original slot against its degree weight.
The shape of the input is checked separately by the full expansion identity. -/
def rowValue (t : Raw) (r : Bool) (i : Fin 20) : Coefficient :=
  (List.zipWith (fun z (n : ℕ) ↦ z.2.2 * (n : Coefficient)) (t r i) (weights r i)).sum / 24

/-- Numerical matrix at a single support, normalized with both ordered states. -/
def scalarTerm (t : Raw) (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (r : Bool) (i : Fin 20) (j l : Fin 4) : Coefficient :=
  ins r i 0 j * ins r i 1 l * rowValue t r i

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
