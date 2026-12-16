/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementPacket
public import AxiomaticGW.Tautological.LegPsi

/-! # External cotangent powers on marked common refinements

Only the external leg decorations receive the given powers. The distinguished
flag, the order of the node branches and the rational orbit weight are retained.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalMarkedExternalPsi
open GiventalRefinementOrbits GiventalRefinementPacket
variable {S : Type} [Fintype S]

/-- Add cotangent powers at the original markings of a marked graph orbit. -/
def add (k : S → ℕ) (q : MarkedClass S) : MarkedClass S :=
  Quotient.map (sa := markedSetoid S) (sb := markedSetoid S)
    (fun m : Marked S ↦ ⟨m.graph.addLegPsi k, m.boundary⟩)
    (by rintro _ _ ⟨e, he⟩; exact ⟨e.addLegPsi k, he⟩) q

/-- Apply external cotangent powers to each term of a weighted marked graph sum. -/
def shift (K : Type*) [CommRing K] (k : S → ℕ) :
    (MarkedClass S →₀ K) →ₗ[K] (MarkedClass S →₀ K) :=
  Finsupp.lmapDomain K K (add k)

theorem shift_single (K : Type*) [CommRing K] (k : S → ℕ) (q : MarkedClass S) (a : K) :
    shift K k (Finsupp.single q a) = Finsupp.single (add k q) a :=
  Finsupp.mapDomain_single

/-- Rational orbit weights can be extended before or after the labelled shift. -/
theorem extend_shift (K : Type*) [CommRing K] [Algebra ℚ K] (k : S → ℕ)
    (r : MarkedClass S →₀ ℚ) :
    extend K (shift ℚ k r) = shift K k (extend K r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp only [map_zero, extend, Finsupp.mapRange_zero]
  | add x y hx hy =>
    have add' (a b : MarkedClass S →₀ ℚ) : extend K (a + b) = extend K a + extend K b :=
      Finsupp.mapRange_add (map_add (algebraMap ℚ K)) a b
    rw [map_add, add', add', map_add, hx, hy]
  | single q a => simp only [shift_single, extend, Finsupp.mapRange_single]

end AxiomaticGW.GKM.GiventalMarkedExternalPsi
