/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPacketEdge
public import AxiomaticGW.GKM.GiventalTestPrecision

/-! # The imported cubic graph action in the native frame

Use only equality on the energy window. The surface class is the
truncated graph sum. Even in stable dimension four its coefficients
are determined through codimension three.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicImported

open EquivariantCoefficients Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveCubicLoop (dualCubic)
open PrimitiveCubicPacketEdge (inverseWeight)
open GiventalNovikovJet (cubicLoop cubicTranslation quotient_eq_iff)
open GiventalNovikovEdge (project)
open GiventalNovikovGraphAction (factors)

variable (X : SurfaceTarget)
local notation "π" => project X.effective (bound X)
local notation "φ" => exportHom X Coefficient

variable {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (F : GiventalNovikovFrame.Certified X.effective (bound X) g P Q η u)
    (c : GiventalNovikovJet.Certified X.effective (bound X) 3 g h R T)
    (hg : ∀ i b, b ∈ X.effective.bounded (bound X) → g i b = seriesNorm X i b)
    (hh : ∀ i b, b ∈ X.effective.bounded (bound X) → h i b = seriesInverseNorm X i b)
    (hr : ∀ n ≤ 3, ∀ i j b, b ∈ X.effective.bounded (bound X) → R n i j b =
      cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X) n i j b)
    (ht : ∀ n ≤ 4, ∀ i b, b ∈ X.effective.bounded (bound X) → T n i b =
      cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X) n i b)
    (hp : ∀ i j b, b ∈ X.effective.bounded (bound X) → P i j b = forwardSeries X i j b)

local notation "L" => cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)

include hg hh hr ht hp in
/-- The actual imported sum for this basis state and full curve vector.
No order-four term on the one-marked space is asserted. -/
theorem graph (d : Fin (count X)) (j : Index X) {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 2 (Fin 1)) :
    F.surfaceClass c (curve X d) (curve_mem X d) 2 Z (fun _ ↦ Pi.single j 1) =
      (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) 2 Z
        (fun _ ↦ Pi.single j 1) :=
  GiventalNovikovRestriction.surfaceClass_at_order (le_refl (bound X)) F (frame X) c
    (curve X d) (curve_mem X d) (certified_three X) hg hh hr ht hp _ _ (fun _ _ _ _ ↦ rfl) Z

/-- Local coefficients at the highest power supplied by the cubic packet.
The first entry uses the submitted surface basis and the others use the
projector frame on internal flags. -/
structure Entries (j : Index X) : Prop where
  /-- The moving state is transformed by the negative cubic adjoint. -/
  leg : ∀ i, (factors c).leg 3 i (P *ᵥ Pi.single j 1) =
    φ (-((dualCubic X * forward X) i j))
  /-- The unit correction sums the same adjoint with opposite sign. -/
  unit : ∀ i, π (T 4 i) = φ ((dualCubic X *ᵥ 1) i)
  /-- The first flag carries both powers. -/
  left : ∀ i k, (factors c).edge 2 0 i k = φ (dualCubic X i k * inverseWeight X k)
  /-- Each flag carries one power. -/
  both : ∀ i k, (factors c).edge 1 1 i k =
    φ (PrimitiveCubicMixed.kernel X i k * inverseWeight X k)
  /-- The opposite ordering exchanges the two indices. -/
  right : ∀ i k, (factors c).edge 0 2 i k = φ (dualCubic X k i * inverseWeight X i)

include hg hh hr ht hp in
/-- Verify the local composition formulas without requiring equality of any
submitted series outside the window. -/
theorem entries (j : Index X) : Entries X (P := P) c j := by
  have eg (i) : π (g i) = π (seriesNorm X i) := (quotient_eq_iff _ _ _ _).mpr (hg i)
  have eh (i) : π (h i) = π (seriesInverseNorm X i) := (quotient_eq_iff _ _ _ _).mpr (hh i)
  have ep (i k) : π (P i k) = π (forwardSeries X i k) :=
    (quotient_eq_iff _ _ _ _).mpr (hp i k)
  have er (n) (hn : n ≤ 3) : (R n).map π = (L n).map π :=
    funext fun i ↦ funext fun k ↦ (quotient_eq_iff _ _ _ _).mpr (hr n hn i k)
  have edge (p q : ℕ) (hd : p + q + 1 ≤ 3) (i k : Index X) :
      (factors c).edge p q i k = (factors (certified_three X)).edge p q i k := by
    simp only [factors, GiventalNovikovEdge.edge, eg, eh]
    exact GiventalMetricEdge.of_agree p q (fun n hn ↦ er n (hn.trans hd)) i k
  constructor
  · intro i
    rw [← PrimitiveCubicMarkedLeg.transported]
    have he (k : Index X) : π (R 3 k i) = π (L 3 k i) :=
      congrFun (congrFun (er 3 le_rfl) k) i
    simp only [mulVec_single_one, col_apply, factors, GiventalNovikovEdge.inverseLeg,
      ep, eg, eh, he]
  · intro i
    rw [← PrimitiveCubicLoop.translation_eq, ← mk_representative]
    exact (quotient_eq_iff _ _ _ _).mpr fun b hb ↦
      (ht 4 le_rfl i b hb).trans (translation_four X i b hb)
  · intro i k
    exact (edge 2 0 le_rfl i k).trans (PrimitiveCubicPacketEdge.axis X i k)
  · intro i k
    exact (edge 1 1 le_rfl i k).trans (PrimitiveCubicPacketEdge.mixed X i k)
  · intro i k
    exact (edge 0 2 le_rfl i k).trans (PrimitiveCubicPacketEdge.reverse_axis X i k)

end AxiomaticGW.GKM.PrimitiveCubicImported
