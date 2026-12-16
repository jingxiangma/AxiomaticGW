/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundaryHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetHigher

/-! # The two remaining components of the marked comparison at 2E

On the fixed-locus side distribute codimension over the elliptic flags
and the classical projector. On the packet side use the finite lists
of quadratic and cubic graphs. The identities below compute the two
differences. Vanishing of these differences remains a separate question.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedHigher

open EquivariantCoefficients (Coefficient)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedLoci (stabilized fromRows)
open HirzebruchTwoMarkedDoubleCover (near)
open HirzebruchTwoMarkedTrees (layer)
open HirzebruchTwoMarkedBoundaryHigher (layers)
open HirzebruchTwoWindow (double_mem wallWeight transverse)
open MarkedProjectorDegrees (homogeneous)
open StrataModule (basis)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "V" => Fin 4 → Coefficient
local notation "D" => SurfaceTarget.effective X
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (P : PsiClasses C) (U : ForgetfulPushforward C I)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (Z : StrataRealization C 2 (Fin 1))
    (amp : Bool → Fin 15 → Coefficient) (ins : Bool → Fin 15 → V)

/-- The degree `n+1` expression in the order of the original archive. -/
def fixedLayer (a : V) (n : ℕ) : C.H 2 (Fin 1) :=
  ∑ r : Bool, ∑ i : Fin 15, (amp r i * ∑ j, ins r i j * a j) •
    Fin.addCases (m := 7) (n := 8)
      (fun k ↦ ((wallWeight r : Coefficient) * transverse r)⁻¹ •
        ∑ m ∈ Finset.range (n+2), layer U P r k m * homogeneous X (near r) Z (n+1-m))
      (layers P U S N r n) i

variable {P} {F : CurveClassCohFT Coefficient V (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "rows" => fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F amp ins
local notation "loci" => fixedLayer P G.elliptic.forget G.elliptic.sep G.elliptic.irr
  (A 2 (Fin 1)) amp ins

include hd L hA

/-- Projection of the complete sum, without a virtual localization assumption. -/
theorem fixed_projection (a : V) (n : ℕ) (hn : n ≤ 2) :
    part (n+1) (rows a) = loci a n := by
  simp only [fromRows, fixedLayer, map_sum, map_smul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Fin.addCases (m := 7) (n := 8) (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [stabilized, Fin.addCases_left, Fin.addCases_left,
      HirzebruchTwoMarkedTreeHigher.convolution G L hA _ _ _ (by omega)]
  · rw [stabilized, Fin.addCases_right, Fin.addCases_right,
      HirzebruchTwoMarkedBoundaryHigher.projection G hd]

variable {g h u : Fin 4 → Series} {B Q η : Mat}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D 2 g B Q η u)
    (jet : GiventalNovikovJet.Certified D 2 3 g h R T)

local notation "packet" => frame.flatTensor jet β double_mem 2 (A 2 (Fin 1))
local notation "weight" => frame.surfaceTermWeight jet β double_mem
local notation "quad" => HodgeBoundarySquareRows.columns
local notation "cube" => GenusTwoClassicalCubicRows.columns

/-- The quadratic difference has seventeen packet columns. -/
theorem quadratic (a : V) :
    part 2 (rows a - packet (fun _ ↦ a)) = loci a 1 -
      ∑ j : Fin 17, weight (quad j) (fun _ i ↦ NovikovSeries.C D (a i)) •
        (A 2 (Fin 1)).map (basis (quad j)) := by
  rw [map_sub, fixed_projection amp ins G hd L hA a 1 (by decide),
    HirzebruchTwoMarkedJetHigher.quadratic]

/-- In the cubic difference only the forty-nine realizable columns are needed. -/
theorem cubic (a : V) :
    part 3 (rows a - packet (fun _ ↦ a)) = loci a 2 -
      ∑ j : Fin 49, weight (cube j) (fun _ i ↦ NovikovSeries.C D (a i)) •
        (A 2 (Fin 1)).map (basis (cube j)) := by
  rw [map_sub, fixed_projection amp ins G hd L hA a 2 le_rfl,
    HirzebruchTwoMarkedJetHigher.cubic frame jet L]

end AxiomaticGW.GKM.HirzebruchTwoMarkedHigher
