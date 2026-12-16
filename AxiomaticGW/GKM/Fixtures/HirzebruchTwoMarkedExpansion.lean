/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedEllipticFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTrees

/-! # Tautological fixed-locus expansion for the marked exceptional double

At a genus-two vertex use the classical projector and the strata left
by the smoothing flags. At an elliptic vertex the two tangent characters
give a linear Hodge twist, including when three flags or marks survive.
These calculations precede any identification with a virtual pushforward.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedExpansion

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary)
open HirzebruchTwoMarkedBoundary (glue)
open LoopSeparatingGysin (markedStable unmarkedStable loopStable)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "V" => Fin 4 → Coefficient
local notation "R" => EquivariantCalibrationReplay.request SurfaceTarget.hirzebruchOne

variable {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (P : PsiClasses C)
    (U : ForgetfulPushforward C I)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)

/-- The classical Hodge twist at a fixed elliptic component. -/
def twist {A : Type} [Fintype A] (i : Fin 4) (s : StableArity 1 A) : C.H 1 A :=
  1 - ((R).tangentSum i / (R).euler i) • ellipticBoundary N s

/-- Elliptic splittings and loops. The two chains with an empty rational
leaf use the section and κ contributions at the elliptic center. -/
def boundary (r : Bool) : Fin 8 → C.H 2 (Fin 1) :=
  glue P S N (fun {_} _ ↦ twist N)
    (fun {_} _ s i w ↦ twist N i s * HirzebruchTwoMarkedEllipticFlags.series U P s w) r

variable {P} {F : CurveClassCohFT Coefficient V (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)

include hd in
/-- This equality keeps all degrees and includes the two parallel-edge loci. -/
theorem boundary_eq (r : Bool) :
    HirzebruchTwoMarkedBoundary.stabilized G.elliptic.forget P G.elliptic.sep
      G.elliptic.irr F r =
      boundary P G.elliptic.forget G.elliptic.sep G.elliptic.irr r := by
  have hv (i : Fin 4) {A : Type} [Fintype A] (s : StableArity 1 A) (hc : Fintype.card A ≤ 3) :=
    HirzebruchTwoMarkedElliptic.projector G.elliptic G.unit_eq i (hd i) s hc
  have hl (i : Fin 4) {A : Type} [Fintype A] (s : StableArity 1 (Option A))
      (hc : Fintype.card A ≤ 1) :=
    HirzebruchTwoMarkedEllipticFlags.forgetLeaf_eq G.elliptic G.unit_eq i (hd i) s hc
  simp only [HirzebruchTwoMarkedBoundary.stabilized, boundary, glue, twist,
    fun i ↦ hv i markedStable (by decide),
    fun i ↦ hv i unmarkedStable (by decide),
    fun i ↦ hv i loopStable (by decide),
    fun i ↦ hv i GenusOnePsi.stableArity (by decide),
    fun i ↦ hl i markedStable (by decide),
    fun i ↦ hl i unmarkedStable (by decide)]

variable (P)
    (amp : Bool → Fin 15 → Coefficient) (ins : Bool → Fin 15 → Fin 4 → Coefficient)

/-- The same thirty graph coefficients, now acting only on stable-curve
classes. No value of a surface CohFT is used in this expression. -/
def expanded (Z : StrataRealization C 2 (Fin 1)) (a : V) : C.H 2 (Fin 1) :=
  ∑ r : Bool, ∑ i : Fin 15, (amp r i * ∑ j, ins r i j * a j) •
    Fin.addCases (m := 7) (n := 8) (HirzebruchTwoMarkedTrees.trees U P Z r)
      (boundary P U S N r) i

variable {P} {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "rows" => HirzebruchTwoMarkedLoci.fromRows G.elliptic.forget P
  G.elliptic.sep G.elliptic.irr F amp ins
local notation "expr" => expanded P G.elliptic.forget G.elliptic.sep G.elliptic.irr
  amp ins (A 2 (Fin 1))
local notation "st" => GenusTwoLocalizationClass.stable 1

include hd L hA

/-- Separate the class calculation from the moving weights. This applies
in particular to the literal coefficients and insertions of the archive. -/
theorem through_three (a : V) :
    rows a - expr a ∈ (C.H 2 (Fin 1)).degree 4 := by
  rw [HirzebruchTwoMarkedLoci.fromRows, expanded, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← smul_sub, HirzebruchTwoMarkedLoci.stabilized, boundary_eq G hd]
  apply Submodule.smul_mem
  refine Fin.addCases (m := 7) (n := 8) (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [Fin.addCases_left, Fin.addCases_left]
    exact HirzebruchTwoMarkedTrees.through_three G L hA r k
  · rw [Fin.addCases_right, Fin.addCases_right, sub_self]
    exact Submodule.zero_mem _

/-- A positive cotangent power eliminates the sole remaining degree in
the expansion of the fixed sum, before integration. -/
theorem mul_psi (a : V) (r : ℕ) (hr : 0 < r) :
    rows a * P.monomial 2 _ st (fun _ ↦ r) = expr a * P.monomial 2 _ st (fun _ ↦ r) := by
  have hdg : P.monomial 2 _ st (fun _ ↦ r) ∈ (C.H 2 (Fin 1)).degree r := by
    simpa only [Fin.sum_univ_one] using P.monomial_degree 2 (Fin 1) st (fun _ ↦ r)
  rw [← sub_eq_zero, ← sub_mul]
  exact C.eq_zero_of_dimension_lt 2 _ st (4 + r) _
    (SetLike.mul_mem_graded (through_three G hd amp ins L hA a) hdg)
    (by change 4 < 4 + r; omega)

local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ω" => F.omega 2 (Fin 1) st
local notation "trace" => I.integrate 2 (Fin 1) st

variable (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hlocal : ∀ i : Fin 4,
      F.omega 2 (Fin 1) (GenusTwoLocalizationClass.stable 1) ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)

include detect hlocal

/-- Combine localization at the double class with the two lower-curve
calculations. At every positive power the last primary term is still
present in the class. This theorem uses no loop solution at the double. -/
theorem assembled_eq (a : V) (r : ℕ) (hr : 0 < r)
    (hvl : ω β (fun _ ↦ a) = rows a) :
    HirzebruchTwoMarkedTails.assembled P F r a (ω β (fun _ ↦ a)) =
      HirzebruchTwoMarkedReduction.reduced P I F G A r a (expr a) +
      HirzebruchTwoMarkedTails.transfer F (r-1) a := by
  rw [HirzebruchTwoMarkedReduction.class_eq P I F G A L detect hA hlocal r hr, hvl,
    HirzebruchTwoMarkedReduction.reduced, HirzebruchTwoMarkedReduction.reduced,
    mul_psi G hd amp ins L hA a r hr]

/-- Apply the ordinary comparison of the full virtual expression to the
expanded fixed sum. Specialization takes place after the two orientations
and both positive-tail splittings have been added. -/
theorem specializes
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    (Dq : SurfaceTheoryIdentification X Ω)
    (base : HirzebruchTwoMarkedTails.LowerRegular P I F G.single.L Ω)
    (j : Fin 4) (r : ℕ) (hr : 0 < r)
    (hvl : ω β (fun _ ↦ Pi.single j 1) = rows (Pi.single j 1)) {q : ℚ}
    (hs : EquivariantCoefficients.Specializes (trace
      (HirzebruchTwoMarkedTails.assembled P F r (Pi.single j 1)
        (ω β (fun _ ↦ Pi.single j 1)))) q) :
    EquivariantCoefficients.Specializes (trace (HirzebruchTwoMarkedReduction.reduced
      P I F G A r (Pi.single j 1) (expr (Pi.single j 1)))) q := by
  have h := PrimitiveEllipticAllPowers.specialize_sub hs
    (HirzebruchTwoMarkedReduction.final_order P I F G Dq base (r-1) j)
  rw [assembled_eq G hd amp ins L hA detect hlocal _ r hr hvl,
    map_add, add_sub_cancel_right, sub_zero] at h
  exact h

end AxiomaticGW.GKM.HirzebruchTwoMarkedExpansion
