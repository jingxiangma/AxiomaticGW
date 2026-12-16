/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLower
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicZero

/-! # A single submitted cubic packet for the marked descendant at 2E

The two lower tensors of the submitted jet replace the classical graph
and the canonical primitive packet. At the final order the virtual
primary and the truncated packet primary can differ as classes. Their
integrals have the same ordinary limit for separate reasons.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSubmitted

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant double_mem)
open HirzebruchTwoMarkedLoci (fromRows)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedComparison (rows_eq)
open HirzebruchTwoMarkedDegree (part)
open HirzebruchTwoMarkedPacket (completed full tail)
open HirzebruchTwoMarkedTails (combine transfer)
open HirzebruchTwoMarkedReduction (reduced)
open HirzebruchTwoMarkedWeights (entry)
open HirzebruchTwoMarkedCubicWeights (weights)
open GenusTwoLocalizationClass (stable)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "st" => stable 1
local notation "V" => Fin 4 → Coefficient
local notation "Series" => NovikovSeries (SurfaceTarget.effective X) Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series

variable {C : StableCurveCohomology Coefficient}
    {P : PsiClasses C} {I : StableCurveIntegration C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)
    (D : ConnectedDegreeZero C)
    (amp : Bool → Fin 15 → Coefficient) (ins : Bool → Fin 15 → Fin 4 → Coefficient)
    (hamp : ∀ r i, amp r i = graphConstant r (incidence r i))
    (hins : ∀ r i j, ins r i j = SurfaceFrames.OneBlowup.request.restrictions (image r i) j)
    {g h u : Fin 4 → Series} {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    {B Q η : Mat}
    (frame : GiventalNovikovFrame.Certified (X).effective 2 g B Q η u)
    (jet : GiventalNovikovJet.Certified (X).effective 2 3 g h R T)
    (lower : HirzebruchTwoMarkedLower.Agrees g B R)
    (he : ∀ j, HirzebruchTwoMarkedScalar.entry B h j = ![-1, 0, -3 * (x + y), 0] j)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    (hl : ∀ j d, entry B h R T j d = HirzebruchTwoMarkedWeights.weights (Pi.single j 1) d)
    (hq : ∀ j d, HirzebruchTwoMarkedJetQuadratic.entry B h R T j d =
      HirzebruchTwoMarkedQuadraticWeights.weights (Pi.single j 1) d)
    (hc : ∀ j d, HirzebruchTwoMarkedJetCubic.entry B g h R T j d = weights (Pi.single j 1) d)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "packet" => frame.flatTensor jet β double_mem 2 (A 2 (Fin 1))

local notation "atMark" => A 2 (Fin 1)
local notation "trace" => I.integrate 2 (Fin 1) st

/-- An untested one-marked cubic tensor has no component in the top
degree four. This says nothing about the omitted virtual primary class. -/
theorem primary_integral (Z : StrataRealization C 2 (Fin 1)) (b : (X).Curve)
    (hb : b ∈ (X).effective.bounded 2) (a : V) :
    trace (frame.flatTensor jet b hb 2 Z (fun _ ↦ a)) = 0 := by
  rw [frame.flatTensor_apply]
  unfold GiventalNovikovFrame.Certified.surfaceClass GiventalNovikovGraphAction.graphClass
    GiventalGraphAction.Factors.graphClass
  rw [map_sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hd := (@TautologicalStratum.mem_boundedStrata (Fin 1) _ (Classical.decEq _) 2 3 x).mp hx
  rw [map_smul, I.integrate_of_degree_ne _ _ _ _ _ (Z.map_basis_degree x)
    (by change x.codimension ≠ 4; omega), smul_zero]

include lower L hA

/-- Restore the genuine final tail as a separate summand. The other terms
of the reduction agree with the submitted rows at zero, E and 2E. -/
theorem completed_eq (a : V) (r : ℕ) (hr : 0 < r) (last : C.H 2 (Fin 1)) :
    completed frame jet (atMark) P a r last =
      reduced P I F G A r a (packet (fun _ ↦ a)) + last := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [completed, combine, reduced, Finset.sum_Ico_succ_top (by omega), if_pos rfl,
    Nat.succ_sub_one, Nat.sub_self, PsiClasses.monomial_zero, mul_one, ← add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hks := (Finset.mem_Ico.mp hk).2
  rw [if_neg (by omega), tail, HirzebruchTwoMarkedLower.exceptional frame jet lower,
    HirzebruchTwoMarkedLower.zero frame jet lower, PrimitiveCubicZero.zero_eq X P I F G A L hA,
    GiventalNovikovFrame.Certified.flatTensor_apply]

/-- The integrated cubic packet uses the original entries at all three
degrees. Its last tail vanishes under the trace by the order bound. -/
theorem integral (a : V) (r : ℕ) (hr : 0 < r) :
    trace (full frame jet (atMark) P a r) =
      trace (reduced P I F G A r a (packet (fun _ ↦ a))) := by
  have same : full frame jet (atMark) P a r =
      completed frame jet (atMark) P a r (tail frame jet (atMark) a (r-1)) := by
    unfold full completed
    congr 1
    funext k
    split
    · congr 1
      omega
    · rfl
  rw [same, completed_eq G frame jet lower L hA a r hr, map_add, tail, map_add,
    primary_integral, primary_integral, add_zero, add_zero]

include D hamp hins he hd hl hq hc

local notation "ω" => F.omega 2 (Fin 1) st
local notation "loci" => fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F amp ins

omit lower in
/-- Virtual localization is needed only in the four retained degrees.
The fixed-locus side uses the archived cover weights and insertion restrictions. -/
theorem virtual_through_three (a : V)
    (hvl : ∀ n ≤ 3, part n (ω β (fun _ ↦ a)) = part n (loci a))
    (n : ℕ) (hn : n ≤ 3) :
    part n (ω β (fun _ ↦ a)) = part n (packet (fun _ ↦ a)) := by
  rw [hvl n hn, rows_eq G amp ins hamp hins]
  exact HirzebruchTwoMarkedCubic.through_three G D frame jet he hd hl hq hc L hA a n hn

omit lower in
private theorem reduced_eq (a : V) (r : ℕ) (hr : 0 < r)
    (hvl : ∀ n ≤ 3, part n (ω β (fun _ ↦ a)) = part n (loci a)) :
    reduced P I F G A r a (ω β (fun _ ↦ a)) =
      reduced P I F G A r a (packet (fun _ ↦ a)) := by
  unfold reduced
  rw [HirzebruchTwoMarkedTest.mul_psi P
    (virtual_through_three G D amp ins hamp hins frame jet he hd hl hq hc L hA a hvl) r (by omega)]

/-- Before integration the final tail must still use the actual primary.
The other graph tensors use the submitted jet, with attaching states from
`HirzebruchTwoWindow.allCalibration`. -/
theorem assembled_eq
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (a : V) (r : ℕ) (hr : 0 < r)
    (hvl : ∀ n ≤ 3, part n (ω β (fun _ ↦ a)) = part n (loci a)) :
    HirzebruchTwoMarkedTails.assembled P F r a (F.omega 2 _ st β (fun _ ↦ a)) =
      completed frame jet (atMark) P a r (transfer F (r-1) a) := by
  rw [completed_eq G frame jet lower L hA a r hr,
    HirzebruchTwoMarkedReduction.class_eq P I F G A L detect hA hlocal r hr,
    reduced_eq G D amp ins hamp hins frame jet he hd hl hq hc L hA a r hr hvl]

open SmallQuantumGeneratorComparison (state)
open HirzebruchTwoMarkedTails (LowerRegular)
open GenusTwoClassSpecialization (Regular)

variable {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W}

local notation "ωQ" => Ω.omega 2 (Fin 1) st

/-- Specialize the complete submitted expression for a positive descendant.
The primary regularity and virtual localization hypotheses concern the
geometric class. The truncated primary has zero trace by dimension. -/
theorem checked_of_wdvv (j : Fin 4)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (Dq : SurfaceTheoryIdentification X Ω)
    (base : LowerRegular P I F G.single.L Ω)
    (K : RationalTailIntersection W Tst G.single.psi)
    (r : ℕ) (hr : 0 < r)
    (hvl : ∀ n ≤ 3, part n (ω β (fun _ ↦ Pi.single j 1)) = part n (loci (Pi.single j 1)))
    (main : Regular G.single.L (ω β (fun _ ↦ Pi.single j 1))
      (ωQ β (fun _ ↦ SurfaceBasisLabel.value (state X j))))
    (laws : DescendantStringDilatonLaws M G.single.integration)
    {Fdiv : ForgetfulPushforward G.single.curves G.single.integration}
    {Adiv : GWDivisorAxiom Ω Fdiv}
    {Ldiv : DescendantDivisorLaw M G.single.integration Adiv}
    (H : FullDescendantDivisorLaw U Ldiv) (hpair : Dq.DivisorPairingCompatible Adiv)
    (Zq : ∀ g S, [Fintype S] → StrataRealization G.single.curves g S)
    (Fsep : SeparatingPushforward G.single.curves G.single.integration)
    (N : NonseparatingPushforward G.single.curves G.single.integration)
    (J : GluingForgetfulCompatibility Fsep N)
    (hWsource : ∀ i, (WDVV.expression i).Compatible Zq Fsep N)
    (hboundary : WDVV.BoundaryClassesEqual Fsep)
    (pW : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hpW : WDVV.AcceptsExchange pW)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hEzero : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (hWoutput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Zq Fsep N) :
    ∃ q, SurfaceQuery.checkedEval U (⟨2, β, [⟨state X j, r⟩]⟩ : SurfaceQuery X) = some q ∧
      Specializes (trace (full frame jet (atMark) P (Pi.single j 1) r)) q := by
  obtain ⟨q, hquery, _, hs⟩ := HirzebruchTwoMarkedReduction.checked_of_wdvv P I F G Dq base
    A L detect hA hlocal K r hr j main laws H hpair Zq Fsep N J hWsource
    hboundary pW hpW hline hEzero hWoutput
  refine ⟨q, hquery, ?_⟩
  rw [integral G frame jet lower L hA (Pi.single j 1) r hr,
    ← reduced_eq G D amp ins hamp hins frame jet he hd hl hq hc L hA (Pi.single j 1) r hr hvl]
  exact hs

end AxiomaticGW.GKM.HirzebruchTwoMarkedSubmitted
