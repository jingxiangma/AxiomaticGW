/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedQuadratic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedFanCubic
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetCubic

/-! # Reduction of the full marked 2E comparison to finite scalar checks

The cubic check concerns 49 ordered coefficients on each of the four
flat basis states. All geometric reductions precede integration. The
last tail of a positive cotangent power survives at class level.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedCubic

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant double_mem)
open HirzebruchTwoMarkedLoci (fromRows)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedComparison (fan rows_eq projected)
open HirzebruchTwoMarkedDegree (part)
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
    (he : ∀ j, HirzebruchTwoMarkedScalar.entry B h j = ![-1, 0, -3 * (x + y), 0] j)
    (hd : ∀ i, HirzebruchTwoMarkedElliptic.Disjoint F i)
    (hl : ∀ j d, entry B h R T j d = HirzebruchTwoMarkedWeights.weights (Pi.single j 1) d)
    (hq : ∀ j d, HirzebruchTwoMarkedJetQuadratic.entry B h R T j d =
      HirzebruchTwoMarkedQuadraticWeights.weights (Pi.single j 1) d)
    (hc : ∀ j d, HirzebruchTwoMarkedJetCubic.entry B g h R T j d = weights (Pi.single j 1) d)
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "test" => P.monomial 2 (Fin 1) st
local notation "packet" => frame.flatTensor jet β double_mem 2 (A 2 (Fin 1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
-- Normalize the four basis contributions in all forty-nine rational expressions.
private theorem expand (a : V) (d : Fin 49) :
    weights a d = ∑ i : Fin 4, a i * weights (Pi.single i 1) d := by
  fin_cases d <;> simp +decide [weights, Fin.sum_univ_four, Pi.single_apply] <;> ring

include hd hc L hA

/-- Equality of codimension-three classes for every flat insertion, before a cotangent test. -/
theorem cubic (a : V) : part 3 (fan G a) = part 3 (packet (fun _ ↦ a)) := by
  let J := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm (packet)
  have hp : packet (fun _ ↦ a) = ∑ i : Fin 4, a i • packet (fun _ ↦ Pi.single i 1) := by
    change J a = ∑ i : Fin 4, a i • J (Pi.single i 1)
    simp only [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one, ← map_sum,
      Finset.univ_sum_single]
  rw [HirzebruchTwoMarkedFanCubic.cubic a G hd L hA, hp, map_sum]
  simp only [map_smul, HirzebruchTwoMarkedJetCubic.cubic frame jet L, hc,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [expand a, Finset.sum_smul]

include D he hl hq

/-- The four components agree on every flat insertion when the corresponding
entries of the submitted jet pass the finite coefficient tests. -/
theorem through_three (a : V) (n : ℕ) (hn : n ≤ 3) :
    part n (fan G a) = part n (packet (fun _ ↦ a)) := by
  rcases lt_or_eq_of_le hn with hn | rfl
  · exact HirzebruchTwoMarkedQuadratic.through_two G D frame jet he hd hl hq L hA a n (by omega)
  · exact cubic G frame jet hd hc L hA a

/-- All terms omitted from the comparison lie above the dimension after this test. -/
theorem tested (a : V) (r : ℕ) (hr : 0 < r) :
    fan G a * test (fun _ ↦ r) = packet (fun _ ↦ a) * test (fun _ ↦ r) :=
  HirzebruchTwoMarkedTest.mul_psi P (through_three G D frame jet he hd hl hq hc L hA a) r (by omega)

omit hc in
/-- For a single labelled request only the columns of that insertion need
to be checked. In particular the two zero restrictions are independent
of the unit and exceptional coordinates. -/
theorem through_three_basis (j : Fin 4)
    (hj : ∀ d, HirzebruchTwoMarkedJetCubic.entry B g h R T j d = weights (Pi.single j 1) d)
    (n : ℕ) (hn : n ≤ 3) :
    part n (fan G (Pi.single j 1)) = part n (packet (fun _ ↦ Pi.single j 1)) := by
  rcases lt_or_eq_of_le hn with hn | rfl
  · exact HirzebruchTwoMarkedQuadratic.through_two G D frame jet he hd hl hq L hA _ n (by omega)
  · rw [HirzebruchTwoMarkedFanCubic.cubic _ G hd L hA,
      HirzebruchTwoMarkedJetCubic.cubic frame jet L]
    simp only [hj]

omit hc in
/-- A positive cotangent power kills the remaining top component. -/
theorem tested_basis (j : Fin 4)
    (hj : ∀ d, HirzebruchTwoMarkedJetCubic.entry B g h R T j d = weights (Pi.single j 1) d)
    (r : ℕ) (hr : 0 < r) :
    fan G (Pi.single j 1) * test (fun _ ↦ r) =
      packet (fun _ ↦ Pi.single j 1) * test (fun _ ↦ r) :=
  HirzebruchTwoMarkedTest.mul_psi P
    (through_three_basis G D frame jet he hd hl hq L hA j hj) r (by omega)

/-- Insert the packet into the rational-tail reduction. The geometric
assumption identifies the virtual class with the fixed-locus formula,
independently of the moving-frame packet. The final primary stays visible. -/
theorem assembled_eq
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (a : V) (r : ℕ) (hr : 0 < r)
    (hvl : F.omega 2 _ st β (fun _ ↦ a) = fan G a) :
    HirzebruchTwoMarkedTails.assembled P F r a (F.omega 2 _ st β (fun _ ↦ a)) =
      HirzebruchTwoMarkedReduction.reduced P I F G A r a
        (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ a)) +
      HirzebruchTwoMarkedTails.transfer F (r-1) a := by
  rw [HirzebruchTwoMarkedReduction.class_eq P I F G A L detect hA hlocal r hr,
    hvl, HirzebruchTwoMarkedReduction.reduced, HirzebruchTwoMarkedReduction.reduced,
    tested G D frame jet he hd hl hq hc L hA a r hr]

open SmallQuantumGeneratorComparison (state)
open HirzebruchTwoMarkedTails (LowerRegular assembled)
open HirzebruchTwoMarkedReduction (reduced)
open GenusTwoClassSpecialization (Regular)

variable {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {Tst : StableMapStabilization W}

local notation "trace" => I.integrate 2 (Fin 1) st
local notation "ω" => F.omega 2 (Fin 1) st
local notation "ωQ" => Ω.omega 2 (Fin 1) st

omit hc in
include hamp hins in
/-- A verified packet and an independently bound fixed sum lead to the
same labelled ordinary query under virtual localization and regular base change.
Only the complete integral is specialized. -/
theorem checked_of_wdvv (j : Fin 4)
    (hj : ∀ d, HirzebruchTwoMarkedJetCubic.entry B g h R T j d = weights (Pi.single j 1) d)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (Dq : SurfaceTheoryIdentification X Ω)
    (base : LowerRegular P I F G.single.L Ω)
    (K : RationalTailIntersection W Tst G.single.psi)
    (r : ℕ) (hr : 0 < r)
    (hvl : ω β (fun _ ↦ Pi.single j 1) =
      fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F amp ins (Pi.single j 1))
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
      Specializes (trace (reduced P I F G A r (Pi.single j 1)
        (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1)))) q := by
  obtain ⟨q, hquery, _, hs⟩ := HirzebruchTwoMarkedReduction.checked_of_wdvv P I F G Dq base
    A L detect hA hlocal K r hr j main laws H hpair Zq Fsep N J hWsource
    hboundary pW hpW hline hEzero hWoutput
  refine ⟨q, hquery, ?_⟩
  unfold reduced at hs ⊢
  rw [hvl, rows_eq G amp ins hamp hins, tested_basis G D frame jet he hd hl hq L hA j hj r hr] at hs
  exact hs

end AxiomaticGW.GKM.HirzebruchTwoMarkedCubic
