/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoci
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedProjector
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedReduction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedScalar

/-! # Comparing the one-marked genus-two fundamental classes at 2E

Compute the degree-zero projection of the stabilized fixed sum and the
semisimple packet independently. On the four-dimensional moduli space this
gives a class identity after any cotangent test of order at least four.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedComparison

open EquivariantCoefficients
open HirzebruchTwoWindow (graphConstant double_mem TwoFlagLaws)
open HirzebruchTwoMarkedLoci (fromRows scalar_fromRows)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image)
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
    (Z : StrataRealization C 2 (Fin 1))
    (hf : Z.map (StrataModule.basis (TautologicalStratum.fundamental 2 (Fin 1) st)) = 1)

local notation "pr₀" => EvenGradedAlgebra.projZeroAlgHom (C.H 2 (Fin 1))
local notation "test" => P.monomial 2 (Fin 1) st
local notation "packet" => frame.flatTensor jet β double_mem 2 Z

/-- The complete geometric fixed-locus expression in the support order.
Its identification with the virtual pushforward is a geometric input. -/
def fan (a : V) : C.H 2 (Fin 1) :=
  fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F
    (fun r i ↦ graphConstant r (incidence r i))
    (fun r i ↦ SurfaceFrames.OneBlowup.request.restrictions (image r i)) a

include hamp hins in
/-- Archive coefficients recover the geometric expression before projection. -/
theorem rows_eq (a : V) :
    fromRows G.elliptic.forget P G.elliptic.sep G.elliptic.irr F amp ins a = fan G a := by
  simp only [fan, fromRows, hamp, hins]

private theorem mul_projected (v : C.H 2 (Fin 1)) (r : ℕ) (hr : 4 ≤ r) :
    v * test (fun _ ↦ r) = (pr₀ v : C.H 2 (Fin 1)) * test (fun _ ↦ r) := by
  have hd : test (fun _ ↦ r) ∈ (C.H 2 (Fin 1)).degree r := by
    simpa only [Fin.sum_univ_one] using P.monomial_degree 2 (Fin 1) st (fun _ ↦ r)
  induction v using DirectSum.Decomposition.inductionOn (C.H 2 (Fin 1)).degree with
  | zero => rw [map_zero]; rfl
  | add v z hv hz => rw [add_mul, hv, hz, map_add]; exact (add_mul _ _ _).symm
  | @homogeneous d v =>
    by_cases hd₀ : d = 0
    · subst d
      have hp : (pr₀ v : C.H 2 (Fin 1)) = v := DirectSum.decompose_of_mem_same _ v.property
      rw [hp]
    · have hp : pr₀ v = 0 := Subtype.ext (DirectSum.decompose_of_mem_ne _ v.property hd₀)
      rw [hp, show ((0 : (C.H 2 (Fin 1)).degree 0) : C.H 2 (Fin 1)) = 0 from rfl, zero_mul]
      exact C.eq_zero_of_dimension_lt 2 _ st (d+r) _ (SetLike.mul_mem_graded v.property hd)
        (by change 4 < d+r; omega)

/-- The thirty-term formula in the geometric frame, including both
transverse characters and the section terms in the two-flag push. -/
theorem scalar_fan (a : V) :
    D.scalar 2 _ st (fan G a) = -a 0 - 3 * (x + y) * a 2 :=
  scalar_fromRows _ _ _ _ F D (TwoFlagLaws.ofGeometry G.elliptic.curves) G.dilaton
    (HirzebruchTwoMarkedProjector.scalar_vertex G.single D) _ _
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) a

include D he hf

/-- Equality in degree-zero cohomology for any insertion, prior to integration. -/
theorem projected (a : V) :
    pr₀ (fan G a) = pr₀ (packet (fun _ ↦ a)) := by
  apply (D.degreeZeroEquiv 2 _ st).injective
  exact (scalar_fan G D a).trans
    (HirzebruchTwoMarkedScalar.scalar_of_entries jet frame Z D hf he a).symm

/-- A test of codimension at least four only sees the fundamental component. -/
theorem tested (a : V) (r : ℕ) (hr : 4 ≤ r) :
    fan G a * test (fun _ ↦ r) = packet (fun _ ↦ a) * test (fun _ ↦ r) := by
  rw [mul_projected _ r hr, projected G D frame jet he Z hf,
    ← mul_projected _ r hr]

omit hf in
/-- Insert the packet into the rational-tail reduction. The geometric
assumption identifies the virtual class with the fixed-locus formula,
independently of the moving-frame packet. The final primary stays visible. -/
theorem assembled_eq
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (a : V) (r : ℕ) (hr : 4 ≤ r)
    (hvl : F.omega 2 _ st β (fun _ ↦ a) = fan G a) :
    HirzebruchTwoMarkedTails.assembled P F r a (F.omega 2 _ st β (fun _ ↦ a)) =
      HirzebruchTwoMarkedReduction.reduced P I F G A r a
        (frame.flatTensor jet β double_mem 2 (A 2 (Fin 1)) (fun _ ↦ a)) +
      HirzebruchTwoMarkedTails.transfer F (r-1) a := by
  rw [HirzebruchTwoMarkedReduction.class_eq P I F G A L detect hA hlocal r (by omega),
    hvl, HirzebruchTwoMarkedReduction.reduced, HirzebruchTwoMarkedReduction.reduced,
    tested G D frame jet he (A 2 (Fin 1)) (L.one _ _ st) a r hr]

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

include hamp hins in
omit hf in
/-- A verified packet and an independently bound fixed sum lead to the
same labelled ordinary query under virtual localization and regular base change.
Only the complete integral is specialized. -/
theorem checked_of_wdvv
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) st ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (PrimitiveNovikovWindow.direction X (0 : Fin 1)) (Pi.single i 1) ∈
        (C.H 2 (Fin 1)).degree 4)
    (Dq : SurfaceTheoryIdentification X Ω)
    (base : LowerRegular P I F G.single.L Ω)
    (K : RationalTailIntersection W Tst G.single.psi)
    (r : ℕ) (hr : 4 ≤ r) (j : Fin 4)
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
  obtain ⟨q, hq, hs⟩ := HirzebruchTwoMarkedTails.checked_of_wdvv P I F G.single.L K base r j main
    Dq laws H hpair Zq Fsep N J hWsource hboundary pW hpW hline hEzero hWoutput
  refine ⟨q, hq, ?_⟩
  have hh := PrimitiveEllipticAllPowers.specialize_sub hs
    (HirzebruchTwoMarkedReduction.final_order P I F G Dq base (r-1) j)
  rw [assembled_eq G D frame jet he A L detect hA hlocal _ r hr
    (hvl.trans (rows_eq G amp ins hamp hins _)), map_add, add_sub_cancel_right, sub_zero] at hh
  exact hh

end AxiomaticGW.GKM.HirzebruchTwoMarkedComparison
