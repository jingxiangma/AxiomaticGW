/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTails

/-! # Reducing the lower-degree contributions of the exceptional double

The final order contributes a genuine primary class. Its integral has
ordinary limit zero by two different arguments, the constant-map Hodge
calculation and the virtual dimension at the primitive exceptional curve.
At every earlier order a positive cotangent factor allows the primitive
class comparison through codimension three.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedReduction

open EquivariantCoefficients HirzebruchTwoWindow Matrix
open HirzebruchTwoMarkedTails (assembled LowerRegular)
open PrimitivePacketTails (coordinates)
open SmallQuantumGeneratorComparison (state)
open GenusTwoClassSpecialization (Regular)
open GenusTwoLocalizationClass (stable)
open PrimitiveNovikovWindow (curve direction curve_mem frame certified_three)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "st" => stable 1
local notation "dir" => (0 : Fin 1)
local notation "V" => Fin 4 → Coefficient
local notation "w" => fun i ↦ SurfaceBasisLabel.value (state X i)

variable {C : StableCurveCohomology Coefficient}
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)
    (G : PrimitiveCubicRealization.Geometry X F P I)
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve
      (X).effective G.single.curves}
    (Dq : SurfaceTheoryIdentification X Ω)
    (base : LowerRegular P I F G.single.L Ω)

local notation "test" => P.monomial 2 (Fin 1) st
local notation "trace" => I.integrate 2 (Fin 1) st
local notation "ω" => F.omega 2 (Fin 1) st
local notation "ωQ" => Ω.omega 2 (Fin 1) st
local notation "traceQ" => G.single.integration.integrate 2 (Fin 1) st
local notation "transferAt" => HirzebruchTwoMarkedTails.transfer F

include Dq in
/-- On the ordinary surface the virtual dimension at E is three, whereas
a single primary insertion has codimension at most two. -/
theorem exceptional_primary (v : SurfaceCohomology (X).blowups) :
    traceQ (ωQ ε (fun _ ↦ v)) = 0 := by
  let A := (MultilinearMap.ofSubsingleton ℚ _ _ (0 : Fin 1)).symm (ωQ ε)
  let B := (traceQ).comp (A.comp (coordinates X).symm.toLinearMap)
  have zero : B = 0 := by
    apply (Pi.basisFun ℚ (Fin 4)).ext
    intro i
    simp only [Pi.basisFun_apply, B, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.zero_apply]
    rw [PrimitivePacketTails.coordinates_symm_single X i]
    have hd := Ω.ancestorInvariant_eq_zero_of_virtual_dimension_ne G.single.psi
      G.single.integration 2 (Fin 1) st ε (fun _ ↦ 0)
      (fun _ ↦ (state X i).codimension) (fun _ ↦ w i)
      (by intro s; rw [Dq.degree_eq]; exact (state X i).value_mem_degree)
      (by
        rw [Fin.sum_univ_one, Fin.sum_univ_one, Dq.dimension_eq, Dq.c1Degree_eq]
        fin_cases i <;> decide +kernel)
    rw [GromovWittenTheory.ancestorInvariant_apply, PsiClasses.monomial_zero, mul_one] at hd
    exact hd
  have h := DFunLike.congr_fun zero (coordinates X v)
  simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply] at h
  exact h

include Dq base in
/-- The final untested column has zero ordinary integral. It is retained
in all class comparisons. Only the complete raised column is specialized. -/
theorem final_order (k : ℕ) (j : Fin 4) :
    Specializes (trace (transferAt k (Pi.single j 1))) 0 := by
  let v := (coordinates X).symm (fun i ↦
    SurfaceDescendant.reconstructedCalibrationMatrix X (k+1) ε (state X i) (state X j))
  have h := PrimitiveCubicTailBaseChange.of_basis X ε G.single.L F Ω
    (base ε (.inr rfl)) (allCalibration (k+1) ε (Pi.single j 1)) v (by
      intro i
      rw [show coordinates X v = _ from LinearEquiv.apply_symm_apply (coordinates X) _]
      exact allCalibration_specializes (k+1) (Nat.succ_pos k) ε exceptional_mem (by decide) i j)
  have lim := h.primary
  rw [exceptional_primary P I F G Dq] at lim
  rw [HirzebruchTwoMarkedTails.transfer, map_add, G.single.degreeZero,
    GenusTwoPrimitiveFirst.primary_zero X P I G.single.Z G.single.hZ G.single.L, zero_add]
  exact lim

variable (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))
    (hlocal : ∀ i : Fin 4, F.omega 2 (Fin 1) (stable 1) ![1, 0] (fun _ ↦ Pi.single i 1) -
      G.localized (direction X dir) (Pi.single i 1) ∈ (C.H 2 (Fin 1)).degree 4)

/-- Extend the primitive packet in its submitted flat basis to a moving
attaching state. The generator of the primitive window is the full class E. -/
def primitive (v : V) : C.H 2 (Fin 1) :=
  ∑ i : Fin 4, v i • (frame X).surfaceClass (certified_three X) (curve X dir)
    (curve_mem X dir) 2 (A 2 (Fin 1)) (fun _ ↦ Pi.single i 1)

include L detect hA hlocal in
/-- All four primitive comparisons are made before taking the trace.
A positive cotangent power kills the remaining top component. -/
theorem primitive_test (v : V) (n : ℕ) (hn : 0 < n) :
    ω ε (fun _ ↦ v) * test (fun _ ↦ n) = primitive A v * test (fun _ ↦ n) := by
  let E := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm (ω ε)
  have expand : ω ε (fun _ ↦ v) =
      ∑ i : Fin 4, v i • ω ε (fun _ ↦ Pi.single i 1) := by
    change E v = ∑ i : Fin 4, v i • E (Pi.single i 1)
    simp only [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one, ← map_sum,
      Finset.univ_sum_single]
  rw [expand, primitive, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, smul_mul_assoc]
  apply congrArg (v i • ·)
  have hc : curve X dir = ε := by decide +kernel
  have loc := hlocal i
  rw [← hc] at loc
  have diff := PrimitiveCubicClassClosure.virtual_class X dir i F P I G A L detect
    (MarkedProjectorComparison.through_three G L hA) loc
  have hd : test (fun _ ↦ n) ∈ (C.H 2 (Fin 1)).degree n := by
    simpa only [Fin.sum_univ_one] using P.monomial_degree 2 (Fin 1) st (fun _ ↦ n)
  rw [← hc, ← sub_eq_zero, ← sub_mul]
  exact C.eq_zero_of_dimension_lt 2 _ st _ _ (SetLike.mul_mem_graded diff hd)
    (by change 4 < 4+n; omega)

/-- The only undetermined positive pushforward here is the main class
at 2E. Every retained tail uses the constant-map graph or the primitive
packet. The omitted final coefficient must be restored for class equality. -/
def reduced (r : ℕ) (a : V) (z : C.H 2 (Fin 1)) : C.H 2 (Fin 1) :=
  z * test (fun _ ↦ r) +
    ∑ k ∈ Finset.Ico (r-5) (r-1),
      (G.single.L.lift (GenusTwoClassicalComparison.graph G.single.Z.map X
        ((EquivariantCalibrationReplay.request X).restrictions *ᵥ allCalibration (k+1) β a)) +
      primitive A (allCalibration (k+1) ε a)) * test (fun _ ↦ r-1-k)

include L detect hA hlocal in
/-- Compare the whole class, keeping the primary correction at the end.
The main input is arbitrary on both sides. -/
theorem class_eq (r : ℕ) (hr : 0 < r) (a : V) (z : C.H 2 (Fin 1)) :
    assembled P F r a z = reduced P I F G A r a z + transferAt (r-1) a := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [assembled, HirzebruchTwoMarkedTails.combine, reduced,
    Finset.sum_Ico_succ_top (by omega), Nat.succ_sub_one, Nat.sub_self,
    PsiClasses.monomial_zero, mul_one, ← add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  have hks := (Finset.mem_Ico.mp hk).2
  rw [HirzebruchTwoMarkedTails.transfer, G.single.degreeZero, add_mul, add_mul,
    primitive_test P I F G A L detect hA hlocal _ _ (by omega)]

include L detect hA hlocal Dq base in
/-- Only at the ordinary limit of the integral may the final column be
dropped. This reduction is independent of the 2E localization calculation. -/
theorem reduce_specializes (r : ℕ) (hr : 0 < r) (j : Fin 4) (z : C.H 2 (Fin 1)) {q : ℚ}
    (hs : Specializes (trace (assembled P F r (Pi.single j 1) z)) q) :
    Specializes (trace (reduced P I F G A r (Pi.single j 1) z)) q := by
  have h := PrimitiveEllipticAllPowers.specialize_sub hs (final_order P I F G Dq base (r-1) j)
  rw [class_eq P I F G A L detect hA hlocal r hr, map_add, add_sub_cancel_right, sub_zero] at h
  exact h

variable {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M G.single.integration}
    {W : StableMapIntersection U} {T : StableMapStabilization W}
    (K : RationalTailIntersection W T G.single.psi)

include L detect hA hlocal Dq base K in
/-- Both the complete virtual expression and its reduced integral give
the same checked ordinary request. Only the actual 2E pushforward remains
in the reduced expression alongside the tangent and primitive packets. -/
theorem checked_of_wdvv (r : ℕ) (hr : 0 < r) (j : Fin 4)
    (main : Regular G.single.L (ω β (fun _ ↦ Pi.single j 1)) (ωQ β (fun _ ↦ w j)))
    (laws : DescendantStringDilatonLaws M G.single.integration)
    {Fdiv : ForgetfulPushforward G.single.curves G.single.integration}
    {Adiv : GWDivisorAxiom Ω Fdiv}
    {Ldiv : DescendantDivisorLaw M G.single.integration Adiv}
    (H : FullDescendantDivisorLaw U Ldiv) (hpair : Dq.DivisorPairingCompatible Adiv)
    (Z : ∀ g S, [Fintype S] → StrataRealization G.single.curves g S)
    (Fsep : SeparatingPushforward G.single.curves G.single.integration)
    (N : NonseparatingPushforward G.single.curves G.single.integration)
    (J : GluingForgetfulCompatibility Fsep N)
    (hWsource : ∀ i, (WDVV.expression i).Compatible Z Fsep N)
    (hboundary : WDVV.BoundaryClassesEqual Fsep)
    (pW : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hpW : WDVV.AcceptsExchange pW)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hEzero : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (hWoutput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Z Fsep N) :
    ∃ q, SurfaceQuery.checkedEval U (⟨2, β, [⟨state X j, r⟩]⟩ : SurfaceQuery X) = some q ∧
      Specializes (trace (assembled P F r (Pi.single j 1) (ω β (fun _ ↦ Pi.single j 1)))) q ∧
      Specializes (trace (reduced P I F G A r (Pi.single j 1)
        (ω β (fun _ ↦ Pi.single j 1)))) q := by
  obtain ⟨q, hq, hs⟩ := HirzebruchTwoMarkedTails.checked_of_wdvv P I F G.single.L K base r j main
    Dq laws H hpair Z Fsep N J hWsource hboundary pW hpW hline hEzero hWoutput
  exact ⟨q, hq, hs, reduce_specializes P I F G Dq base A L detect hA hlocal r hr j _ hs⟩

end AxiomaticGW.GKM.HirzebruchTwoMarkedReduction
