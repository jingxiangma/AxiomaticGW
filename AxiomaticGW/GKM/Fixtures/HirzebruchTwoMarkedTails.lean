/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllOrdinary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirst
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicPowers
public import AxiomaticGW.GW.Descendants.BoundedOneMarking

/-! # The genus-two marked rational tails at twice the exceptional class

The left degree in each ordered splitting stays on the genus-two component.
The right degree indexes the raised two-point operator. The primary class
of the main component is needed in full at the last order. Neither the
normalized loop nor its cubic precision identifies a virtual pushforward.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTails

open EquivariantCoefficients HirzebruchTwoWindow
open GenusTwoLocalizationClass (stable)
open GenusTwoClassSpecialization (Regular)
open SmallQuantumGeneratorComparison (state)
open SurfaceDescendant (reconstructedCalibrationMatrix reconstructedCalibrationMatrix_eq)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "V" => Fin 4 → Coefficient
local notation "st" => stable 1

variable {C : StableCurveCohomology Coefficient}
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)

local notation "test" => P.monomial 2 (Fin 1) st
local notation "trace" => I.integrate 2 (Fin 1) st
local notation "ω" => F.omega 2 (Fin 1) st

/-- The two possible positive tails at order `k+1`, before the remaining
cotangent test. The interior term has multiplicity one. -/
def transfer (k : ℕ) (a : V) : C.H 2 (Fin 1) :=
  ω 0 (fun _ ↦ allCalibration (k+1) β a) +
    ω ε (fun _ ↦ allCalibration (k+1) ε a)

/-- The order-one double column is zero. The primitive column is raised
with the negative self-intersection of the exceptional divisor. -/
theorem first_transfer (a : V) :
    transfer F 0 a = (-a 2) • ω ε (fun _ ↦ Pi.single 2 1) := by
  rw [transfer, allCalibration_eq 1 (by decide), allCalibration_eq 1 (by decide),
    first_double_tail, first_exceptional_tail]
  let L (b : (X).Curve) := (MultilinearMap.ofSubsingleton Coefficient _ _ (0 : Fin 1)).symm (ω b)
  change L 0 0 + L ε ((-a 2) • Pi.single 2 1) = (-a 2) • L ε (Pi.single 2 1)
  rw [map_zero, zero_add, map_smul]

/-- Assemble a main class and the contributions of the raised columns.
The order of column `k` is `k+1` and its remaining cotangent power is
`r-1-k`. -/
def combine (r : ℕ) (z : C.H 2 (Fin 1)) (terms : ℕ → C.H 2 (Fin 1)) : C.H 2 (Fin 1) :=
  z * test (fun _ ↦ r) +
    ∑ k ∈ Finset.Ico (r - 5) r, terms k * test (fun _ ↦ r-1-k)

/-- A single marked class, with at most five orders of each positive tail.
The main ancestor is an explicit argument so its precision can be audited
separately from the two lower-degree virtual classes. -/
def assembled (r : ℕ) (a : V) (z : C.H 2 (Fin 1)) : C.H 2 (Fin 1) :=
  combine P r z (fun k ↦ transfer F k a)

/-- For the exceptional state the entire correction at power one is the
negative primitive primary. This is a class identity before integration. -/
theorem first_exceptional (z : C.H 2 (Fin 1)) :
    assembled P F 1 (Pi.single 2 1) z =
      z * P.psi 2 _ st 0 - ω ε (fun _ ↦ Pi.single 2 1) := by
  rw [assembled, combine, show Finset.Ico (1-5) 1 = ({0} : Finset ℕ) by decide,
    Finset.sum_singleton, first_transfer, Pi.single_eq_same,
    show 1-1-0 = (0 : ℕ) by decide, PsiClasses.monomial_zero, mul_one,
    neg_one_smul, sub_eq_add_neg, PsiClasses.monomial, Fin.prod_univ_one, pow_one]

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups) (X).Curve (X).effective CQ}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M IQ}
    {G : StableMapIntersection U} {T : StableMapStabilization G}
    (K : RationalTailIntersection G T PQ)

local notation "w" => fun i ↦ SurfaceBasisLabel.value (state X i)
local notation "ωQ" => Ω.omega 2 (Fin 1) st

/-- Regular base change of the complete virtual classes on the two lower
curves. No condition is imposed on the separate localization summands. -/
def LowerRegular (Ω : GromovWittenTheory ℚ (SurfaceCohomology (X).blowups)
    (X).Curve (X).effective CQ) : Prop :=
  ∀ b, b = 0 ∨ b = ε → ∀ i, Regular L (ω b (fun _ ↦ Pi.single i 1))
    (Ω.omega 2 (Fin 1) st b (fun _ ↦ w i))

variable (base : LowerRegular P I F L Ω)
    (hcal : ∀ power b row col, reconstructedCalibrationMatrix X power b row col =
      row.coordinate (U.calibrationCoefficient power b col.value))

include base hcal in
/-- Specialize each complete raised column, then use linearity in the
moving state at the genus-two vertex. -/
theorem transfer_regular (k : ℕ) (j : Fin 4) :
    Regular L (transfer F k (Pi.single j 1))
      (ωQ 0 (fun _ ↦ U.calibrationCoefficient (k+1) β (w j)) +
        ωQ ε (fun _ ↦ U.calibrationCoefficient (k+1) ε (w j))) := by
  have branch (b d : (X).Curve) (hb : b = 0 ∨ b = ε)
      (hd : d ∈ (X).effective.bounded 2) (hn : d ≠ 0) :
      Regular L (ω b (fun _ ↦ allCalibration (k+1) d (Pi.single j 1)))
        (ωQ b (fun _ ↦ U.calibrationCoefficient (k+1) d (w j))) := by
    refine PrimitiveCubicTailBaseChange.of_basis X b L F Ω (base b hb) _ _ ?_
    intro i
    rw [PrimitivePacketTails.coordinates_apply, ← hcal]
    exact allCalibration_specializes (k+1) (Nat.succ_pos k) d hd hn i j
  exact (branch 0 β (.inl rfl) double_mem (by decide)).add
    (branch ε ε (.inr rfl) exceptional_mem (by decide))

include K base hcal in
/-- Use actual virtual classes at all three degrees. The geometric inputs
are ordinary rational tails, the ordinary calibration and regular base
change. There is no identification of a Givental packet with a GW class
among these inputs. -/
theorem invariant (r : ℕ) (j : Fin 4)
    (main : Regular L (ω β (fun _ ↦ Pi.single j 1)) (ωQ β (fun _ ↦ w j))) :
    Specializes (trace (assembled P F r (Pi.single j 1) (ω β (fun _ ↦ Pi.single j 1))))
      (M.invariant IQ 2 (Fin 1) st β (fun _ ↦ r) (fun _ ↦ w j)) := by
  have hdim : StableArity.dimension 2 (Fin 1) + 1 = 5 := by decide
  rw [assembled, combine, map_add, map_sum, K.descendant_one_marking_bounded st,
    hdim, double_positive]
  refine EquivariantCoefficients.Specializes.add ?_ (Specializes.sum _ _ _ ?_)
  · rw [GromovWittenTheory.ancestorInvariant_apply, ← L.lift_monomial]
    exact main.test _
  · intro k _
    rw [Finset.sum_insert (by decide), Finset.sum_singleton,
      GromovWittenTheory.ancestorInvariant_apply, GromovWittenTheory.ancestorInvariant_apply,
      ← map_add, ← add_mul, ← L.lift_monomial]
    exact (transfer_regular P I F L base hcal k j).test _

include K base in
/-- Bind the full curve vector, basis label and cotangent power to the
checked ordinary request. The attaching operators are reconstructed from
the ordinary WDVV data and seeds. -/
theorem checked_of_wdvv (r : ℕ) (j : Fin 4)
    (main : Regular L (ω β (fun _ ↦ Pi.single j 1)) (ωQ β (fun _ ↦ w j)))
    (Dq : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M IQ)
    {Fdiv : ForgetfulPushforward CQ IQ}
    {Adiv : GWDivisorAxiom Ω Fdiv}
    {Ldiv : DescendantDivisorLaw M IQ Adiv}
    (H : FullDescendantDivisorLaw U Ldiv) (hpair : Dq.DivisorPairingCompatible Adiv)
    (Z : ∀ g S, [Fintype S] → StrataRealization CQ g S)
    (Fsep : SeparatingPushforward CQ IQ)
    (N : NonseparatingPushforward CQ IQ)
    (J : GluingForgetfulCompatibility Fsep N)
    (hWsource : ∀ i, (WDVV.expression i).Compatible Z Fsep N)
    (hboundary : WDVV.BoundaryClassesEqual Fsep)
    (pW : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hpW : WDVV.AcceptsExchange pW)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hEzero : ∀ i, (SurfaceSeed.exceptional i : SurfaceSeed X).query.eval U = 1)
    (hWoutput : ∀ n i z, z ∈ (WDVV.expression i).addMarkings n → z.Compatible Z Fsep N) :
    ∃ q, SurfaceQuery.checkedEval U (⟨2, β, [⟨state X j, r⟩]⟩ : SurfaceQuery X) = some q ∧
      Specializes (trace (assembled P F r (Pi.single j 1) (ω β (fun _ ↦ Pi.single j 1)))) q := by
  have hcal := reconstructedCalibrationMatrix_eq U Dq laws H hpair Z Fsep N J
    hWsource hboundary pW hpW PQ hline hEzero hWoutput K
  exact ⟨_, PrimitiveCubicPowers.checked X j U β r, invariant P I F L K base hcal r j main⟩

end AxiomaticGW.GKM.HirzebruchTwoMarkedTails
