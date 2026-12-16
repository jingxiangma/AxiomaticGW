/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedProjectorLow
public import AxiomaticGW.GKM.GiventalKappaRealization

/-! # The four divisor columns of the marked genus-two packet

The realized loop keeps its two ordered branches. Its factor of one half
belongs to the graph coefficient. The separating stratum is ordered by
the unique component bearing the original marking.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedDivisors

open EquivariantCoefficients (Coefficient)
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (loopPush separatingPush)
open AdmcyclesHodgeStrataCandidates (rawGraph1 rawGraph2 rawGraph3 rawGraph4)
open HodgeDegreeOneRealization (rawGraph1_eq_psi rawGraph2_eq_kappa
  rawGraph3_eq_loop rawGraph4_eq_left separatingMarkedLeft)
open StrataModule (basis)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

local notation "s" => stable 1
local notation "Z" => A 2 (Fin 1)

attribute [local instance] strataRealizationModule

include L

/-- The retained cotangent class. -/
theorem psi : (Z).map (basis rawGraph1) = P.psi 2 _ s 0 := by
  rw [rawGraph1_eq_psi, (Z).map_addLegPsi P s (L.leg _ _ _), L.one, one_mul]
  simp only [PsiClasses.monomial, Fin.prod_univ_one, pow_one]

/-- The first logarithmic κ class, realized by forgetting one squared cotangent. -/
theorem kappa : (Z).map (basis rawGraph2) = P.kappa U 2 _ s 1 := by
  rw [rawGraph2_eq_kappa]
  exact (Z).map_kappaGenerator (A 2 (Option (Fin 1))) U P s 1
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.one _ _ _)

/-- Glue the two ordered branches of the self-node. -/
theorem loop : (Z).map (basis rawGraph3) = loopPush N 1 := by
  have h : HodgeDegreeOneRealization.loop.Compatible A S N :=
    ⟨L.one _ _ _, L.nonseparating _ _ _⟩
  rw [rawGraph3_eq_loop, HodgeDegreeOneRealization.loop.map_stratum_eq_classValue A S N h,
    HodgeLoopSeparatingProduct.loop_operator_value]

/-- Glue two elliptic components, with the retained marking on the first. -/
theorem separating : (Z).map (basis rawGraph4) = separatingPush S (1 ⊗ₜ[Coefficient] 1) := by
  have h : separatingMarkedLeft.Compatible A S N :=
    ⟨⟨L.one _ _ _, L.one _ _ _, L.separating _ _ _ _ _ _⟩, L.relabel _ _ _ _ _ _⟩
  rw [rawGraph4_eq_left, separatingMarkedLeft.map_stratum_eq_classValue A S N h,
    HodgeLoopSeparatingProduct.separating_operator_value]
  rfl

/-- Realize the four distinct divisors in the order of the projector frame. -/
theorem divisor (j : Fin 4) :
    (Z).map (basis (MarkedProjectorLow.divisors j)) =
      ![P.psi 2 _ s 0, P.kappa U 2 _ s 1, loopPush N 1,
        separatingPush S (1 ⊗ₜ[Coefficient] 1)] j := by
  fin_cases j
  · exact psi L
  · exact kappa L
  · exact loop L
  · exact separating L

end AxiomaticGW.GKM.HirzebruchTwoMarkedDivisors
