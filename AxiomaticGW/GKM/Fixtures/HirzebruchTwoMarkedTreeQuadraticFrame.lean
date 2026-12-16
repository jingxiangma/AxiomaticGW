/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDivisors
public import AxiomaticGW.GKM.Fixtures.HodgeBoundarySquareRows
import AxiomaticGW.GKM.Fixtures.HodgeExternalPsi
import AxiomaticGW.GKM.Fixtures.HodgeKappaCorolla
import AxiomaticGW.GKM.Fixtures.HodgeKappaLoopProduct
import AxiomaticGW.GKM.Fixtures.HodgeKappaSeparatingProduct

/-! # Products of the tree flag classes in the seventeen-column frame

The loop keeps its ordered flags and hence weight one half. At a separating
node the retained marking is on the right, so κ multiplication produces
one column for the unmarked vertex and another for the marked vertex.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadratic

open AdmcyclesHodgeStrataCandidates
open EquivariantCoefficients (Coefficient)
open GenusTwoLocalizationClass (stable)
open HodgeBoundarySquareRows (columns)
open HodgeExternalPsi
open StrataModule (basis)

variable {C : StableCurveCohomology Coefficient}

/-- Linear projector after removing the tangent Euler and Bernoulli factors. -/
def divisor (Z : StrataRealization C 2 (Fin 1)) : C.H 2 (Fin 1) :=
  -Z.map (basis rawGraph1) + Z.map (basis rawGraph2) +
    (1/2 : Coefficient) • Z.map (basis rawGraph3) + Z.map (basis rawGraph5)

/-- Multiplication of the linear projector by the original marking's ψ. -/
def psiColumn : Fin 17 → Coefficient :=
  Pi.single 3 (-1) + Pi.single 2 1 + Pi.single 12 (1/2) + Pi.single 5 1

/-- Multiplication of the linear projector by κ₁, summed over both vertices
at the separating node. -/
def kappaColumn : Fin 17 → Coefficient :=
  Pi.single 2 (-1) + Pi.single 1 1 + Pi.single 10 (1/2) +
    (Pi.single 8 1 + Pi.single 4 1)

theorem single_sum (Z : StrataRealization C 2 (Fin 1)) (d : Fin 17) (c : Coefficient) :
    ∑ j, (Pi.single d c : Fin 17 → Coefficient) j • Z.map (basis (columns j)) =
      c • Z.map (basis (columns d)) := by
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj, zero_smul]

variable {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

local notation "s" => stable 1
local notation "Z" => A 2 (Fin 1)
local notation "ψ" => P.psi 2 _ s 0
local notation "κ" => P.kappa U 2 _ s 1

attribute [local instance] strataRealizationModule

include L

theorem kappa_two : (Z).map (basis (columns 0)) = P.kappa U 2 _ s 2 :=
  (Z).map_kappaGenerator (A 2 (Option (Fin 1))) U P s 2
    ((L.corolla _ _ _).kappaGenerator 2) (L.leg _ _ _) (L.one _ _ _)

theorem kappa_square : (Z).map (basis (columns 1)) = κ ^ 2 :=
  HodgeKappaCorolla.map_rawGraph21_eq_kappa_one_square
    Z (A 2 (Option (Fin 1))) (A 2 (Option (Option (Fin 1)))) U S N P L.psiForget
    L.square L.tail L.sectionLaw (L.corolla _ _ _) ((L.corolla _ _ _).kappaGenerator 1)
    (L.leg _ _ _) (L.leg _ _ _) (L.one _ _ _) (L.one _ _ _)

private theorem add_psi (x : TautologicalStratum 2 (Fin 1)) :
    (Z).map (basis (x.addLegPsi externalPowers)) = ψ * (Z).map (basis x) := by
  rw [L.leg 2 _ s x 0 _ rfl (fun t ht ↦ (ht (Subsingleton.elim _ _)).elim), mul_comm]

theorem psi_kappa : (Z).map (basis (columns 2)) = ψ * κ := by
  change (Z).map (basis rawGraph7) = _
  rw [rawGraph7_eq_psiKappa, add_psi L, HirzebruchTwoMarkedDivisors.kappa L]

theorem psi_square : (Z).map (basis (columns 3)) = ψ ^ 2 := by
  change (Z).map (basis rawGraph20) = _
  rw [rawGraph20_eq_psiSquare, add_psi L, HirzebruchTwoMarkedDivisors.psi L, pow_two]

/-- Only the original label receives ψ, even at a node. -/
theorem psi_divisor :
    ψ * divisor Z = ∑ j, psiColumn j • (Z).map (basis (columns j)) := by
  simp only [psiColumn, Pi.add_apply, add_smul, Finset.sum_add_distrib, single_sum, neg_smul,
    one_smul]
  change _ = -(Z).map (basis rawGraph20) + (Z).map (basis rawGraph7) +
    (1/2 : Coefficient) • (Z).map (basis rawGraph8) + (Z).map (basis rawGraph22)
  rw [rawGraph20_eq_psiSquare, rawGraph7_eq_psiKappa, rawGraph8_eq_psiLoop,
    rawGraph22_eq_psiMarkedRight]
  simp only [divisor, mul_add, mul_neg, mul_smul_comm, add_psi L]

/-- The separating component contributes both raw κ placements with no
additional symmetry denominator. -/
theorem kappa_divisor :
    κ * divisor Z = ∑ j, kappaColumn j • (Z).map (basis (columns j)) := by
  have loop := HodgeKappaLoopProduct.map_rawGraph17_eq_kappa_mul_loop A U S N P
    L.loopForget L.baseChange ⟨L.one _ _ _, L.nonseparating _ _ _⟩
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.one _ _ _)
  have sep := HodgeKappaSeparatingProduct.map_right_pair_eq_kappa_mul_boundary A U S N P
    L.splitForget L.baseChange ((L.corolla _ _ _).kappaGenerator 1)
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.leg _ _ _) (L.one _ _ _) (L.one _ _ _)
    ⟨⟨L.one _ _ _, L.one _ _ _, L.separating _ _ _ _ _ _⟩, L.relabel _ _ _ _ _ _⟩
  simp only [kappaColumn, Pi.add_apply, add_smul, Finset.sum_add_distrib, single_sum, neg_smul,
    one_smul, psi_kappa L, kappa_square L]
  change _ = -(ψ * κ) + κ ^ 2 + (1/2 : Coefficient) • (Z).map (basis rawGraph17) +
    ((Z).map (basis rawGraph14) + (Z).map (basis rawGraph27))
  rw [loop, sep, divisor, HirzebruchTwoMarkedDivisors.psi L, HirzebruchTwoMarkedDivisors.kappa L]
  simp only [mul_add, mul_neg, mul_smul_comm, pow_two, mul_comm κ ψ]

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeQuadratic
