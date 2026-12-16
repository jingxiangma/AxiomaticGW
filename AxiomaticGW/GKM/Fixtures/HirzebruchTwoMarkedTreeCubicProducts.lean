/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeCubicTable
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTreeQuadraticFrame

/-! # Multiplication from the quadratic to the cubic marked frame

Apply the two insertion tables before passing to cohomology. A contribution
to an excess stratum vanishes by component dimension, whereas two placements
on the same surviving stratum each contribute their original coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic

open EquivariantCoefficients (Coefficient)
open GenusTwoClassicalCubicRows (columns)
open HirzebruchTwoMarkedTreeQuadratic (divisor kappa_two psi_kappa psi_square)
open StrataModule (basis)

/-- Sum a quadratic weight over all insertions landing at column `d`. -/
def push (sites : Fin 17 → List Target) (u : Fin 17 → Coefficient) (d : Fin 49) : Coefficient :=
  ∑ j, u j * ((sites j).map (fun t ↦ if t = .inl d then (1 : Coefficient) else 0)).sum

/-- The original marking gives one insertion per graph. -/
def psiPush (u : Fin 17 → Coefficient) := push (fun j ↦ [psiTarget j]) u

/-- The logarithmic κ class gives one insertion per vertex. -/
def kappaPush (u : Fin 17 → Coefficient) := push kappaTargets u

/-- Image of κ₂ times the normalized divisor, in the original raw basis. -/
def kappaTwoDivisor : Fin 49 → Coefficient :=
  Pi.single 3 (-1) + Pi.single 1 1 + Pi.single 22 (1/2) + Pi.single 10 1

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

local notation "Z" => A 2 (Fin 1)
local notation "s" => HodgeDegreeOneRealization.stable
local notation "ψ" => P.psi 2 _ s 0
local notation "κ" => P.kappa U 2 _ s
local notation "z" => fun x ↦ StrataRealization.map (Z) (basis x)
local notation "Q" => HodgeBoundarySquareRows.columns

attribute [local instance] strataRealizationModule

include L

private theorem sites_sum (xs : List Target) :
    ((xs.map stratum).map z).sum =
      ∑ d, (xs.map (fun t ↦ if t = .inl d then (1 : Coefficient) else 0)).sum •
        z (columns d) := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, zero_smul, Finset.sum_const_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ih]
    congr 1
    cases x with
    | inl j =>
      simp only [stratum, Sum.elim_inl, Sum.inl.injEq, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    | inr j =>
      simp only [stratum, Sum.elim_inr, MarkedCubicFrame.excess_zero L, reduceCtorEq,
        ↓reduceIte, zero_smul, Finset.sum_const_zero]

private theorem push_eq (sites : Fin 17 → List Target) (h : C.H 2 (Fin 1))
    (hh : ∀ j, h * z (Q j) = (((sites j).map stratum).map z).sum)
    (u : Fin 17 → Coefficient) :
    h * (∑ j, u j • z (Q j)) = ∑ d, push sites u d • z (columns d) := by
  simp only [Finset.mul_sum, mul_smul_comm, hh, sites_sum L, Finset.smul_sum, smul_smul,
    push, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem psi_column (j : Fin 17) : ψ * z (Q j) = z (stratum (psiTarget j)) := by
  dsimp only
  rw [← psi_checked, L.leg 2 _ s _ 0 _ rfl (fun t ht ↦ (ht (Subsingleton.elim _ _)).elim),
    mul_comm]

/-- Multiply a quadratic class by the cotangent at the original marking. -/
theorem psi_push (u : Fin 17 → Coefficient) :
    ψ * (∑ j, u j • z (Q j)) = ∑ d, psiPush u d • z (columns d) := by
  refine push_eq L (fun j ↦ [psiTarget j]) _ ?_ u
  intro j
  rw [psi_column L, List.map_singleton, List.map_singleton, List.sum_singleton]

/-- Multiply a quadratic class by the logarithmic κ₁. -/
theorem kappa_push (u : Fin 17 → Coefficient) :
    κ 1 * (∑ j, u j • z (Q j)) = ∑ d, kappaPush u d • z (columns d) :=
  push_eq L kappaTargets _ (kappa_checked L) u

theorem psi_kappa_two : ψ * κ 2 = z (columns 3) := by
  rw [← kappa_two L, psi_column L]
  rfl

theorem kappa_pair : κ 1 * κ 2 = z (columns 1) := by
  rw [← kappa_two L, kappa_checked L]
  exact List.sum_singleton

theorem psi_square_kappa : ψ ^ 2 * κ 1 = z (columns 5) := by
  rw [pow_two, mul_assoc, ← psi_kappa L, psi_column L]
  rfl

theorem psi_cube : ψ ^ 3 = z (columns 6) := by
  rw [pow_succ', ← psi_square L, psi_column L]
  rfl

omit L in
theorem single_sum (Y : StrataRealization C 2 (Fin 1)) (d : Fin 49) (c : Coefficient) :
    ∑ j, (Pi.single d c : Fin 49 → Coefficient) j • Y.map (basis (columns j)) =
      c • Y.map (basis (columns d)) := by
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ hj
  rw [Pi.single_eq_of_ne hj, zero_smul]

/-- On the separating divisor only the marked elliptic side can carry κ₂. -/
theorem kappa_two_divisor :
    κ 2 * divisor Z = ∑ d, kappaTwoDivisor d • z (columns d) := by
  simp only [kappaTwoDivisor, Pi.add_apply, add_smul, Finset.sum_add_distrib, single_sum,
    neg_smul, one_smul]
  rw [divisor, HirzebruchTwoMarkedDivisors.psi L, HirzebruchTwoMarkedDivisors.kappa L]
  simp only [mul_add, mul_neg, mul_smul_comm, loop_kappa_two L, separating_kappa_two L,
    mul_comm (κ 2) ψ, mul_comm (κ 2) (κ 1), psi_kappa_two L, kappa_pair L]

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeCubic
