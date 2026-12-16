/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicFrame
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedNodeQuadraticHodge
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopCubicWeights

/-! # Products of two elliptic divisors at a separating node

Use the ordered raw loop, so the loop contribution in the Hodge formula
for twelve times the Hodge line has coefficient one half on both sides.
Only the side with the original mark has a rational tail.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicDivisors

open EllipticPairVolumes (ellipticBoundary Geometry)
open HirzebruchTwoMarkedSepCubicFrame (left right pairColumn pair)
open HirzebruchTwoMarkedNodeQuadraticHodge (marked unmarked)
open HirzebruchTwoMarkedLoopCubicWeights (single_sum)
open PsiBoundaryExpansion (tailPush tailPush_one tailExpression)
open TautologicalStratum (fundamental kappaGenerator)
open EquivariantCoefficients (Coefficient)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush)
open GenusOnePsi (stableArity)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)
open scoped TensorProduct

local notation "M" => Option (Fin 1)
local notation "B" => Option (Fin 0)

/-- Input coefficients of 12λ, κ₁, the two cotangents (node first), and
the tail. Output coefficients in the indicated divisor frame. -/
def markedRow (p k n o t : Coefficient) : Fin 5 → Coefficient :=
  ![p + k, n - p, o - p, p / 2, p + t]

/-- The unmarked side has only the node cotangent and no tail. -/
def unmarkedRow (q m z : Coefficient) : Fin 3 → Coefficient :=
  ![q + m, z - q, q / 2]

/-- Tensor product, indexed by the cubic target frame. -/
def cross (a : Fin 5 → Coefficient) (b : Fin 3 → Coefficient) (d : Fin 49) : Coefficient :=
  ∑ i, ∑ j, (Pi.single (pairColumn i j) (a i * b j) : Fin 49 → Coefficient) d

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

local notation "Z" => A 2 (Fin 1)
local notation "col" j:max => StrataRealization.map (A 2 (Fin 1)) (basis (columns j))

include L

private theorem kappa {T : Type} [Fintype T] (s : StableArity 1 T) :
    (A 1 T).map (basis (kappaGenerator 1 T s 1)) = P.kappa U 1 _ s 1 :=
  (A 1 T).map_kappaGenerator (A 1 (Option T)) U P s 1
    ((L.corolla _ _ _).kappaGenerator 1) (L.leg _ _ _) (L.one _ _ _)

private theorem psi {T : Type} [Fintype T] [DecidableEq T] (s : StableArity 1 T) (i : T) :
    (A 1 T).map (basis (TautologicalStratum.oneVertex 1 _ s 0 (Pi.single i 1))) =
      P.psi 1 _ s i := by
  have h := (A 1 T).map_addLegPsi_one P s (L.leg _ _ _) (fundamental 1 T s) i
  rw [L.one, one_mul, fundamental, TautologicalStratum.addLegPsi_oneVertex, ← Pi.zero_def,
    zero_add] at h
  exact h

private theorem tail :
    (A 1 M).map (basis (tailExpression 1 _ stableArity 0).stratum) =
      tailPush S stableArity 0 1 := by
  have h : (tailExpression 1 _ stableArity 0).Compatible A S N :=
    ⟨⟨⟨L.one _ _ _, L.relabel _ _ _ _ _ _⟩, L.one _ _ _, L.separating _ _ _ _ _ _⟩,
      L.relabel _ _ _ _ _ _⟩
  rw [tailPush_one S N, GluingExpression.map_stratum_eq_classValue A S N _ h]

private theorem loop {T : Type} [Fintype T] (s : StableArity 1 T) :
    (A 1 T).map (basis (fundamental 0 _ (StableArity.double_option_iff.mpr s)).nonseparating) =
      N.push 0 _ s 1 := by
  rw [L.nonseparating 0 _ s, L.one]

private theorem tensor (a : Fin 5 → Coefficient) (b : Fin 3 → Coefficient) :
    (∑ d, cross a b d • col d) =
      separatingPush S ((∑ i, a i • (A 1 M).map (basis (left i))) ⊗ₜ[Coefficient]
        (∑ j, b j • (A 1 B).map (basis (right j)))) := by
  simp only [cross, Finset.sum_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    TensorProduct.smul_tmul_smul, map_sum, map_smul, pair L]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [single_sum]

variable (G : Geometry U S N P)
include G

theorem cross_eq (p k n o t q m z : Coefficient) :
    (∑ d, cross (markedRow p k n o t) (unmarkedRow q m z) d • col d) =
      separatingPush S ((p • (12 : Coefficient) • ellipticBoundary N markedStable +
        k • P.kappa U 1 _ markedStable 1 + n • P.psi 1 _ markedStable none +
        o • P.psi 1 _ markedStable (some 0) + t • tailPush S stableArity 0 1) ⊗ₜ[Coefficient]
        (q • (12 : Coefficient) • ellipticBoundary N unmarkedStable +
          m • P.kappa U 1 _ unmarkedStable 1 + z • P.psi 1 _ unmarkedStable none)) := by
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  rw [tensor L, marked G, unmarked G]
  congr 2 <;>
    simp only [left, right, markedRow, unmarkedRow, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, kappa L, psi L,
      loop L markedStable, loop L unmarkedStable, tail L] <;> module

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicDivisors
