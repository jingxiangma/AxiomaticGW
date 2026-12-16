/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOneFlag
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.EllipticPairRecursion

/-! # The primitive exceptional class in the two-marked descendant comparison

The lower positive curve in the exceptional double is the single cover of
the same wall. Its two orientations each contribute the four distributions
of the original labelled markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairHodge (classValue)
open GenusOnePsi (stableArity)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "State" => Fin 4 → Coefficient

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)
local notation "Primary" => MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (V)

/-- A single simple cover, with the primed evaluations at the endpoint
opposite the contracted elliptic component. -/
def simpleWall (z : Coefficientˣ) (t A A' B B' : Coefficient) : V :=
  let w := (z : Coefficient)
  let h := (w+t)/(w*t)
  (w*t * (-1/w^2)) • ((A'*B'/(-w)) • tail F N P h z +
    (A'*B) • split N P h z 0 + (A*B') • split N P h z 1 +
    (-w*A*B) • both U N P h z)

/-- The degree-E primary tensor in the ordered toric basis. -/
def primitiveClass (H : HodgeCohFT.HodgeChernPolynomial C) : Primary :=
  primaryTensor (fun i j ↦ classValue X U F P H 0 i j 0 0)

open EllipticPairHodge (projector wallSum forget_projector)
open GiventalEllipticTwoFrame (handleStable)
open StableBridgeLocalization (flag)
open EllipticPairCalibration (orientations)
open PrimitiveCalibrationEdges (tangent tangent_gap)
open SemisimpleCalibration (presentation)
open EllipticPairFan (elliptic opposite weight_ne factors)

local notation "R" => StateSpaceCertificate.Request.restrictions (request X)

variable {U F N P}
    (L : Geometry U F N P) (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

include L hL

private theorem wall_primary (z : Coefficientˣ) (t A A' B B' : Coefficient) (p : Fin 4)
    (ht : t ≠ 0) (he : (request X).euler p = (z : Coefficient) * t)
    (hs : (request X).tangentSum p = (z : Coefficient) + t) :
    wallSum U F P (projector X H p stable)
      (projector X H p handleStable * (P.monomial 1 _ handleStable (fun _ ↦ 0) *
        flag P handleStable none z)) z (-1 / (z : Coefficient)^2) A A' B B' 0 0 =
      simpleWall U F N P z t A A' B B' := by
  have proj {S : Type} [Fintype S] [Nonempty S] (s : StableArity 1 S) :
      projector X H p s = ((z : Coefficient)*t) •
        (1 - (((z : Coefficient)+t) / ((z : Coefficient)*t)) • ellipticBoundary N s) := by
    rw [projector, EllipticPairProjector.numerator X L H hL, he, hs, smul_sub, smul_smul,
      mul_div_cancel₀ _ (mul_ne_zero z.ne_zero ht)]
  have zero : (![0,0] : Fin 2 → ℕ) = (fun _ ↦ 0) := by funext i; fin_cases i <;> rfl
  have zero' : (fun i : Option (Fin 2) ↦ i.elim (0 : ℕ) (fun _ ↦ 0)) = (fun _ ↦ 0) := by
    funext i; cases i <;> rfl
  rw [wallSum, EllipticPairForget.retained, forget_projector]
  simp only [proj, zero, zero', P.monomial_zero, one_mul, pow_zero, mul_one, simpleWall,
    tail, split, both, smul_mul_assoc, map_smul, smul_smul, smul_add, ← add_assoc]
  repeat' apply congrArg₂ (· + ·)
  all_goals
    congr 1
    ring

private theorem class_basis (j l : Fin 4) :
    classValue X U F P H 0 j l 0 0 =
      simpleWall U F N P (wallWeight false) (transverse false) (R 1 j) (R 3 j) (R 1 l) (R 3 l) +
      simpleWall U F N P (wallWeight true) (transverse true) (R 3 j) (R 1 j) (R 3 l) (R 1 l) := by
  have ht : tangent X 0 = x-y := by
    rw [tangent_gap X 0 _ (by decide)]
    change (x-y) / ((1:ℕ) : Coefficient) = _
    rw [Nat.cast_one, div_one]
  have edge (r : Bool) : (presentation X).weights 0 0 * tangent X 0 =
      -1 / (wallWeight r : Coefficient)^2 := by
    rw [ht]
    change (-1/(x-y)^3) * (x-y) = _
    cases r <;> simp only [wallWeight, Units.val_mk0]
    all_goals field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero]
    all_goals ring
  have hz (r : Bool) : Units.mk0 _ (weight_ne X 0 j l 0 0 (0, r, false, false)) =
      wallWeight r := by
    apply Units.ext
    cases r <;> simp only [Units.val_mk0, factors, ht, wallWeight,
      Bool.false_eq_true, ↓reduceIte, neg_sub]
  rw [EllipticPairHodge.regroup,
    show orientations X 0 = [(0, false), (0, true)] by decide +kernel]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    EllipticPairHodge.oriented, hz]
  apply congrArg₂ (· + ·)
  · rw [edge false]
    apply wall_primary L H hL
    · exact y_ne_zero
    · rfl
    · exact (sub_add_cancel x y).symm
  · rw [edge true]
    apply wall_primary L H hL
    · exact x_ne_zero
    · exact mul_comm x (y-x)
    · exact (sub_add_cancel y x).symm

omit L hL in
private theorem wall_extend (z : Coefficientˣ) (t : Coefficient) (p q : Fin 4) (u v : State) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (u i * v j) • simpleWall U F N P z t (R p i) (R q i) (R p j) (R q j)) =
      simpleWall U F N P z t ((R *ᵥ u) p) ((R *ᵥ u) q) ((R *ᵥ v) p) ((R *ᵥ v) q) := by
  simp only [simpleWall, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
  repeat' apply congrArg₂ (· + ·)
  all_goals
    congr 1
    simp only [mulVec, dotProduct, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Evaluate the primitive lower tensor on any two toric states by using
both orientations and restricting each state at the two fixed ends. -/
theorem primitiveClass_eq (u v : State) :
    let A := R *ᵥ u
    let B := R *ᵥ v
    primitiveClass U F P H ![u, v] =
      simpleWall U F N P (wallWeight false) (transverse false) (A 1) (A 3) (B 1) (B 3) +
      simpleWall U F N P (wallWeight true) (transverse true) (A 3) (A 1) (B 3) (B 1) := by
  simp only [primitiveClass, primaryTensor_apply, class_basis L H hL, smul_add,
    Finset.sum_add_distrib, wall_extend]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
