/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundary
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSum

/-! # Stabilization of the thirty one-marked loci at twice the exceptional curve

The moving graph constant already contains the leading flag and Euler factors.
The genus-two vertex is pulled out of forgetful pushforwards, with its Euler
factor divided out. The remaining sixteen terms use genuine boundary pushes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedLoci

open EquivariantCoefficients HirzebruchTwoWindow HirzebruchTwoMarkedFlags
open GenusTwoLocalizationClass (stable)
open HirzebruchTwoMarkedSupport (incidence)
open HirzebruchTwoMarkedSum (image moment)
open PrimitiveCubicAction (vertex)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "s₁" => stable 1
local notation "s₂" => StableArity.option (stable 1)
local notation "s₃" => StableArity.option (StableArity.option (stable 1))

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)
    (D : ConnectedDegreeZero C) (H : TwoFlagLaws U P)
    (hk : P.kappa U 2 _ s₁ 0 = 3)
    (hv : ∀ r : Bool, D.scalar 2 _ s₁ (vertex X F (if r then 3 else 1) s₁) =
      (wallWeight r : Coefficient) * transverse r)

local notation "π₁" => U.push 2 _ s₁
local notation "π₂" => U.push 2 _ s₂
local notation "sc" => D.scalar 2 (Fin 1) s₁

/-- Constant-map projector with the genus-two leading Euler factor removed. -/
def normalized (r : Bool) : C.H 2 (Fin 1) :=
  ((wallWeight r : Coefficient) * transverse r)⁻¹ • vertex X F (if r then 3 else 1) s₁

/-- In the first seven slots the marked curve stabilizes on one genus-two
vertex. The two possible markings on the chain away from this vertex give
the same surviving flag but use different restrictions of the insertion. -/
def smooth (r : Bool) : Fin 7 → C.H 2 (Fin 1) :=
  let w := wallWeight r
  let z := Units.mk0 ((w : Coefficient) / 2) (div_ne_zero w.ne_zero two_ne_zero)
  let V := normalized F r
  ![V * π₁ (pole P s₂ none z), V * pole P s₁ 0 z,
    V * π₁ (pole P s₂ none w), V * pole P s₁ 0 w, V * pole P s₁ 0 w,
    V * π₁ (π₂ (pole P s₃ (some none) w * pole P s₃ none w)),
    V * π₁ (pole P s₂ (some 0) w * pole P s₂ none w)]

/-- Full class factor of the oriented graph, indexed by the support inventory. -/
def stabilized (r : Bool) : Fin 15 → C.H 2 (Fin 1) :=
  Fin.addCases (m := 7) (n := 8) (smooth U P F r)
    (HirzebruchTwoMarkedBoundary.stabilized U P S N F r)

/-- The native moving terms and marked restrictions act on the stabilized
classes before projection to any degree or application of a test class. -/
def fromRows (amp : Bool → Fin 15 → Coefficient)
    (ins : Bool → Fin 15 → Fin 4 → Coefficient) (a : Fin 4 → Coefficient) :
    C.H 2 (Fin 1) :=
  ∑ r : Bool, ∑ i : Fin 15, (amp r i * ∑ j, ins r i j * a j) • stabilized U P S N F r i

include hv in
theorem scalar_normalized (r : Bool) : sc (normalized F r) = 1 := by
  rw [normalized, map_smul, hv, smul_eq_mul, inv_mul_cancel₀
    (mul_ne_zero (wallWeight r).ne_zero (transverse_ne r))]

include H hk hv in
/-- Extract the fundamental term separately for each of the thirty supports. -/
theorem scalar_stabilized (r : Bool) (i : Fin 15) :
    sc (stabilized U P S N F r i) = moment r i := by
  refine Fin.addCases (m := 7) (n := 8) (fun k ↦ ?_) (fun k ↦ ?_) i
  · rw [stabilized, Fin.addCases_left]
    fin_cases k <;>
      simp +decide [smooth, moment, scalar_normalized F D hv, scalar_pole P D,
        scalar_one U P D hk, scalar_leaf U P D H hk, scalar_center U P D H hk]
  · rw [stabilized, Fin.addCases_right, HirzebruchTwoMarkedBoundary.scalar_stabilized]
    fin_cases k <;> rfl

include H hk hv in
/-- Agreement of the fundamental coefficient for every flat insertion,
using the actual graph coefficients and the restriction at each marking. -/
theorem scalar_fromRows (amp : Bool → Fin 15 → Coefficient)
    (ins : Bool → Fin 15 → Fin 4 → Coefficient)
    (hamp : ∀ r i, amp r i = graphConstant r (incidence r i))
    (hins : ∀ r i j, ins r i j = SurfaceFrames.OneBlowup.request.restrictions (image r i) j)
    (a : Fin 4 → Coefficient) :
    sc (fromRows U P S N F amp ins a) = -a 0 - 3 * (x + y) * a 2 := by
  simp only [fromRows, map_sum, map_smul, smul_eq_mul, hamp, hins,
    scalar_stabilized U P S N F D H hk hv]
  exact HirzebruchTwoMarkedSum.sum_eq a

end AxiomaticGW.GKM.HirzebruchTwoMarkedLoci
