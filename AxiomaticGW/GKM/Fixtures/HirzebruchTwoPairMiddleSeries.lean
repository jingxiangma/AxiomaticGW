/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSingleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOneFlag

/-! # Stabilization of the rational middle vertex in the exceptional chain

At slot eight the rational center carries both original markings. Its
first incident edge goes to the unmarked end, the second to the elliptic
end. The rational weights are both opposite to the elliptic weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairStabilization (stable)
open EllipticPairVolumes (ellipticBoundary)
open GiventalEllipticTwoFrame (handleStable)
open StableArity (zero_option_fin_two)
open scoped TensorProduct

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "cut" => StableArity.double_option_iff.mpr stable

/-- Forget the distal rational flag and glue the remaining flag to the
elliptic end, preserving the order of the original markings. -/
def middleTerm (a : ℕ × List ℕ) (b : List ℕ) : C.H 1 (Fin 2) :=
  C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
    (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
    (F.push 1 0 _ _ handleStable zero_option_fin_two
      ((ellipticBoundary N handleStable ^ a.1 * P.psi 1 _ handleStable none ^ a.2[0]!)
        ⊗ₜ[Coefficient] U.push 0 _ zero_option_fin_two
          (P.psi 0 _ cut none ^ b[0]! * P.psi 0 _ cut (some none) ^ b[1]!)))

/-- The rational list varies slowest. Bilinearity of the separating
pushforward recovers the product of both local smoothing series. -/
theorem middle_series (H : Coefficient) (z : Coefficientˣ) :
    ((localPowers 0 2 2).flatMap fun b ↦ (localPowers 1 1 0).map fun a ↦
      ((-H)^a.1 / (z : Coefficient)^(a.2.sum + 1) *
        (1 / (-(z : Coefficient))^(b.2.sum + 2))) • middleTerm U F N P a b.2).sum =
      middle U F N P H z := by
  rw [middle, ← single_series N P handleStable none 0 (by decide), ← four_series P,
    show localPowers 0 2 2 = [(0, [0, 0]), (0, [0, 1]), (0, [1, 0])] by decide,
    show localPowers 1 1 0 = [(0, [0]), (0, [1]), (1, [0])] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero,
    map_add, map_smul, TensorProduct.tmul_add]
  simp only [middleTerm, TensorProduct.add_tmul, TensorProduct.smul_tmul_smul,
    map_add, map_smul, Units.val_neg, add_assoc]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
