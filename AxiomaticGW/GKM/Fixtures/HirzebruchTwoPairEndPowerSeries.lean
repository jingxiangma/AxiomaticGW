/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairEndPower
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPushforward

/-! # Termwise original cotangents at a one-flag elliptic vertex

The two original powers are inserted before forgetting the elliptic
flag or attaching the trivalent tail. The ordered smoothing expansion
is the same finite list as in the primary archive.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "V" => C.H 1 (Fin 2)

/-- Both original powers multiply the source monomial upstairs. -/
def bothPowerTerm (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  U.push 1 _ stable (P.monomial 1 _ stable.option (fun m ↦ m.elim 0 d) *
    singleTerm N P stable.option none a)

/-- The marking on the distal end supplies its moving character, with no
extra cotangent at its replacement flag on the elliptic component. -/
def splitPowerTerm (i : Fin 2) (v : Coefficient) (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  v ^ d i • (singleTerm N P stable i a * P.monomial 1 _ stable (Function.update d i 0))

/-- Both original powers live on the rational side of the node. -/
def tailPowerTerm (v u : Coefficient) (d : Fin 2 → ℕ) (a : ActivePowers) : V :=
  (v ^ d 0 * u ^ d 1) • attach F P 0 0 (singleTerm N P handleStable none a)

variable (h : Coefficient) (z : Coefficientˣ)

/-- Sum the terms with both marked cotangents before forgetting the flag. -/
theorem bothPower_series (d : Fin 2 → ℕ) :
    ((SourceFactors.single 2).powers.map fun a ↦
      (SourceFactors.single 2).scalar h z a • bothPowerTerm U N P d a).sum =
      bothPower U N P h z d := by
  rw [bothPower, mul_left_comm, ← single_series N P stable.option none 2 (by decide),
    ← List.sum_map_mul_left]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, bothPowerTerm, singleTerm, map_list_sum, map_smul, mul_smul_comm]

/-- One old label is retained and one replaces the flag. -/
theorem splitPower_series (i : Fin 2) (v : Coefficient) (d : Fin 2 → ℕ) :
    ((SourceFactors.single 1).powers.map fun a ↦
      (SourceFactors.single 1).scalar h z a • splitPowerTerm N P i v d a).sum =
      splitPower N P h z i v d := by
  rw [splitPower, split, ← single_series N P stable i 1 (by decide),
    ← List.sum_map_mul_right, List.smul_sum]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, splitPowerTerm, singleTerm, smul_mul_assoc, smul_comm (v ^ _)]

/-- The labelled trivalent component is attached to the summed elliptic end. -/
theorem tailPower_series (v u : Coefficient) (d : Fin 2 → ℕ) :
    ((SourceFactors.single 0).powers.map fun a ↦
      (SourceFactors.single 0).scalar h z a • tailPowerTerm F N P v u d a).sum =
      tailPower F N P h z v u d := by
  rw [tailPower, tail, ← single_series N P handleStable none 0 (by decide),
    map_list_sum, List.smul_sum]
  simp only [SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, tailPowerTerm, singleTerm, map_smul,
    smul_comm (v ^ d 0 * u ^ d 1)]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
