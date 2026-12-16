/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairProfiles
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairDoubleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMiddleSeries
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFan

/-! # Stabilization of individual fixed-locus monomials at the exceptional double

The two powers at each vertex follow the order of the archived edges.
In particular an unmarked leaf precedes a marked one, and its flag is
forgotten. Gluing, forgetting and renaming act before summing the list.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry ellipticBoundary)
open EllipticPairStabilization (stable)
open StableBridgeLocalization (flag)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

local notation "cut" => StableArity.double_option_iff.mpr stable
local notation "V" => C.H 1 (Fin 2)

/-- Elliptic source monomial with one incident flag. -/
def singleTerm {S : Type} [Fintype S] (s : StableArity 1 S) (i : S)
    (a : ActivePowers) : C.H 1 S :=
  ellipticBoundary N s ^ a.1.1 * P.psi 1 _ s i ^ a.1.2[0]!

/-- Elliptic source monomial with two ordered incident flags. -/
def doubleTerm {S : Type} [Fintype S] (s : StableArity 1 S) (i j : S)
    (a : ActivePowers) : C.H 1 S :=
  ellipticBoundary N s ^ a.1.1 * (P.psi 1 _ s i ^ a.1.2[0]! * P.psi 1 _ s j ^ a.1.2[1]!)

/-- Push one decorated term to the two-marked elliptic curve. The constant
three-point factors have no positive powers. Slot eight retains the
opposite rational smoothing factors, in distal then attaching order. -/
def pushTerm : Fin 20 → ActivePowers → V :=
  let bothLabels := fun a ↦ U.push 1 _ stable (singleTerm N P stable.option none a)
  let apart := singleTerm N P stable
  let onTail := fun a ↦ attach F P 0 0 (singleTerm N P handleStable none a)
  let center := fun a ↦ U.push 1 _ stable (U.push 1 _ stable.option
    (doubleTerm N P stable.option.option (some none) none a))
  let keep := fun (l : Fin 2) a ↦ U.push 1 _ stable
    (doubleTerm N P stable.option none (some l) a)
  let together := fun a ↦ attach F P 0 0
    (C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)
      (U.push 1 _ stableArity (doubleTerm N P stableArity.option none (some 0) a)))
  ![bothLabels, apart 1, apart 0, onTail,
    bothLabels, apart 1, apart 1, apart 0, fun a ↦ middleTerm U F N P a.1 a.2,
    onTail, apart 0, onTail, onTail,
    center, keep 1, keep 0, together, doubleTerm N P stable 0 1,
    fun a ↦ N.push 0 _ stable (P.psi 0 _ cut none ^ a.2[0]! *
      P.psi 0 _ cut (some none) ^ a.2[1]!),
    fun _ ↦ N.push 0 _ stable (splitPoint F)]

/-- Sum every submitted monomial after the pushforward at its labelled support. -/
def pushRow (terms : Raw) (r : Bool) (i : Fin 20) : V :=
  ((terms r i).map fun p ↦ p.2.2 • pushTerm U F N P i (activePowers r i p.1 p.2.1)).sum

/-- Weight each termwise pushforward by the original two flat insertions.
The total uses both orientations of the exceptional wall. -/
def pushClass (terms : Raw)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (x y : Fin 4 → Coefficient) : V :=
  let part (r : Bool) := ∑ i, ((∑ j, ins r i 0 j * x j) * (∑ j, ins r i 1 j * y j)) •
    pushRow U F N P terms r i
  part false + part true

private def series (s : SourceFactors) (H : Coefficient) (z : Coefficientˣ)
    (T : ActivePowers → V) : V :=
  (s.powers.map fun a ↦ s.scalar H z a • T a).sum

variable (H : Coefficient) (z : Coefficientˣ)

private theorem single_push {S : Type} [Fintype S] (s : StableArity 1 S) (i : S)
    (m : ℕ) (hd : StableArity.dimension 1 S = m + 1) (T : C.H 1 S →ₗ[Coefficient] V) :
    series (.single m) H z (fun a ↦ T (singleTerm N P s i a)) =
      T ((1 - H • ellipticBoundary N s) * flag P s i z) := by
  rw [← single_series N P s i m hd]
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, map_list_sum, map_smul, singleTerm]

private theorem double_push {S : Type} [Fintype S] (s : StableArity 1 S) (i j : S)
    (m : ℕ) (hd : StableArity.dimension 1 S = m + 2) (T : C.H 1 S →ₗ[Coefficient] V) :
    series (.double m) H z (fun a ↦ T (doubleTerm N P s i j a)) =
      T ((1 - H • ellipticBoundary N s) * (flag P s i z * flag P s j z)) := by
  rw [← double_series N P s i j m hd]
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, mul_one, map_list_sum, map_smul, doubleTerm]

private theorem sum_middle :
    series .middle H z (pushTerm U F N P 8) = middle U F N P H z := by
  rw [← middle_series]
  simp only [series, SourceFactors.powers, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem sum_cycle :
    series .cycle H z (pushTerm U F N P 18) = N.push 0 _ stable (fourFlags P z) := by
  rw [← four_series P, map_list_sum]
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_map, Function.comp_def, List.sum_nil, zero_add,
    pow_zero, div_one, one_mul, map_smul]
  rfl

private theorem sum_point :
    series .point H z (pushTerm U F N P 19) = N.push 0 _ stable (splitPoint F) := by
  simp only [series, SourceFactors.powers, SourceFactors.scalar, SourceFactors.ellipticFlags,
    SourceFactors.rationalFlags, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    pow_zero, div_one, one_mul, one_smul, add_zero]
  rfl

variable {U F N P} (L : Geometry U F N P)
include L

private theorem sum_center :
    series (.double 2) H z (pushTerm U F N P 13) = starCenter U N P H z := by
  rw [starCenter]
  simp only [map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G]
  exact double_push N P H z stable.option.option (some none) none 2 (by decide)
    ((U.push 1 _ stable).comp (U.push 1 _ stable.option))

private theorem sum_keep (l : Fin 2) :
    series (.double 1) H z (fun a ↦ U.push 1 _ stable
      (doubleTerm N P stable.option none (some l) a)) = starRetained U N P H z l := by
  rw [starRetained, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_comm (flag _ _ _ _)]
  exact double_push N P H z stable.option none (some l) 1 (by decide) (U.push 1 _ stable)

private theorem sum_together :
    series (.double 0) H z (pushTerm U F N P 16) = starTogether U F N P H z := by
  rw [starTogether, map_sub, map_one, map_smul, EllipticPairVolumes.forget F N L.G,
    mul_comm (flag _ _ _ _)]
  exact double_push N P H z stableArity.option none (some 0) 0 (by decide)
    ((attach F P 0 0).comp
      ((C.rename 1 _ _ stableArity handleStable (finSuccEquiv 0)).toLinearMap.comp
      (U.push 1 _ stableArity)))

private theorem sum_stabilized (w : Coefficientˣ) (t : Coefficient) (i : Fin 20) :
    series (sourceFactors i) ((w+t) / ((w : Coefficient)*t)) (pole w i) (pushTerm U F N P i) =
      stabilized U F N P w t i := by
  let h := (w+t) / ((w : Coefficient)*t)
  let u := pole w 0
  have bothLabels (p : Coefficientˣ) :=
    single_push N P h p stable.option none 2 (by decide) (U.push 1 _ stable)
  have apart (p : Coefficientˣ) (l : Fin 2) :=
    single_push N P h p stable l 1 (by decide) LinearMap.id
  have onTail (p : Coefficientˣ) :=
    single_push N P h p handleStable none 0 (by decide) (attach F P 0 0)
  fin_cases i
  · exact bothLabels u
  · exact apart u 1
  · exact apart u 0
  · exact onTail u
  · exact bothLabels w
  · exact apart w 1
  · exact apart w 1
  · exact apart w 0
  · exact sum_middle U F N P h w
  · exact onTail w
  · exact apart w 0
  · exact onTail w
  · exact onTail w
  · exact sum_center h w L
  · exact sum_keep h w L 1
  · exact sum_keep h w L 0
  · exact sum_together h w L
  · exact double_push N P h w stable 0 1 0 (by decide) LinearMap.id
  · exact sum_cycle U F N P h w
  · exact sum_point U F N P h w

/-- Stabilize the submitted expansion term by term. The closed formula is
a consequence of the full ordered list and the Hodge pullback law. -/
theorem pushRow_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 20) :
    pushRow U F N P terms r i = moving (wallWeight r) (transverse r) i •
      stabilized U F N P (wallWeight r) (transverse r) i := by
  rw [pushRow, hr, expansion_sum, ← sum_stabilized L]
  rfl

/-- The leading-coefficient reconstruction agrees with the geometric
pushforward of every term, even before taking any degree. -/
theorem pushClass_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient) (x y : Fin 4 → Coefficient) :
    pushClass U F N P terms ins x y = fromRows U F N P (leading terms) ins x y := by
  simp only [pushClass, fromRows, pushRow_eq L terms hr, leading_eq terms hr,
    smul_smul, mul_comm (moving _ _ _), mul_assoc]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
