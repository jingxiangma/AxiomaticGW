/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoOrderedDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPushforward
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairVertexDegrees
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRationalDegrees

/-! # Termwise degrees on each ordered elliptic support

Compute the degree of the geometric pushforward before inserting the
moving coefficient. Compare it with the vertex product computed on the
original lists, including the 160 terms of degree below the top.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients
open EllipticPairVolumes (Geometry)
open EllipticPairStabilization (stable rationalTail_eq)
open EllipticPairHodge (attach)
open GiventalEllipticTwoFrame (handleStable)
open GenusOnePsi (stableArity)
open StableArity (zero_option_fin_two)
open PsiBoundaryExpansion (tailStable)

/-- Geometric degree times 24 in the coordinates of the active vertices. -/
def SourceFactors.multiplicity (s : SourceFactors) (a : ActivePowers) : ℕ :=
  let h := a.1.1
  let k := a.1.2[0]!
  let l := a.1.2[1]!
  let r := a.2[0]!
  let t := a.2[1]!
  match s with
  | .single m => if h + k = m+1 then 1 else 0
  | .double m => if h + k + l = m+2 then ways m [k, l] else 0
  | .middle => if h + k = 1 ∧ r + t = 1 then 1 else 0
  | .cycle => if r + t = 1 then 24 else 0
  | .point => 24

/-- Compute the same integer from each source record before and after
removing the trivial vertex factors. -/
theorem numerator_active : ∀ (r : Bool) (i : Fin 20), ∀ p ∈ orders r i,
    p.1 ≤ 1 ∧ (sourceFactors i).multiplicity (activePowers r i p.1 p.2) =
      numerator r i p.1 p.2 := by
  decide +kernel

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P)

include L

private theorem integrate_attach (x : C.H 1 (Option (Fin 0))) :
    I.integrate 1 _ stable (attach F P 0 0 x) = I.integrate 1 _ handleStable x := by
  have v : I.integrate 0 _ zero_option_fin_two 1 = 1 := by
    let e : Option (Fin 2) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [← I.integrate_rename 0 _ _ zero_option_fin_two tailStable e, map_one, L.vol]
  simp only [attach, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, rationalTail_eq, and_self, if_true, I.integrate_rename,
    F.integrate_push 1 0, I.tensorIntegral_tmul, v, mul_one]

private theorem degree_active (i : Fin 20) (a : ActivePowers) (hh : a.1.1 ≤ 1) :
    I.integrate 1 _ stable (pushTerm U F N P i a) * 24 =
      ((sourceFactors i).multiplicity a : Coefficient) := by
  let h := a.1.1
  let k := a.1.2[0]!
  let l := a.1.2[1]!
  have both := single_degree L stable.option none 2 (by decide) (by decide) h hh k
  have apart (m : Fin 2) := single_degree L stable m 1 (by decide) (by decide) h hh k
  have tail := single_degree L handleStable none 0 (by decide) (by decide) h hh k
  have keep (m : Fin 2) := double_degree L stable.option none (some m) (fun h ↦ nomatch h)
    1 (by decide) h hh k l
  fin_cases i <;>
    simp only [pushTerm, Matrix.cons_val_zero', Matrix.cons_val_succ', sourceFactors,
      SourceFactors.multiplicity, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      U.integrate_push, integrate_attach L, I.integrate_rename]
  · exact both
  · exact apart 1
  · exact apart 0
  · exact tail
  · exact both
  · exact apart 1
  · exact apart 1
  · exact apart 0
  · exact middle_degree L h k a.2[0]! a.2[1]! hh
  · exact tail
  · exact apart 0
  · exact tail
  · exact tail
  · exact double_degree L stable.option.option (some none) none (by decide)
      2 (by decide) h hh k l
  · exact keep 1
  · exact keep 0
  · exact double_degree L stableArity.option none (some 0) (by decide)
      0 (by decide) h hh k l
  · exact double_degree L stable 0 1 (by decide) 0 (by decide) h hh k l
  · exact cycle_degree L a.2[0]! a.2[1]!
  · exact split_degree L

/-- Every actual vertex decoration has the archive's stated degree
multiplicity. In particular the vanishing terms have not been dropped. -/
theorem integrate_pushTerm (r : Bool) (i : Fin 20) (p : ℕ × List (List ℕ))
    (hp : p ∈ orders r i) :
    I.integrate 1 _ stable (pushTerm U F N P i (activePowers r i p.1 p.2)) * 24 =
      (numerator r i p.1 p.2 : Coefficient) := by
  obtain ⟨hh, hw⟩ := numerator_active r i p hp
  rw [← hw]
  exact degree_active L i _ hh

/-- Push the submitted list, then take its degree. This agrees with
contracting the same coefficients with the ordered source weights. -/
theorem integrate_pushRow (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 20) :
    I.integrate 1 _ stable (pushRow U F N P terms r i) = rowValue terms r i := by
  rw [pushRow, rowValue, hr, expansion, weights]
  apply integrate_ordered (B := ℕ × List (List ℕ) × Coefficient)
    (I.integrate 1 _ stable) (orders r i) _ (fun p ↦ p.2.2)
    (fun p ↦ pushTerm U F N P i (activePowers r i p.1 p.2.1))
  rintro ⟨h, flags⟩ hp
  exact integrate_pushTerm L r i (h, flags) hp

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
