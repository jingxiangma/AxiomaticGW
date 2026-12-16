/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleContraction
public import AxiomaticGW.GKM.SurfacePacketEllipticFirstOrder

/-! # Retained coefficients on the elliptic handle

The two undecorated node insertions select the same idempotent on the component
that contains them. Its inverse-metric factor raises that vertex genus from
zero to one and preserves the cotangent powers at the old markings, the kappa
monomial, and the coefficient of the retained separating edge.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalHandleRetainedCoefficients

open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalGraphAction (Factors kappaDegree)
open GiventalGraphNode GiventalUnitBoundary GiventalNodeFactorization
open GiventalEllipticHandleContraction GiventalEllipticTailCut GiventalRationalTailRestriction
variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
  [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
  {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
  {T : ℕ → I → NovikovSeries D K} {S : Type} [Fintype S]
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

private theorem leg_id (c : Certified D E N g h R T) (i j : I) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

private theorem vertex_handle (c : Certified D E N g h R T) (i : I) (κ : ℕ+ →₀ ℕ) :
    project D E (h i) * (factors c).vertex i 0 κ = (factors c).vertex i 1 κ := by
  simp only [factors, pow_zero, pow_one, mul_one]
  ring

/-- All smooth coefficients with zero powers at the two new branches agree
under inverse-metric contraction, up to the supplied packet order. -/
theorem smooth (c : Certified D E N g h R T) (s : StableArity 1 S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (hd : kappaDegree κ + ∑ t, d t ≤ N)
    (a : S → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (oneVertex 0 _ (StableArity.double_option_iff.mpr s) κ (nodeInputs d 0 0)) (inputs i a)) =
      (factors c).stratumCoefficient (oneVertex 1 _ s κ d) a := by
  have hcut : kappaDegree κ + ∑ t, nodeInputs d 0 0 t ≤ N := by
    simpa only [Fintype.sum_option, nodeInputs, zero_add] using hd
  simp only [corolla_coefficient _ _ _ _ _ hcut, corolla_coefficient _ _ _ _ _ hd,
    Fintype.prod_option, nodeInputs, inputs, leg_id, ite_mul, mul_ite, one_mul,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, vertex_handle]

omit [Fintype S] in
private theorem old_zero :
    nodeInputs (fun _ : S ↦ (0 : ℕ)) 0 0 = fun _ ↦ 0 := by
  funext u
  rcases u with _ | (_ | x) <;> rfl

/-- Inverse-metric contraction of the fundamental source coefficient. -/
theorem fundamental (c : Certified D E N g h R T) (s : StableArity 1 S)
    (a : S → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s)) (inputs i a)) =
      (factors c).stratumCoefficient (TautologicalStratum.fundamental 1 S s) a := by
  simpa only [old_zero, TautologicalStratum.fundamental] using
    smooth c s 0 (fun _ ↦ 0) (by simp only [kappaDegree, Finsupp.sum_zero_index,
      Finset.sum_const_zero, zero_add, Nat.zero_le]) a

/-- The old kappa-one insertion is preserved when both branches carry order zero. -/
theorem kappa_one (c : Certified D E N g h R T) (hn : 1 ≤ N) (s : StableArity 1 S)
    (a : S → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (kappaGenerator 0 _ (StableArity.double_option_iff.mpr s) 1) (inputs i a)) =
      (factors c).stratumCoefficient (kappaGenerator 1 S s 1) a := by
  simpa only [old_zero, kappaGenerator] using
    smooth c s (Finsupp.single 1 1) (fun _ ↦ 0)
      (by simpa [kappaDegree] using hn) a

/-- The cotangent at an old marking keeps that label and its coefficient. -/
theorem old_psi [DecidableEq S] (c : Certified D E N g h R T) (hn : 1 ≤ N) (s : StableArity 1 S)
    (z : S) (a : S → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (oneVertex 0 _ (StableArity.double_option_iff.mpr s) 0 (Pi.single (some (some z)) 1))
      (inputs i a)) =
      (factors c).stratumCoefficient (oneVertex 1 _ s 0 (Pi.single z 1)) a := by
  have hz : nodeInputs (Pi.single z (1 : ℕ)) 0 0 = Pi.single (some (some z)) 1 := by
    funext u
    rcases u with _ | (_ | t) <;> simp only [nodeInputs, Pi.single_apply, Option.some.injEq,
      reduceCtorEq, if_false]
  simpa only [hz] using smooth c s 0 (Pi.single z 1)
    (by simpa only [kappaDegree, Finsupp.sum_zero_index, zero_add, Finset.sum_pi_single',
      Finset.mem_univ, if_true] using hn) a

variable {M V : Type} [Fintype M] [Fintype V]

/-- When both branches lie on the same component of a rational bridge, the
contraction gives the raw coefficient of the corresponding elliptic tail. The
elliptic side may carry no old markings. -/
theorem same_side (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity 1 (Option M)) (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S)
    (a : S → I → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient
      (cutTail st k e).stratum (inputs i a)) =
      (factors c).stratumCoefficient ((bridge st k).relabel e).stratum a := by
  classical
  let J := factors c
  let l (j : I) := ∏ x : M, J.leg 0 j (a (e (.inl x)))
  let r (j : I) := ∏ y : V, J.leg 0 j (a (e (.inr y)))
  have source (i : I) : J.stratumCoefficient (cutTail st k e).stratum (inputs i a) =
      ∑ j, J.edge 0 0 i j * (J.vertex i 0 0 * l i) * (J.vertex j 0 0 * r j) := by
    rw [cutTail, GluingExpression.stratum_relabel, Factors.stratumCoefficient_relabel,
      bridge_coefficient _ hn, bridge_automorphisms,
      if_neg (fun h ↦ (Fintype.card_ne_zero (α := Option (Option M))) h.2.1)]
    simp only [Nat.cast_one, inv_one, map_one, one_mul, Fintype.prod_option]
    change (∑ j, ∑ z, J.edge 0 0 j z * (J.vertex j 0 0 *
      (J.leg 0 j (Pi.single i 1) * (J.leg 0 j (Pi.single i 1) * l j))) *
      (J.vertex z 0 0 * r z)) = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [J, leg_id, if_true, one_mul]
    · intro j _ hji
      simp only [J, leg_id, if_neg hji, zero_mul, mul_zero, Finset.sum_const_zero]
  rw [GluingExpression.stratum_relabel, Factors.stratumCoefficient_relabel, bridge_coefficient _ hn,
    bridge_automorphisms, if_neg (fun x ↦ one_ne_zero x.1)]
  simp only [Nat.cast_one, inv_one, map_one, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [source, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change _ = J.edge 0 0 i j * (J.vertex i 1 0 * l i) * (J.vertex j 0 0 * r j)
  rw [← vertex_handle c i]
  ring

end AxiomaticGW.GKM.GiventalHandleRetainedCoefficients
