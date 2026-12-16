/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoCoefficients

/-! # Separating coefficients on the twice-marked elliptic curve

Both old markings lie on a three-pointed rational tail. Contracting its
fundamental weight with the four elliptic weights in degrees zero and one
recovers the ambient fundamental, kappa, negative tail and ordered loop
coefficients. The negative sign comes from the inverse leg at the node.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTailCoefficients
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalUnitBoundary GiventalNodeFactorization GiventalEllipticTwoFrame
open GiventalGraphAction (Factors kappaDegree)

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}

/-- The rational action on the bounded coefficient ring for the elliptic tail. -/
local instance ellipticTailWeightRat : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E
local notation "labels₂" => (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)

/-- Insert matching idempotents at the two flags of the separating node.
The elliptic component has no old markings and the rational one has both. -/
def contracted (c : Certified D E N g h R T) (a : Fin 2 → I → NovikovSeries D K)
    (x : TautologicalStratum 1 (Option (Fin 0))) : Coefficients D K E :=
  ∑ i, project D E (h i) *
    ((factors c).stratumCoefficient x
      (insertFlag i (fun t : Fin 0 ↦ a (labels₂ (.inl t)))) *
     (factors c).stratumCoefficient (fundamental 0 _ StableArity.zero_option_fin_two)
      (insertFlag i (fun t : Fin 2 ↦ a (labels₂ (.inr t)))))

private theorem flag_zero (c : Certified D E N g h R T) (i j : I) :
    (factors c).leg 0 j (Pi.single i 1) = if j = i then 1 else 0 := by
  rw [GiventalNovikovGraphAction.leg_zero, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

/-- Raising the rational vertex by its inverse metric leaves just the two marked legs. -/
private theorem contracted_eq (c : Certified D E N g h R T) (a : Fin 2 → I → NovikovSeries D K)
    (x : TautologicalStratum 1 (Option (Fin 0))) :
    contracted c a x = ∑ i, (factors c).stratumCoefficient x
      (insertFlag i (fun t : Fin 0 ↦ a (labels₂ (.inl t)))) * ∏ s, (factors c).leg 0 i (a s) := by
  have right : (fun t : Fin 2 ↦ a (labels₂ (.inr t))) = a := by
    funext t
    fin_cases t <;> rfl
  rw [contracted, right]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm]
  apply congrArg (_ * ·)
  have hv : project D E (h i) * (factors c).vertex i 0 0 = 1 := by
    simp only [factors, GiventalGraphAction.translation_zero, pow_zero, mul_one,
      (laws c).reciprocal i]
  simp only [Factors.fundamental_coefficient, Fintype.prod_option, insertFlag,
    Option.elim'_none, Option.elim'_some, flag_zero, ite_mul, mul_ite, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, hv]

private theorem smooth (c : Certified D E N g h R T) (a : Fin 2 → I → NovikovSeries D K)
    (κ : ℕ+ →₀ ℕ) (hd : kappaDegree κ ≤ N) :
    contracted c a (oneVertex 1 _ handleStable κ (fun _ ↦ 0)) =
      (factors c).stratumCoefficient (oneVertex 1 _ stable κ (fun _ ↦ 0)) a := by
  rw [contracted_eq, corolla_coefficient _ _ stable _ _ (by
    simpa only [Finset.sum_const_zero, add_zero] using hd)]
  have h₁ : kappaDegree κ + ∑ _ : Option (Fin 0), (0 : ℕ) ≤ N := by
    simpa only [Finset.sum_const_zero, add_zero] using hd
  simp only [corolla_coefficient _ _ _ _ _ h₁, Fintype.prod_option, Finset.univ_eq_empty,
    Finset.prod_empty, insertFlag, Option.elim'_none, flag_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Contracting the two undecorated fundamental components. -/
theorem fundamental_sewing (c : Certified D E N g h R T) (a : Fin 2 → I → NovikovSeries D K) :
    contracted c a (fundamental 1 _ handleStable) =
      (factors c).stratumCoefficient (fundamental 1 _ stable) a :=
  smooth c a 0 (by simp only [kappaDegree, Finsupp.sum_zero_index, Nat.zero_le])

/-- The kappa insertion lies on the elliptic factor. -/
theorem kappa_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) :
    contracted c a (kappaGenerator 1 _ handleStable 1) =
      (factors c).stratumCoefficient (kappaGenerator 1 _ stable 1) a :=
  smooth c a (Finsupp.single 1 1) (by
    simpa only [kappaDegree, Finsupp.sum_single_index, mul_zero, PNat.one_coe, mul_one] using hn)

/-- The first inverse leg at the elliptic flag gives the negative separating weight.
The rational vertex carries both old legs, so no exchange automorphism acts. -/
theorem psi_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) :
    contracted c a (oneVertex 1 _ handleStable 0 (Pi.single none 1)) =
      -((factors c).stratumCoefficient tail a) := by
  have inverse (j i : I) : (factors c).leg 1 j (Pi.single i 1) =
      -((factors c).edge 0 0 j i * (factors c).vertex i 0 0) := by
    have cancel := rational_tail_cancellation c j (Pi.single i 1)
    simp only [flag_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at cancel
    exact eq_neg_of_add_eq_zero_left cancel
  have hd : kappaDegree 0 + ∑ s : Option (Fin 0), (Pi.single none 1 : _ → ℕ) s ≤ N := by
    simpa only [kappaDegree, Finsupp.sum_zero_index, Finset.sum_pi_single', Finset.mem_univ,
      if_true, zero_add] using hn
  rw [contracted_eq, tail, Factors.stratumCoefficient_relabel, bridge_coefficient _ hn,
    bridge_automorphisms]
  simp only [corolla_coefficient _ _ _ _ _ hd, Fintype.prod_option, Finset.univ_eq_empty,
    Finset.prod_empty, insertFlag, Option.elim'_none, Pi.single_eq_same, mul_one,
    one_ne_zero, false_and, if_false, Nat.cast_one, inv_one, map_one, one_mul, inverse,
    Finset.sum_mul, Function.comp_apply, Fin.prod_univ_two]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change _ = -((factors c).edge 0 0 j i * (factors c).vertex j 1 0 *
    ((factors c).vertex i 0 0 * ((factors c).leg 0 i (a 0) * (factors c).leg 0 i (a 1))))
  ring

/-- The ordered loop keeps its factor of one half on the elliptic component. -/
theorem loop_sewing (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → I → NovikovSeries D K) :
    contracted c a (loop (StableArity.double_option_iff.mpr handleStable)).stratum =
      (factors c).stratumCoefficient irreducible a := by
  simp only [contracted_eq, irreducible, loop_coefficient _ hn, Fintype.prod_option,
    Finset.univ_eq_empty, Finset.prod_empty, insertFlag, Option.elim'_none, flag_zero, mul_ite,
    mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]

end AxiomaticGW.GKM.GiventalEllipticTailCoefficients
