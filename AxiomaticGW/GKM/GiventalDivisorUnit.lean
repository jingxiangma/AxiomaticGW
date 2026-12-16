/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.GKM.GiventalTailSewing
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # Collision divisors of the flat-unit insertion

In a finite moving Novikov packet the actual labelled rational-tail coefficient at an
old mark is the negative of its cotangent coefficient before insertion of the unit.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction GiventalGraphAction
open GiventalUnitBoundary GiventalNodeFactorization PsiBoundaryExpansion

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}

/-- The normalized coefficient of the labelled collision graph cancels the old
cotangent coefficient, including the contributions of every fixed-point colour. -/
theorem collision_coefficient (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity d S) (s : S) (a : S → I → NovikovSeries D K) :
    (factors c).stratumCoefficient (tailExpression d S st s).stratum (fun t ↦ Option.elim t 1 a) =
    -(factors c).stratumCoefficient (TautologicalStratum.oneVertex d S st 0
      (fun t ↦ if t = s then 1 else 0)) a := by
  rw [tailExpression, GluingExpression.stratum_relabel, Factors.stratumCoefficient_relabel]
  change (factors c).stratumCoefficient (bridge (tailMainStable st s) tailStable).stratum
    ((fun t ↦ Option.elim t 1 a) ∘ tailLabels s) = _
  rw [bridge_coefficient _ hn, bridge_automorphisms, old_psi_coefficient c hn]
  simp only [Fintype.card_bool, OfNat.ofNat_ne_zero, and_false, if_false, Nat.cast_one,
    inv_one, map_one, one_mul, Fintype.prod_bool, Function.comp_apply, tailLabels, Equiv.coe_fn_mk,
    Option.elim, GiventalNovikovGraphAction.leg_zero, Pi.one_apply]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have prod_old := Finset.prod_subtype (Finset.univ.erase s)
    (p := fun t : S ↦ t ≠ s) (F := inferInstance)
    (fun t ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
    (fun t ↦ project D E (a t i))
  rw [← prod_old]
  have cancel := rational_tail_cancellation c i (a s)
  simp only [GiventalNovikovGraphAction.leg_zero] at cancel
  let m := (factors c).vertex i d 0 * ∏ t ∈ Finset.univ.erase s, project D E (a t i)
  calc
    _ = m * ∑ j, (factors c).edge 0 0 i j * (factors c).vertex j 0 0 *
          project D E (a s j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [m]
      ring
    _ = _ := by rw [eq_neg_of_add_eq_zero_right cancel]; dsimp only [m]; ring


section Smooth

variable {C : StableCurveCohomology K} {V : StableCurveIntegration C}
    (U : ForgetfulPushforward C V) (P : PsiClasses C)
    {A W : Type*} [CommRing A] [Algebra ℚ A]

/-- Coefficient of the labelled κ₁ corolla in the enumerator. -/
def kappaWeight (J : Factors N A I W) (st : StableArity d S) (a : S → W) : A :=
  J.stratumCoefficient (TautologicalStratum.oneVertex d S st (Finsupp.single 1 1) (fun _ ↦ 0)) a

/-- Coefficient of the labelled single-ψ corolla at the specified marking. -/
def psiWeight (J : Factors N A I W) (st : StableArity d S) (a : S → W) (s : S) : A :=
  J.stratumCoefficient (TautologicalStratum.oneVertex d S st 0
    (fun t ↦ if t = s then 1 else 0)) a

/-- The codimension-one part of the smooth-graph contribution, evaluated on
the geometric κ₁ and the labelled cotangent classes. -/
def smoothDivisor (J : Factors N A I W) (out : A → K)
    (st : StableArity d S) (a : S → W) : C.H d S :=
  out (kappaWeight J st a) • P.kappa U d S st 1 +
    ∑ s, out (psiWeight J st a s) • P.psi d S st s

omit [DecidableEq S] in
private theorem kappa_insert (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity d S) (a : S → I → NovikovSeries D K) :
    kappaWeight (factors c) st.option (fun t ↦ Option.elim t 1 a) =
      kappaWeight (factors c) st a := by
  have eq : (fun t : Option S ↦ Option.elim t 0 (fun _ ↦ 0 : S → ℕ)) = (fun _ ↦ 0) := by
    funext t
    cases t <;> rfl
  have hd : kappaDegree (Finsupp.single 1 1) + ∑ _ : S, (0 : ℕ) ≤ N := by
    simpa [kappaDegree] using hn
  simpa only [kappaWeight, eq] using corolla_unit_zero c d st _ _ hd a

private theorem psi_insert (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity d S) (a : S → I → NovikovSeries D K) (s : S) :
    psiWeight (factors c) st.option (fun t ↦ Option.elim t 1 a) (some s) =
      psiWeight (factors c) st a s := by
  unfold psiWeight
  have q : (fun t : Option S ↦ if t = some s then 1 else 0 : Option S → ℕ) =
      fun t ↦ Option.elim t 0 (fun x ↦ if x = s then 1 else 0) := by
    funext t
    cases t <;> simp only [reduceCtorEq, if_false, Option.elim, Option.some.injEq]
  rw [q]
  apply corolla_unit_zero
  simpa [kappaDegree] using hn

private theorem psi_new (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (st : StableArity d S) (a : S → I → NovikovSeries D K) :
    psiWeight (factors c) st.option (fun t ↦ Option.elim t 1 a) none =
      -kappaWeight (factors c) st a := by
  unfold psiWeight
  have q : (fun t : Option S ↦ if t = none then 1 else 0 : Option S → ℕ) =
      fun t ↦ Option.elim t 1 (fun _ ↦ 0) := by
    funext t
    cases t <;> rfl
  rw [q]
  exact eq_neg_of_add_eq_zero_left (corolla_unit_cancellation c hn d st a)

/-- Pullback of the entire smooth divisor sector adds precisely the labelled
collision sector of the upstairs graph enumerator. The additive output can
extract any retained curve coefficient after all Novikov multiplications. -/
theorem forget_smoothDivisor (F : SeparatingPushforward C V) (NS : NonseparatingPushforward C V)
    (Q : PsiForgetFormula P) (hψ : TailCompatible Q F NS) (H : TailForgetCompatible C)
    (sq : ForgetfulSquareCompatibility U F) (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (out : Coefficients D K E →+ K) (st : StableArity d S) (a : S → I → NovikovSeries D K)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (hz : ∀ s, (tailExpression d S st s).Compatible Z F NS) :
    C.forget d S st (smoothDivisor U P (factors c) out st a) =
      smoothDivisor U P (factors c) out st.option (fun t ↦ Option.elim t 1 a) +
        GiventalTailSewing.collisionSector (factors c) out st (Z d (Option S))
          (fun t ↦ Option.elim t 1 a) := by
  simp only [smoothDivisor, map_add, map_sum, map_smul, Fintype.sum_option, kappa_insert c hn st a,
    psi_new c hn st a, psi_insert c hn st a, map_neg, neg_smul, sq.forget_kappa NS P Q hψ H,
    pow_one, forget_psi_eq F NS P Q hψ, smul_sub, Finset.sum_sub_distrib]
  have hc : GiventalTailSewing.collisionSector (factors c) out st (Z d (Option S))
        (fun t ↦ Option.elim t 1 a) =
      -(∑ s, out (psiWeight (factors c) st a s) • tailPush F st s 1) := by
    rw [GiventalTailSewing.collisionSector, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [collision_coefficient c hn, map_neg, neg_smul,
      GluingExpression.map_stratum_eq_classValue Z F NS _ (hz s), ← tailPush_one F NS]
    rfl
  rw [hc]
  abel

end Smooth
end AxiomaticGW.GKM.GiventalDivisorUnit
