/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketEllipticDivisors
public import AxiomaticGW.GKM.GiventalEllipticDivisorIndex

/-! # The retained channels in an elliptic handle restriction -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleEvaluation

open TautologicalStratum GiventalGraphAction GiventalDivisorStrata GiventalEllipticDivisorShapes
variable {S : Type} [Fintype S] [DecidableEq S]

private def indexEquiv :
    Option S ⊕ Option {t : Finset S // 2 ≤ t.card} ≃ EllipticDivisorIndex S where
  toFun
    | .inl none => .kappa
    | .inl (some i) => .psi i
    | .inr none => .loop
    | .inr (some t) => .tail t
  invFun
    | .kappa => .inl none
    | .psi i => .inl (some i)
    | .loop => .inr none
    | .tail t => .inr (some t)
  left_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl
  right_inv x := by cases x <;> rfl

/-- A single original cotangent written in the canonical `Pi.single` convention. -/
theorem oldSource (s : StableArity 1 S) (j : S) :
    (EllipticDivisor.psi j).source s = oneVertex 1 S s 0 (Pi.single j 1) := by
  apply congrArg (oneVertex 1 S s 0)
  funext x
  by_cases hx : x = j <;> simp only [Pi.single_apply, hx, ↓reduceIte]

variable {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
  {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
  (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
  (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
  (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)

include geom in
/-- The geometric pullback at order one contains just the fundamental, kappa, old
cotangents and the rational tails. Each tail carries the original labelled subset. -/
theorem upper {A W ι : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    (J : Factors 1 A ι W) (out : A → L) (a : S → W) :
    let v := StableArity.double_option_iff.mpr s
    let w (x : TautologicalStratum 1 S) := out (J.stratumCoefficient x a)
    C.nonseparating 0 S s (J.graphClass out 1 (Z 1 S) a) =
      w (fundamental 1 S s) • (1 : C.H 0 (Option (Option S))) +
      w (kappaGenerator 1 S s 1) • ψ.kappa U 0 _ v 1 +
      (∑ j, w (oneVertex 1 S s 0 (Pi.single j 1)) • ψ.psi 0 _ v (some (some j))) +
      ∑ t : {t : Finset S // 2 ≤ t.card},
        let d := (EllipticDivisorIndex.tail t).presentation
        w (d.source s) • d.onHandle U F ψ s := by
  classical
  dsimp only
  rw [graphClass_one J out 1 s, map_add, map_smul, geom.one, map_one,
    sum_divisors_eq_index s, map_sum]
  simp only [map_smul, EllipticDivisor.pullback_source U F N ψ Z s geom]
  rw [← (indexEquiv (S := S)).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option]
  let w (x : TautologicalStratum 1 S) := out (J.stratumCoefficient x a)
  let sn := StableArity.double_option_iff.mpr s
  change w (fundamental 1 S s) • (1 : C.H 0 (Option (Option S))) +
    ((w (kappaGenerator 1 S s 1) • ψ.kappa U 0 _ sn 1 +
      ∑ j : S, w ((EllipticDivisor.psi j).source s) • ψ.psi 0 _ sn (some (some j))) +
     (w (EllipticDivisor.loop.source s) • 0 + _)) = _
  simp only [oldSource, smul_zero, zero_add, add_assoc]
  rfl

/-- Evaluate a rational cotangent from the unit and the primitive leg-psi law. -/
theorem rational_psi (P : PsiClasses C) {V : Type} [Fintype V] [DecidableEq V]
    (st : StableArity 0 V) (A : StrataRealization C 0 V) (j : V)
    (hp : A.LegPsiCompatible P st) (h₁ : A.map (StrataModule.basis (fundamental 0 V st)) = 1) :
    A.map (StrataModule.basis (oneVertex 0 V st 0 (Pi.single j 1))) = P.psi 0 V st j := by
  have e := A.map_addLegPsi_single P st hp (fundamental 0 V st) j 1
  rw [h₁, one_mul, pow_one] at e
  simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] using e

end AxiomaticGW.GKM.GiventalEllipticHandleEvaluation
