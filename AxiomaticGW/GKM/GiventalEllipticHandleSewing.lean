/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleLower
public import AxiomaticGW.GKM.GiventalHandleRetainedCoefficients

/-! # Inverse-metric handle sewing for the first-order elliptic graph class

The two branch cotangents cancel the opposite-side divisors separately for each
idempotent. On every remaining channel the projected moving metric restores
the elliptic coefficient before any additive curve-coefficient extraction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticHandleSewing
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticSelfPullback GiventalEllipticDivisorShapes
open GiventalEllipticHandleContraction GiventalHandleRationalDivisors
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E : ℕ}
  {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K} {S : Type} [Fintype S] [DecidableEq S]
  {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
  {I : StableCurveIntegration C}
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

omit [DecidableEq ι] [Algebra ℚ L] in
private theorem collect {A H : Type*} [AddCommMonoid A] [AddCommMonoid H] [Module L H]
    (out : A →+ L) (x : ι → A) {y : A} (hy : ∑ i, x i = y) (v : H) :
    out y • v = ∑ i, out (x i) • v := by
  rw [← hy, map_sum, Finset.sum_smul]

/-- Pulling back the complete first-order elliptic graph class is sewing the rational
graph class with the certified moving inverse metric, at any stable arity. -/
theorem sewing_map (c : Certified D E 1 g h R T) (out : Coefficients D K E →+ L)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N P Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N P Z s n e)
    (a : S → ι → NovikovSeries D K) :
    C.nonseparating 0 S s ((factors c).graphClass out 1 (Z 1 S) a) =
      ∑ i, (factors c).graphClass (fun x ↦ out (project D E (h i) * x)) 0
        (Z 0 (Option (Option S))) (inputs i a) := by
  classical
  let J := factors c
  let sn := StableArity.double_option_iff.mpr s
  let w (i : ι) (x : TautologicalStratum 0 (Option (Option S))) :=
    project D E (h i) * J.stratumCoefficient x (inputs i a)
  let v (x : TautologicalStratum 1 S) := J.stratumCoefficient x a
  have tails (t : Tail S) : ∑ i, w i (sameSide t) =
      v ((EllipticDivisorIndex.tail t).presentation.source s) := by
    exact GiventalHandleRetainedCoefficients.same_side c (by decide)
      (by simp only [StableArity, Fintype.card_option]; omega)
      (by simp only [StableArity, Fintype.card_option, Fintype.card_coe]; have := t.property; omega)
      (tailEquiv t.val) a
  have lower (i : ι) :
      J.graphClass (fun x ↦ out (project D E (h i) * x)) 0 (Z 0 _) (inputs i a) =
        out (w i (fundamental 0 _ sn)) • (1 : C.H 0 (Option (Option S))) +
        out (w i (kappaGenerator 0 _ sn 1)) • P.kappa U 0 _ sn 1 +
        (∑ j : S, out (w i (oneVertex 0 _ sn 0 (Pi.single (some (some j)) 1))) •
          P.psi 0 _ sn (some (some j))) +
        ∑ t : Tail S, out (w i (sameSide t)) •
          (EllipticDivisorIndex.tail t).presentation.onHandle U F P s := by
    rw [GiventalEllipticHandleLower.lower U F N P Z s n e cutGeom J
      (fun x ↦ out (project D E (h i) * x)) (inputs i a)]
    dsimp only
    rw [add_assoc (_ + _ + _ + _)]
    apply (add_eq_left).mpr
    exact cancel_color c (by decide) s geom.gluing P geom.forgetPsi geom.tailPsi n e out i a
  rw [GiventalEllipticHandleEvaluation.upper U F N P Z s geom J out a]
  dsimp only
  conv_rhs =>
    arg 2
    ext i
    rw [lower i]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · exact collect out _ (GiventalHandleRetainedCoefficients.fundamental c s a) _
      · exact collect out _ (GiventalHandleRetainedCoefficients.kappa_one c (by decide) s a) _
    · rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
      exact Finset.sum_congr rfl fun j _ ↦
        collect out _ (GiventalHandleRetainedCoefficients.old_psi c (by decide) s j a) _
  · rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    exact Finset.sum_congr rfl fun t _ ↦ collect out _ (tails t) _

end AxiomaticGW.GKM.GiventalEllipticHandleSewing
