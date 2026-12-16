/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailCrossing
public import AxiomaticGW.GKM.GiventalRationalTailTranslation

/-! # Crossed pullbacks of decorated rational-tail terms

An arbitrary class on the main vertex and a polynomial in all labelled
cotangents and positive kappa classes on its rational tail extend independently.
Projection expresses their raw pushforward as a multiple of the bare divisor.
This gives vanishing on an incompatible separating cut in either submitted order.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRationalTailDecoratedCrossing
open GiventalRationalTailRestriction GiventalRationalTailDecorations PsiBoundaryExpansion
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    {N : NonseparatingPushforward C I} (P : PsiClasses C) (B : GluingForgetfulCompatibility F N)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) {d g h : ℕ} {M T S V : Type}
    [Fintype M] [Fintype T] [Fintype S] [Fintype V]

/-- Transport the genus and submitted labels of a raw gluing with the rational vertex first. -/
def fromTailFirst (m : StableArity d (Option M)) (k : StableArity 0 (Option T)) (q : T ⊕ M ≃ S) :
    C.H (0 + d) (T ⊕ M) ≃ₐ[K] C.H d S :=
  (EvenGradedAlgebra.congr (congrArg (fun j ↦ C.H j (T ⊕ M)) (Nat.zero_add d))).trans
    (C.rename d _ _ ((Nat.zero_add d) ▸ k.separating m)
      ((StableArity.equiv q).mp ((Nat.zero_add d) ▸ k.separating m)) q)

private theorem exchange_push (m : StableArity d (Option M)) (k : StableArity 0 (Option T))
    (z : C.H 0 (Option T) ⊗[K] C.H d (Option M)) :
    fromTailFirst m k (Equiv.sumComm T M) (F.push 0 d T M k m z) =
      F.push d 0 M T m k (TensorProduct.comm K _ _ z) :=
  (F.push_swap 0 d T M k m z).symm

include B Q Kψ hK H in
/-- After any submitted relabelling the raw independently decorated gluing is
an ambient multiple of the undecorated divisor, before restricting to a cut. -/
theorem ambient_multiple (m : StableArity d (Option M)) (k : StableArity 0 (Option T))
    (q : M ⊕ T ≃ S) (a : C.H d (Option M)) (w : MvPolynomial (Option T ⊕ ℕ+) K) :
    ∃ x : C.H d S,
      C.rename d _ _ (m.separating k) ((StableArity.equiv q).mp (m.separating k)) q
        (F.push d 0 M T m k (a ⊗ₜ[K] evaluate U P k w)) = x * divisor F m k q := by
  obtain ⟨tail, ht⟩ := extension U F P B Q Kψ hK H k m
  obtain ⟨main, hm⟩ := GiventalRationalBoundaryLifts.main_extension H k m
  let x := tail w * main a
  have hx : C.separating 0 d T M k m x = evaluate U P k w ⊗ₜ[K] a := by
    rw [show x = tail w * main a from rfl, map_mul, ht, hm, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  have proj := F.projection_formula 0 d T M k m x 1
  rw [hx, mul_one, Algebra.TensorProduct.one_def] at proj
  let swap := fromTailFirst (C := C) m k (Equiv.sumComm T M)
  have hp := congrArg swap proj
  change swap (F.push 0 d T M k m _) = swap (_ * _) at hp
  rw [map_mul] at hp
  simp only [swap, exchange_push, TensorProduct.comm_tmul] at hp
  let label := C.rename d _ _ (m.separating k) ((StableArity.equiv q).mp (m.separating k)) q
  refine ⟨label (swap x), ?_⟩
  simpa only [divisor, label, swap, map_mul] using congrArg label hp

section Cut
variable (l : StableArity g (Option S)) (r : StableArity h (Option V))
    (m : StableArity (g + h) (Option M)) (k : StableArity 0 (Option T))

include B Q Kψ hK H in
/-- The crossed pullback vanishes for arbitrary main classes and independent
tail polynomials, with the main vertex first in the submitted gluing. -/
theorem vanishing (q : M ⊕ T ≃ S ⊕ V) (a : C.H (g + h) (Option M))
    (w : MvPolynomial (Option T ⊕ ℕ+) K)
    (xl : ∃ t s, q (.inr t) = .inl s) (xr : ∃ t v, q (.inr t) = .inr v)
    (ml : 0 < g ∨ ∃ i s, q (.inl i) = .inl s) (mr : 0 < h ∨ ∃ i v, q (.inl i) = .inr v) :
    C.separating g h S V l r
      (C.rename (g + h) _ _ (m.separating k) (l.separating r) q
        (F.push (g + h) 0 M T m k (a ⊗ₜ[K] evaluate U P k w))) = 0 := by
  obtain ⟨x, hx⟩ := ambient_multiple U F P B Q Kψ hK H m k q a w
  rw [hx, map_mul, GiventalRationalTailCrossing.vanishing_of_labels F B P Kψ hK H
    l r m k q xl xr ml mr, mul_zero]

include B Q Kψ hK H in
/-- The same conclusion for a submitted tail-first graph and its literal labels. -/
theorem vanishing_tail_first (q : T ⊕ M ≃ S ⊕ V) (w : MvPolynomial (Option T ⊕ ℕ+) K)
    (a : C.H (g + h) (Option M))
    (xl : ∃ t s, q (.inl t) = .inl s) (xr : ∃ t v, q (.inl t) = .inr v)
    (ml : 0 < g ∨ ∃ i s, q (.inr i) = .inl s) (mr : 0 < h ∨ ∃ i v, q (.inr i) = .inr v) :
    C.separating g h S V l r (fromTailFirst m k q
      (F.push 0 (g + h) T M k m (evaluate U P k w ⊗ₜ[K] a))) = 0 := by
  let p := (Equiv.sumComm M T).trans q
  let z := evaluate U P k w ⊗ₜ[K] a
  have hv := vanishing U F P B Q Kψ hK H l r m k p a w xl xr ml mr
  have hs := exchange_push F m k z
  rw [TensorProduct.comm_tmul] at hs
  rw [← hs] at hv
  have eq : (Equiv.sumComm T M).trans p = q := by ext (t | i) <;> rfl
  simp only [fromTailFirst, AlgEquiv.trans_apply] at hv
  rw [← AlgEquiv.trans_apply, ← C.rename_trans, eq] at hv
  exact hv

end Cut

section Packet
open GiventalNovikovJet GiventalNovikovEdge GiventalRationalTailTranslation
variable {Dg A ι : Type*} [AddCancelCommMonoid Dg] [DecidableEq Dg] [CommRing A] [Algebra ℚ A]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Dg} {E n : ℕ}
    {metric inverseMetric : ι → NovikovSeries D A} {cal : ℕ → Matrix ι ι (NovikovSeries D A)}
    {shift : ℕ → ι → NovikovSeries D A}
local instance : Algebra ℚ (Coefficients D A E) := rationalAlgebra D A E
variable {C' : StableCurveCohomology (Coefficients D A E)} {I' : StableCurveIntegration C'}
    (U' : ForgetfulPushforward C' I') (F' : SeparatingPushforward C' I')
    {N' : NonseparatingPushforward C' I'} (P' : PsiClasses C')
    (B' : GluingForgetfulCompatibility F' N') (Q' : ForgetfulSquareCompatibility U' F')
    (K' : PsiForgetFormula P') (hK' : TailCompatible K' F' N') (H' : TailForgetCompatible C')

include B' Q' K' hK' H' in
/-- The crossed term vanishes colour by colour with both translated metric-weighted
vertices and the packet's edge coefficient at the two submitted flag powers. -/
theorem packet_term (c : Certified D E n metric inverseMetric cal shift) (i j : ι)
    (l : StableArity g (Option S)) (r : StableArity h (Option V))
    (m : StableArity (g + h) (Option M)) (k : StableArity 0 (Option T)) (q : M ⊕ T ≃ S ⊕ V)
    (p : Option M → ℕ) (b : Option T → ℕ)
    (xl : ∃ t s, q (.inr t) = .inl s) (xr : ∃ t v, q (.inr t) = .inr v)
    (ml : 0 < g ∨ ∃ a s, q (.inl a) = .inl s) (mr : 0 < h ∨ ∃ a v, q (.inl a) = .inr v) :
    let z := packetVertex U' P' c i m p ⊗ₜ[Coefficients D A E] packetVertex U' P' c j k b
    let edge := (GiventalNovikovGraphAction.factors c).edge (p none) (b none) i j
    C'.separating g h S V l r
      (edge • C'.rename (g + h) _ _ (m.separating k) (l.separating r) q
        (F'.push (g + h) 0 M T m k z)) = 0 := by
  dsimp only
  rw [map_smul]
  have hv := vanishing U' F' P' B' Q' K' hK' H' l r m k q (packetVertex U' P' c i m p)
    ((GiventalNovikovGraphAction.factors c).vertex j 0 0 •
      tailPolynomial (fun x ↦ project D E (shift x j)) b) xl xr ml mr
  simp only [map_smul, evaluate_tailPolynomial U' F' N' P' Q' K' hK' H'] at hv
  exact (congrArg ((GiventalNovikovGraphAction.factors c).edge (p none) (b none) i j • ·) hv).trans
    (smul_zero _)

end Packet
end AxiomaticGW.GKM.GiventalRationalTailDecoratedCrossing
