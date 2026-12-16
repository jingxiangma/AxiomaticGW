/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticSelfPullback
public import AxiomaticGW.GKM.GiventalRefinementGeometricComparison
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness

/-! # Decorated self-intersections of an ordered handle

After applying the elliptic gluing pushforward, a self-restriction with an arbitrary
normalization insertion splits into a signed normal term and the proper pushforwards
from transverse two-edge strata. On the normalization itself, universal-curve
base change gives a recursion in the number of retained markings. For an elliptic loop
stratum all external cotangents and vertex kappa powers factor out, leaving only
the two ordered node powers inside the self-intersection operator. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNodalHandlePullback

open GiventalRefinementGeometricComparison (smoothClass)

open scoped TensorProduct
open GiventalEllipticSelfPullback GiventalNonseparatingDivisors PsiBoundaryExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R]
    {C : StableCurveCohomology R} {I : StableCurveIntegration C}
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    {g : ℕ} {S : Type} [Fintype S]

/-- Restrict a normalization insertion to the ordered two-component split and push
it along its separating gluing map, with the original exterior labels restored. -/
def transverse (F : SeparatingPushforward C I) {T : Type} [Fintype T]
    (q : Split T) (x : C.H 0 T) : C.H 0 T :=
  let relabel := C.rename 0 _ _ (q.hl.separating q.hr)
    ((StableArity.equiv q.labels).mp (q.hl.separating q.hr)) q.labels
  relabel (F.push 0 0 q.left q.right q.hl q.hr
    (C.separating 0 0 q.left q.right q.hl q.hr (relabel.symm x)))

/-- Projecting the split restriction and its gluing recovers intersection
with the raw separating divisor. No graph automorphism factor is taken. -/
theorem transverse_eq_mul {T : Type} [Fintype T] (q : Split T) (x : C.H 0 T) :
    transverse F q x = x * q.value F := by
  let relabel := C.rename 0 _ _ (q.hl.separating q.hr)
    ((StableArity.equiv q.labels).mp (q.hl.separating q.hr)) q.labels
  have hp := F.projection_formula 0 0 q.left q.right q.hl q.hr (relabel.symm x) 1
  rw [mul_one] at hp
  change relabel _ = x * relabel _
  rw [hp, map_mul, AlgEquiv.apply_symm_apply]
  rfl

/-- Intersect the ordered elliptic gluing carrying any normalization class with
the bare ordered gluing. The normal term retains both branch cotangents.
Each transverse term first performs the splitting push with the restricted
insertion, then closes the second edge. Both branch orderings contribute. -/
theorem elliptic_excess_after_push (h : StableArity 1 S) (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (n : ℕ) (e : Old n ≃ S) (x : C.H 0 (Option (Option S))) :
    let sn := StableArity.double_option_iff.mpr h
    N.push 0 S h (C.nonseparating 0 S h (N.push 0 S h x)) =
      -(2 • N.push 0 S h ((P.psi 0 _ sn none + P.psi 0 _ sn (some none)) * x)) +
        ∑ i : Index n, 2 • N.push 0 S h (transverse F (labelled n e i) x) := by
  dsimp only
  have reproj := N.projection_formula 0 S h (N.push 0 S h x) 1
  rw [mul_one] at reproj
  rw [reproj, mul_comm, ← N.projection_formula, raw_self_pullback F h B P K hK n e,
    add_mul, neg_mul, Finset.sum_mul, map_add, map_neg, map_sum]
  simp only [two_nsmul, add_mul, map_add, transverse_eq_mul, mul_comm x]

/-- The raw self-restriction of any elliptic normalization insertion pairs to
zero against every ambient pullback, even for insertions at only one node flag. -/
theorem elliptic_integrate_ambient (B : GluingForgetfulCompatibility F N) (h : StableArity 1 S)
    (x : C.H 0 (Option (Option S))) (a : C.H 1 S) :
    I.integrate 0 _ (StableArity.double_option_iff.mpr h)
      (C.nonseparating 0 S h (N.push 0 S h x) * C.nonseparating 0 S h a) = 0 := by
  rw [← N.integrate_mul_push, mul_comm, N.integrate_mul_push,
    elliptic_irreducible_with_insertion B, zero_mul, map_zero]

/-- Apply handle self-restriction with the newly retained marking first in the
source and target. Relabelling separates it from both ordered gluing flags. -/
def markedSelf (N : NonseparatingPushforward C I) (h : StableArity (g + 1) S) :
    C.H g (Option (Option (Option S))) →ₗ[R] C.H g (Option (Option (Option S))) :=
  (markedPull C h).toLinearMap.comp ((N.push g (Option S) h.option).comp
    (C.rename g _ _ (StableArity.double_option_iff.mpr h).option
      (StableArity.double_option_iff.mpr h.option) (forgetNonseparatingEquiv S).symm).toLinearMap)

/-- Proper universal-curve base change commutes with the full decorated
self-restriction of any handle. -/
theorem markedSelf_forget (B : GluingForgetfulCompatibility F N) (h : StableArity (g + 1) S)
    (x : C.H g (Option (Option S))) :
    markedSelf N h (C.forget g _ (StableArity.double_option_iff.mpr h) x) =
      C.forget g _ (StableArity.double_option_iff.mpr h)
        (C.nonseparating g S h (N.push g S h x)) := by
  change markedPull C h (N.push g (Option S) h.option _) = _
  simp only [AlgEquiv.toLinearMap_apply]
  rw [← B.nonseparating, markedPull_forget]

/-- For a cotangent monomial, the difference upon adding an unpowered marking
is supported on its collisions with the powered flags. Each collision has
coefficient one and lowers just that flag's exponent by one. The formula
holds on the normalization before pushing or integrating. -/
theorem markedSelf_monomial [DecidableEq S] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity (g + 1) S)
    (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr h
    markedSelf N h (P.monomial g _ sn.option (fun s ↦ s.elim 0 d)) =
      C.forget g _ sn (C.nonseparating g S h (N.push g S h (P.monomial g _ sn d))) +
        ∑ s, if d s = 0 then 0 else markedSelf N h
          (tailPush F sn s (P.monomial g _ sn (Function.update d s (d s - 1)))) := by
  dsimp only
  have step := congrArg (markedSelf N h)
    (forget_monomial F N P K hK H (StableArity.double_option_iff.mpr h) d)
  rw [markedSelf_forget B, map_sub, map_sum] at step
  simp only [apply_ite (markedSelf N h), map_zero] at step
  exact (eq_sub_iff_add_eq.mp step).symm

/-- For the two node powers alone there are at most two residual two-edge
terms. A collision at one branch lowers its exponent and preserves the other.
This is a class formula in every genus, with the newly added label first. -/
theorem markedSelf_flag_pair [DecidableEq S] (B : GluingForgetfulCompatibility F N)
    (P : PsiClasses C) (K : PsiForgetFormula P) (hK : TailCompatible K F N)
    (H : TailForgetCompatible C) (h : StableArity (g + 1) S) (a b : ℕ) :
    let sn := StableArity.double_option_iff.mpr h
    let ψ := P.psi g (Option (Option S)) sn
    let ψ' := P.psi g (Option (Option (Option S))) sn.option
    markedSelf N h (ψ' (some none) ^ a * ψ' (some (some none)) ^ b) =
      C.forget g _ sn (C.nonseparating g S h (N.push g S h (ψ none ^ a * ψ (some none) ^ b))) +
        ((if a = 0 then 0 else markedSelf N h
          (tailPush F sn none (ψ none ^ (a - 1) * ψ (some none) ^ b))) +
        (if b = 0 then 0 else markedSelf N h
          (tailPush F sn (some none) (ψ none ^ a * ψ (some none) ^ (b - 1))))) := by
  let d (s : Option (Option S)) := s.elim a (fun t ↦ t.elim b (fun _ ↦ 0))
  have eq := markedSelf_monomial B P K hK H h d
  simp only [d, PsiClasses.monomial, Fintype.prod_option, Fintype.sum_option,
    Function.update_apply, Option.some.injEq, reduceCtorEq,
    Option.elim_none, Option.elim_some, ↓reduceIte, pow_zero, Finset.prod_const_one,
    Finset.sum_const_zero, one_mul, mul_one, add_zero] at eq
  exact eq

section Vertex

variable (U : ForgetfulPushforward C I) (P : PsiClasses C) (Q : ForgetfulSquareCompatibility U F)
    (K : PsiForgetFormula P) (hK : TailCompatible K F N) (H : TailForgetCompatible C)

include Q hK H in
/-- For any decorated elliptic loop, factor out every external cotangent and
positive vertex kappa as an ambient pullback. Only the two actual node powers
remain inside the self-intersection operator, in their given order. -/
theorem elliptic_decorated (h : StableArity 1 S) (κ : ℕ+ →₀ ℕ) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr h
    C.nonseparating 0 S h (N.push 0 S h (smoothClass U P sn κ d)) =
      C.nonseparating 0 S h (smoothClass U P h κ (fun s ↦ d (some (some s)))) *
        C.nonseparating 0 S h (N.push 0 S h
          (P.psi 0 _ sn none ^ d none * P.psi 0 _ sn (some none) ^ d (some none))) := by
  let sn := StableArity.double_option_iff.mpr h
  let a := smoothClass U P h κ (fun s ↦ d (some (some s)))
  let z := P.psi 0 _ sn none ^ d none * P.psi 0 _ sn (some none) ^ d (some none)
  have split : smoothClass U P sn κ d = C.nonseparating 0 S h a * z := by
    have hk (j : ℕ+) := GiventalEllipticTwoGeometry.elliptic_kappa N P Q K hK H h j.val j.pos
    simp only [smoothClass, a, map_mul, Finsupp.prod, map_prod, map_pow, hk,
      PsiClasses.monomial, Fintype.prod_option, P.nonseparating_psi, z]
    ac_rfl
  dsimp only
  rw [split, N.projection_formula, map_mul]

include Q hK H in
/-- The same reduction starting at the actual basis class of a loop with its
vertex kappa powers and a possibly asymmetric cotangent monomial. -/
theorem elliptic_decorated_stratum
    (A : ∀ (V : Type), [Fintype V] → StrataRealization C 0 V)
    (ac : ∀ (V : Type) [Fintype V] (v : StableArity 0 V),
      (A V).CorollaForgetfulCompatible (A (Option V)) U v)
    (ap : ∀ (V : Type) [Fintype V] (v : StableArity 0 V), (A V).LegPsiCompatible P v)
    (a₁ : ∀ (V : Type) [Fintype V] (v : StableArity 0 V),
      (A V).map (StrataModule.basis (TautologicalStratum.fundamental 0 V v)) = 1)
    (Z : StrataRealization C 1 S) (h : StableArity 1 S)
    (hZ : (A (Option (Option S))).NonseparatingCompatible Z N h)
    (κ : ℕ+ →₀ ℕ) (d : Option (Option S) → ℕ) :
    let sn := StableArity.double_option_iff.mpr h
    C.nonseparating 0 S h (Z.map (StrataModule.basis
      (TautologicalStratum.oneVertex 0 _ sn κ d).nonseparating)) =
      C.nonseparating 0 S h (smoothClass U P h κ (fun s ↦ d (some (some s)))) *
        C.nonseparating 0 S h (N.push 0 S h
          (P.psi 0 _ sn none ^ d none * P.psi 0 _ sn (some none) ^ d (some none))) := by
  dsimp only
  rw [hZ, StrataRealization.map_decorated_corolla A U P ac ap a₁ N Q K hK H]
  exact elliptic_decorated U P Q K hK H h κ d

include Q hK H in
/-- Unpowered node flags force the full elliptic self-restriction to vanish,
with arbitrary old cotangent and vertex kappa powers. -/
theorem elliptic_external (B : GluingForgetfulCompatibility F N) (h : StableArity 1 S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    C.nonseparating 0 S h (N.push 0 S h (smoothClass U P (StableArity.double_option_iff.mpr h)
      κ (PsiClasses.nonseparatingPowers d))) = 0 := by
  rw [elliptic_decorated U P Q K hK H]
  simp only [PsiClasses.nonseparatingPowers, pow_zero, one_mul, elliptic_irreducible B, mul_zero]

end Vertex
end AxiomaticGW.GKM.GiventalNodalHandlePullback
