/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.CurveClass
public import AxiomaticGW.GW.Descendants.DegreeZeroComparison
public import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Interpreting a curve-class CohFT in stable-map descendant calculations

The input consists of primary classes and the genus-zero two-point calibration.
Geometric comparison identifies the classes on ordered basis inputs. The finite
reduction below then transfers stable-map powers to stable-curve powers and sums
over positive rational tails. No dimension grading is required to form its answer.
-/

@[expose] public noncomputable section
namespace AxiomaticGW

universe u
variable {R V B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}

/-- Forget the virtual dimension and state grading, retaining all classes and gluing laws. -/
def GromovWittenTheory.toCurveClassCohFT (Ω : GromovWittenTheory R V B D C) :
    CurveClassCohFT R V B D C where
  pairing := Ω.pairing
  unit := Ω.unit
  omega := Ω.omega
  relabel := Ω.relabel
  unit_insert := Ω.unit_insert
  nonseparating := Ω.nonseparating
  separating := Ω.separating
  normalization_zero := Ω.normalization_zero
  normalization_nonzero := Ω.normalization_nonzero

namespace CurveClassCohFT

variable (F : CurveClassCohFT R V B D C) (Ω : GromovWittenTheory R V B D C)

/-- Geometric class identification on every ordered tuple in a specified state basis. -/
def RealizesOnBasis {ι : Type*} (basis : Module.Basis ι R V) : Prop :=
  ∀ (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) (i : S → ι),
    F.omega g S h β (fun s ↦ basis (i s)) = Ω.omega g S h β (fun s ↦ basis (i s))

variable {F Ω} {ι : Type*} {basis : Module.Basis ι R V}

/-- Multilinearity extends the class comparison to arbitrary insertions, including no marks. -/
theorem RealizesOnBasis.classes (H : F.RealizesOnBasis Ω basis)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) :
    F.omega g S h β = Ω.omega g S h β :=
  Module.Basis.ext_multilinear (fun _ ↦ basis) (H g S h β)

/-- Comparison of complete integrated ancestors, with all marked cotangent powers retained. -/
theorem RealizesOnBasis.ancestor (H : F.RealizesOnBasis Ω basis)
    (P : PsiClasses C) (I : StableCurveIntegration C) (g : ℕ) (S : Type) [Fintype S]
    (h : StableArity g S) (β : B) (k : S → ℕ) :
    F.ancestor P I g S h β k = Ω.ancestorInvariant P I g S h β k := by
  unfold CurveClassCohFT.ancestor GromovWittenTheory.ancestorInvariant
    GromovWittenTheory.ancestorClass
  rw [H.classes]

section Reduction

variable {S : Type} [DecidableEq S]
variable (D) (cal : ℕ → B → V →ₗ[R] V)

/-- Transfer one marking. Each rational tail uses its own curve coefficient of the
two-point operator and leaves the other labelled insertions in place. -/
def transferPower (s : S) (next : B → (S → ℕ) → (S → V) → R) :
    ℕ → B → (S → ℕ) → (S → V) → R
  | 0, β, e, a => next β e a
  | k + 1, β, e, a =>
    transferPower s next k β (Function.update e s (e s + 1)) a +
      ∑ split : ↥(D.positiveTailSplittings β), next split.val.1 e
        (Function.update a s (cal (k + 1) split.val.2 (a s)))

/-- Evaluate a mixed query from its integrated ancestors and genus-zero two-point operators. -/
def reduceWith (anc : B → (S → ℕ) → (S → V) → R) :
    List S → B → (S → ℕ) → (S → ℕ) → (S → V) → R
  | [], β, _, e, a => anc β e a
  | s :: marks, β, d, e, a =>
    transferPower D cal s (fun b f v ↦ reduceWith anc marks b (Function.update d s 0) f v)
      (d s) β e a

variable [Fintype S] (F) (P : PsiClasses C) (I : StableCurveIntegration C)

/-- Reduce with ancestors obtained by integrating the class-valued input. -/
def reduce (g : ℕ) (h : StableArity g S) :
    List S → B → (S → ℕ) → (S → ℕ) → (S → V) → R :=
  reduceWith D cal (fun β e a ↦ F.ancestor P I g S h β e a)

theorem reduce_nil (g : ℕ) (h : StableArity g S) (β : B) (d e : S → ℕ) (a : S → V) :
    reduce D F cal P I g h [] β d e a = F.ancestor P I g S h β e a := rfl

theorem reduce_cons (g : ℕ) (h : StableArity g S) (s : S) (marks : List S)
    (β : B) (d e : S → ℕ) (a : S → V) : reduce D F cal P I g h (s :: marks) β d e a =
      transferPower D cal s (fun b f v ↦ reduce D F cal P I g h marks b (Function.update d s 0) f v)
        (d s) β e a := rfl

end Reduction

variable {M : StableMapDescendants Ω} {I : StableCurveIntegration C}
    {U : UnstableDescendantConventions M I} {G : StableMapIntersection U}
    {T : StableMapStabilization G} {P : PsiClasses C}

private theorem transferPower_sound (K : RationalTailIntersection G T P)
    (cal : ℕ → B → V →ₗ[R] V)
    (hcal : ∀ k b, b ≠ 0 → cal (k + 1) b = U.calibrationCoefficient (k + 1) b)
    (g : ℕ)
    {S : Type} [Fintype S] [DecidableEq S] (h : StableArity g S) (s : S) (d : S → ℕ)
    (next : B → (S → ℕ) → (S → V) → R)
    (hn : ∀ β e a, next β e a = M.mixedInvariant P I g S h β (Function.update d s 0) e a)
    (m : ℕ) (β : B) (e : S → ℕ) (a : S → V) :
    transferPower D cal s next m β e a =
      M.mixedInvariant P I g S h β (Function.update d s m) e a := by
  induction m generalizing e with
  | zero => exact hn β e a
  | succ m ih =>
    simp only [transferPower, ih, hn]
    rw [K.mixed_step_at g S h s β m d e a]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro t _
    rw [hcal m t.val.2 ((D.mem_positiveTailSplittings _ _ _).mp t.property).2]

/-- Finite reconstruction on any effective curve monoid from class-valued ancestors
and two-point coefficients identified with the stable-map calibration. -/
theorem reduce_sound (H : F.RealizesOnBasis Ω basis) (K : RationalTailIntersection G T P)
    (cal : ℕ → B → V →ₗ[R] V)
    (hcal : ∀ k b, b ≠ 0 → cal (k + 1) b = U.calibrationCoefficient (k + 1) b)
    (g : ℕ) {S : Type} [Fintype S] [DecidableEq S] (h : StableArity g S)
    (marks : List S) (β : B) (d e : S → ℕ) (a : S → V)
    (complete : ∀ s, s ∉ marks → d s = 0) :
    reduce D F cal P I g h marks β d e a =
      M.mixedInvariant P I g S h β d e a := by
  induction marks generalizing β d e a with
  | nil =>
    have hd : d = 0 := funext fun s ↦ complete s List.not_mem_nil
    simp only [reduce_nil, hd, M.mixedInvariant_zero_descendant, H.ancestor]
  | cons s marks ih =>
    rw [reduce_cons]
    have ht := transferPower_sound K cal hcal g h s d
      (fun b f v ↦ reduce D F cal P I g h marks b (Function.update d s 0) f v)
      (by
        intro b f v
        apply ih
        intro t hmem
        by_cases he : t = s
        · subst t
          exact Function.update_self s 0 d
        · rw [Function.update_of_ne he]
          exact complete t (by simpa only [List.mem_cons, not_or] using And.intro he hmem))
      (d s) β e a
    simpa only [Function.update_eq_self] using ht

/-- An imported two-point calibration can be checked independently on each nonzero
tail class. Its zero curve coefficient and zeroth Taylor coefficient are unused. -/
theorem descendant_eq_reduce (H : F.RealizesOnBasis Ω basis)
    (K : RationalTailIntersection G T P) (cal : ℕ → B → V →ₗ[R] V)
    (hcal : ∀ k b, b ≠ 0 → cal (k + 1) b = U.calibrationCoefficient (k + 1) b)
    (g : ℕ) {S : Type} [Fintype S] [DecidableEq S]
    (h : StableArity g S) (marks : List S) (β : B) (d : S → ℕ) (a : S → V)
    (complete : ∀ s, s ∉ marks → d s = 0) :
    M.invariant I g S h β d a = reduce D F cal P I g h marks β d 0 a := by
  rw [reduce_sound H K cal hcal g h marks β d 0 a complete, M.mixedInvariant_zero_ancestor]

end CurveClassCohFT
end AxiomaticGW
