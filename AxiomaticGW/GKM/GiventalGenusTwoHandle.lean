/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodalHandlePullback
public import AxiomaticGW.GKM.Fixtures.LoopSquareGysin

/-! # The raw genus-two handle self-intersection at every marking arity

The one-marked self-Gysin identity is a class identity on the normalization
`Mbar(1,3)`. Its seven terms descend to `Mbar(1,2)` by the section which
attaches the forgotten mark at the first branch. Pulling back this single
class gives the raw irreducible self-restriction for any finite set of markings.
The construction also transports decorations pulled back from the two-branch base.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandle

open PsiBoundaryExpansion
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- Genus two is stable for every set of old markings. -/
theorem stable (S : Type) [Fintype S] : StableArity 2 S := by
  unfold StableArity
  omega

/-- Genus-one normalization with the two ordered branches before the old marks. -/
abbrev Flags (S : Type) := Option (Option S)

/-- Stability of the ordered genus-one normalization. -/
theorem flagsStable (S : Type) [Fintype S] : StableArity 1 (Flags S) :=
  StableArity.double_option_iff.mpr (stable S)

/-- Relabel only the old markings and preserve each ordered branch. -/
def renameOld (C : StableCurveCohomology R) {S T : Type} [Fintype S] [Fintype T]
    (e : S ≃ T) : C.H 1 (Flags S) ≃ₐ[R] C.H 1 (Flags T) :=
  C.rename 1 _ _ (flagsStable S) (flagsStable T) e.optionCongr.optionCongr

/-- Put the newest old marking first, followed by both ordered branches. -/
def newestFirst (C : StableCurveCohomology R) (n : ℕ) :
    C.H 1 (Flags (Fin (n + 1))) ≃ₐ[R] C.H 1 (Option (Flags (Fin n))) :=
  (renameOld C (finSuccEquiv n)).trans
    (C.rename 1 _ _ (flagsStable (Option (Fin n))) (flagsStable (Fin n)).option
      (forgetNonseparatingEquiv (Fin n)))

/-- The universal-curve pullback at the next old marking, with branch labels restored. -/
def addOld (C : StableCurveCohomology R) (n : ℕ) :
    C.H 1 (Flags (Fin n)) →ₐ[R] C.H 1 (Flags (Fin (n + 1))) :=
  (newestFirst C n).symm.toAlgHom.comp (C.forget 1 _ (flagsStable (Fin n)))

/-- Pull a class on the two-branch base to the normalization with `n` numbered old markings. -/
def numberedPull (C : StableCurveCohomology R) :
    (n : ℕ) → C.H 1 (Flags (Fin 0)) →ₐ[R] C.H 1 (Flags (Fin n))
  | 0 => AlgHom.id _ _
  | n + 1 => (addOld C n).comp (numberedPull C n)

/-- Pull back from the two-branch base and restore the given finite label set. -/
def basePull (C : StableCurveCohomology R) (S : Type) [Fintype S] :
    C.H 1 (Flags (Fin 0)) →ₐ[R] C.H 1 (Flags S) :=
  (renameOld C (Fintype.equivFin S).symm).toAlgHom.comp (numberedPull C (Fintype.card S))

private theorem self_rename {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T)
    (x : C.H 1 (Flags S)) :
    C.nonseparating 1 T (stable T) (N.push 1 T (stable T) (renameOld C e x)) =
      renameOld C e (C.nonseparating 1 S (stable S) (N.push 1 S (stable S) x)) := by
  have hp := DFunLike.congr_fun (N.push_rename 1 S T (stable S) (stable T) e) x
  change N.push 1 T _ (renameOld C e x) = C.rename 2 S T _ _ e (N.push 1 S _ x) at hp
  rw [hp]
  exact DFunLike.congr_fun (C.nonseparating_natural 1 S T (stable S) (stable T) e) _

private theorem self_addOld (B : GluingForgetfulCompatibility F N) (n : ℕ)
    (x : C.H 1 (Flags (Fin n))) :
    C.nonseparating 1 _ (stable _) (N.push 1 _ (stable _) (addOld C n x)) =
      addOld C n (C.nonseparating 1 _ (stable _) (N.push 1 _ (stable _) x)) := by
  let e := forgetNonseparatingEquiv (Fin n)
  let f := C.rename 1 _ _ (flagsStable (Option (Fin n))) (flagsStable (Fin n)).option e
  let a := C.forget 1 _ (flagsStable (Fin n)) x
  have hx : renameOld C (finSuccEquiv n) (addOld C n x) =
      C.rename 1 _ _ (flagsStable (Fin n)).option (flagsStable (Option (Fin n))) e.symm a := by
    apply f.injective
    change newestFirst C n ((newestFirst C n).symm a) = _
    rw [AlgEquiv.apply_symm_apply]
    dsimp only [f]
    rw [← AlgEquiv.trans_apply, ← C.rename_trans, Equiv.symm_trans_self, C.rename_refl]
    rfl
  apply (newestFirst C n).injective
  change f (renameOld C (finSuccEquiv n) _) = newestFirst C n ((newestFirst C n).symm _)
  rw [AlgEquiv.apply_symm_apply, ← self_rename, hx]
  exact GiventalNodalHandlePullback.markedSelf_forget B (stable (Fin n)) x

/-- The complete self-intersection operator commutes with pulling any decoration
from the two-branch base. This holds before imposing self-Gysin or integrating. -/
theorem self_basePull (B : GluingForgetfulCompatibility F N) (S : Type) [Fintype S]
    (x : C.H 1 (Flags (Fin 0))) :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) (basePull C S x)) =
      basePull C S (C.nonseparating 1 (Fin 0) (stable _) (N.push 1 (Fin 0) (stable _) x)) := by
  have aux (n : ℕ) : C.nonseparating 1 _ (stable _) (N.push 1 _ (stable _) (numberedPull C n x)) =
      numberedPull C n (C.nonseparating 1 (Fin 0) (stable _) (N.push 1 (Fin 0) (stable _) x)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change C.nonseparating 1 _ _ (N.push 1 _ _ (addOld C n _)) = addOld C n _
      rw [self_addOld B]
      exact congrArg (addOld C n) ih
  change C.nonseparating 1 S _ (N.push 1 S _ (renameOld C _ _)) = renameOld C _ _
  rw [self_rename]
  exact congrArg (renameOld C (Fintype.equivFin S).symm) (aux _)

/-- Restrict to the section with the new marking on the three-point rational
tail at the first branch, then integrate only this three-point factor. -/
def sectionRestriction (I : StableCurveIntegration C) :
    C.H 1 (Flags (Fin 1)) →ₗ[R] C.H 1 (Flags (Fin 0)) :=
  let s : Flags (Fin 0) := none
  let h := flagsStable (Fin 0)
  let f := C.rename 1 _ _ h (tailMainStable h s) (Equiv.optionSubtypeNe s).symm
  f.symm.toLinearMap.comp ((TensorProduct.rid R _).toLinearMap.comp
    (((I.integrate 0 (Option Bool) tailStable).lTensor _).comp
      ((tailRestriction C h s).toLinearMap.comp (newestFirst C 0).toLinearMap)))

/-- The rational-tail section recovers exactly the class before adding the mark. -/
theorem sectionRestriction_addOld (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (x : C.H 1 (Flags (Fin 0))) :
    sectionRestriction I (addOld C 0 x) = x := by
  simp only [sectionRestriction, addOld, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_coe]
  rw [H 1 (Flags (Fin 0)) (flagsStable (Fin 0)) none x, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, vol, one_smul, AlgEquiv.symm_apply_apply]

/-- A single comparison for the bare one-marked handle determines the bare
handle at every arity. This transport needs no assertion about a decorated self-intersection. -/
theorem raw_from_one_mark (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (v : C.H 1 (Flags (Fin 1)))
    (hv : C.nonseparating 1 (Fin 1) (stable _) (N.push 1 (Fin 1) (stable _) 1) = v)
    (S : Type) [Fintype S] :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) 1) =
      basePull C S (sectionRestriction I v) := by
  have h₁ := self_addOld B 0 (1 : C.H 1 (Flags (Fin 0)))
  have hS := self_basePull B S (1 : C.H 1 (Flags (Fin 0)))
  simp only [map_one] at h₁ hS
  exact hS.trans (congrArg (basePull C S) ((sectionRestriction_addOld H vol _).symm.trans
    (congrArg (sectionRestriction I) (h₁.symm.trans hv))))

/-- The decorated genus-two self-Gysin operator on the two-branch base follows
from the one-marked operator by the section. The equality is on `Mbar(1,2)`. -/
theorem self_unmarked (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (x : C.H 1 (Flags (Fin 0))) :
    C.nonseparating 1 (Fin 0) (stable _) (N.push 1 (Fin 0) (stable _) x) =
      sectionRestriction I (LoopSquareGysin.refinementOperator F N P (addOld C 0 x)) := by
  apply (sectionRestriction_addOld H vol _).symm.trans
  apply congrArg (sectionRestriction I)
  exact (self_addOld B 0 x).symm.trans (LoopSquareGysin.selfGysin_apply F N P G _)

/-- Self-restriction with any decoration pulled back from the two-branch base.
The right side transports the seven Gysin terms through the rational-tail section. -/
theorem self_from_one_mark (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (S : Type) [Fintype S]
    (x : C.H 1 (Flags (Fin 0))) :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) (basePull C S x)) =
      basePull C S (sectionRestriction I (LoopSquareGysin.refinementOperator F N P
        (addOld C 0 x))) :=
  (self_basePull B S x).trans (congrArg (basePull C S) (self_unmarked B H vol P G x))

/-- Class-valued excess and transverse formula for the raw irreducible divisor,
including zero old markings. The two excess terms are the negative branch
cotangents from the identity and swap. The remaining five are the double loop
and the four ordered parallel refinements on the one-marked curve. -/
theorem raw_irreducible (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (S : Type) [Fintype S] :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) 1) =
      basePull C S (sectionRestriction I
        (LoopSquareGysin.normalClass P + LoopSquareGysin.normalClass P +
          LoopSquareGysin.doublePush N 1 +
          (LoopSquareGysin.parallelPush F 0 1 + LoopSquareGysin.parallelPush F 0 1) +
          (LoopSquareGysin.parallelPush F 1 1 + LoopSquareGysin.parallelPush F 1 1))) := by
  simpa only [map_one, LoopSquareGysin.refinementOperator_one] using
    self_from_one_mark B H vol P G S 1

/-- All external cotangent insertions are allowed simultaneously. Each is the
pullback of its ambient cotangent line, including when the base decoration is
asymmetric in the two branches. -/
theorem external_descendants (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (S : Type) [Fintype S]
    (d : S → ℕ) (x : C.H 1 (Flags (Fin 0))) :
    let ψ := P.monomial 1 (Flags S) (flagsStable S) (PsiClasses.nonseparatingPowers d)
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) (ψ * basePull C S x)) =
      ψ * basePull C S (sectionRestriction I
        (LoopSquareGysin.refinementOperator F N P (addOld C 0 x))) := by
  dsimp only
  rw [← P.nonseparating_monomial 1 S (stable S) d, N.projection_formula, map_mul,
    self_from_one_mark B H vol P G]

/-- Pull back while retaining the one old marking of the Gysin fixture.
The successive numberings use `finSuccEquiv`, so the retained mark is last. -/
def oneMarkedPull (C : StableCurveCohomology R) :
    (n : ℕ) → C.H 1 (Flags (Fin 1)) →ₐ[R] C.H 1 (Flags (Fin (n + 1)))
  | 0 => AlgHom.id _ _
  | n + 1 => (addOld C (n + 1)).comp (oneMarkedPull C n)

/-- With a retained old mark, arbitrary decorations from the one-marked normalization
use the seven Gysin maps directly. No descent or pairing hypothesis is needed. -/
theorem self_retaining_mark (B : GluingForgetfulCompatibility F N) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (n : ℕ) {S : Type} [Fintype S]
    (e : Fin (n + 1) ≃ S) (x : C.H 1 (Flags (Fin 1))) :
    C.nonseparating 1 S (stable S) (N.push 1 S (stable S) (renameOld C e (oneMarkedPull C n x))) =
      renameOld C e (oneMarkedPull C n (LoopSquareGysin.refinementOperator F N P x)) := by
  have aux (k : ℕ) : C.nonseparating 1 _ (stable _)
      (N.push 1 _ (stable _) (oneMarkedPull C k x)) =
      oneMarkedPull C k (LoopSquareGysin.refinementOperator F N P x) := by
    induction k with
    | zero => exact LoopSquareGysin.selfGysin_apply F N P G x
    | succ k ih =>
      change C.nonseparating 1 _ _ (N.push 1 _ _ (addOld C (k + 1) _)) = addOld C (k + 1) _
      rw [self_addOld B]
      exact congrArg (addOld C (k + 1)) ih
  rw [self_rename, aux]

/-- Apply the genus-two restriction directly to the graph-action loop with its
fundamental vertex, with any additional insertion pulled back from the ambient space. -/
theorem loop_stratum (B : GluingForgetfulCompatibility F N) (H : TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) tailStable 1 = 1) (P : PsiClasses C)
    (G : LoopSquareGysin.SelfGysinCompatible F N P) (S : Type) [Fintype S]
    (A : StrataRealization C 1 (Flags S)) (Z : StrataRealization C 2 S)
    (hA : A.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ (flagsStable S))) = 1)
    (hZ : A.NonseparatingCompatible Z N (stable S)) (a : C.H 2 S) :
    C.nonseparating 1 S (stable S) (a * Z.map (StrataModule.basis
      (GiventalNodeFactorization.loop (flagsStable S)).stratum)) =
      C.nonseparating 1 S (stable S) a * basePull C S
        (sectionRestriction I (LoopSquareGysin.refinementOperator F N P 1)) := by
  change C.nonseparating 1 S _ (a * Z.map (StrataModule.basis
    (TautologicalStratum.fundamental 1 _ (flagsStable S)).nonseparating)) = _
  rw [hZ, hA, map_mul]
  exact congrArg (C.nonseparating 1 S (stable S) a * ·)
    (by simpa only [map_one] using self_from_one_mark B H vol P G S 1)

end AxiomaticGW.GKM.GiventalGenusTwoHandle
