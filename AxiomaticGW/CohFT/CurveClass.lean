/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Coefficients.EffectiveCurveClass
public import AxiomaticGW.CohFT.Transport
public import AxiomaticGW.CohFT.Ancestors

/-! # CohFT classes indexed by an effective curve class

Separating gluing is Novikov convolution. In particular a positive coefficient
cannot be treated in isolation as a CohFT. Working before imposing a dimension
law allows the same interface over localized equivariant coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW

universe u

/-- Ungraded coefficientwise unital CohFT over an effective curve monoid. -/
structure CurveClassCohFT (R V B : Type u) [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] (D : EffectiveCurveMonoid B) (C : StableCurveCohomology R) where
  /-- Common perfect pairing used at the two branches of each node. -/
  pairing : SymmetricPerfectPairing R V
  /-- Flat unit in the state space. -/
  unit : V
  /-- Primary class in a fixed effective curve class. -/
  omega : (g : ℕ) → (S : Type) → [Fintype S] →
    (h : StableArity g S) → B →
      MultilinearMap R (fun _ : S ↦ V) (C.H g S)
  /-- Simultaneous relabelling of markings and inputs. -/
  relabel : ∀ (g : ℕ) (S T : Type) [Fintype S] [Fintype T]
      (hS : StableArity g S) (hT : StableArity g T) (e : S ≃ T) (beta : B),
    (C.rename g S T hS hT e).toLinearMap.compMultilinearMap
        ((omega g S hS beta).domDomCongr e) = omega g T hT beta
  /-- Flat-unit insertion is coefficientwise forgetful pullback. -/
  unit_insert : ∀ (g : ℕ) (S : Type) [Fintype S]
      (h : StableArity g S) (beta : B) (a : S → V),
    omega g (Option S) (StableArity.option h) beta
        (fun | none => unit | some s => a s) =
      C.forget g S h (omega g S h beta a)
  /-- Nonseparating gluing preserves the curve class. -/
  nonseparating : ∀ (g : ℕ) (S : Type) [Fintype S]
      (h : StableArity (g + 1) S) (beta : B),
    pairing.selfContractTarget
        ((omega g (Option (Option S))
          (StableArity.double_option_iff.mpr h) beta).domDomCongr
            (doubleOptionEquiv S)) =
      (C.nonseparating g S h).toLinearMap.compMultilinearMap
        (omega (g + 1) S h beta)
  /-- Separating gluing is convolution over all splittings of the curve class. -/
  separating : ∀ (g₁ g₂ : ℕ) (S T : Type) [Fintype S] [Fintype T]
      (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
      (beta : B),
    (∑ split ∈ D.splittings beta,
      pairing.pairContractTarget
        (omega g₁ (Option S) h₁ split.1)
        (omega g₂ (Option T) h₂ split.2)) =
      (C.separating g₁ g₂ S T h₁ h₂).toLinearMap.compMultilinearMap
        (omega (g₁ + g₂) (S ⊕ T) (StableArity.separating h₁ h₂) beta)
  /-- The beta-zero three-point class with a unit insertion is the metric. -/
  normalization_zero : ∀ a : Fin 2 → V,
    omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two 0
        (fun | none => unit | some i => a i) =
      algebraMap R (C.H 0 (Option (Fin 2))) (pairing.form (a 0) (a 1))
  /-- A positive curve class has zero three-point class after inserting the
  flat unit. -/
  normalization_nonzero : ∀ (beta : B), beta ≠ 0 → ∀ a : Fin 2 → V,
    omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two beta
        (fun | none => unit | some i => a i) = 0

namespace CurveClassCohFT

variable {R V W B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}

/-- The zero coefficient is a full CohFT, since zero has exactly one effective splitting. -/
def zeroCohFT (F : CurveClassCohFT R V B D C) : CohFT R V C where
  pairing := F.pairing
  unit := F.unit
  omega := fun g S _ h ↦ F.omega g S h 0
  relabel := fun g S T _ _ hs ht e ↦ F.relabel g S T hs ht e 0
  unit_insert := fun g S _ h ↦ F.unit_insert g S h 0
  nonseparating := fun g S _ h ↦ F.nonseparating g S h 0
  separating := fun g j S T _ _ hs ht ↦ by
    simpa only [D.splittings_zero, Finset.sum_singleton] using F.separating g j S T hs ht 0
  normalization := F.normalization_zero

/-- Ancestors keep the requested curve class and multiply by stable-curve cotangent classes. -/
def ancestor (F : CurveClassCohFT R V B D C) (P : PsiClasses C) (I : StableCurveIntegration C)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) (k : S → ℕ) :
    MultilinearMap R (fun _ : S ↦ V) R :=
  (I.integrate g S h).compMultilinearMap
    ((CohFT.multiplyPsi P g S h k).compMultilinearMap (F.omega g S h β))

omit [Algebra ℚ R] [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W] in
private theorem map_unit_inputs (e : W ≃ₗ[R] V) (v : V) {S : Type} (a : S → W) :
    (fun i : Option S ↦ e ((fun | none => e.symm v | some s => a s) i)) =
      (fun | none => v | some s => e (a s)) := by
  funext i
  cases i <;> simp only [LinearEquiv.apply_symm_apply]

/-- Pull back the full class family along a change of state coordinates.
Each separating contraction retains both factors of the original curve splitting. -/
def comap (F : CurveClassCohFT R V B D C) (e : W ≃ₗ[R] V) : CurveClassCohFT R W B D C where
  pairing := F.pairing.comap e
  unit := e.symm F.unit
  omega := fun g S _ h β ↦ (F.omega g S h β).compLinearMap (fun _ ↦ e.toLinearMap)
  relabel := by
    intro g S T _ _ hs ht u β
    ext a
    exact congrArg (fun f ↦ f (fun t ↦ e (a t))) (F.relabel g S T hs ht u β)
  unit_insert := by
    intro g S _ h β a
    change F.omega g (Option S) _ β _ = _
    exact (congrArg (F.omega g (Option S) _ β) (map_unit_inputs e F.unit a)).trans
      (F.unit_insert g S h β (fun s ↦ e (a s)))
  nonseparating := by
    intro g S _ h β
    have hr : ((F.omega g (Option (Option S)) (StableArity.double_option_iff.mpr h) β).compLinearMap
        (fun _ ↦ e.toLinearMap)).domDomCongr (doubleOptionEquiv S) =
        ((F.omega g (Option (Option S)) (StableArity.double_option_iff.mpr h) β).domDomCongr
          (doubleOptionEquiv S)).compLinearMap (fun _ ↦ e.toLinearMap) := by ext; rfl
    rw [hr, F.pairing.selfContractTarget_compLinearEquiv, F.nonseparating]
    rfl
  separating := by
    intro g j S T _ _ hs ht β
    ext a
    have h := congrArg (fun f ↦ f (fun t ↦ e (a t))) (F.separating g j S T hs ht β)
    simpa only [_root_.sum_apply, F.pairing.pairContractTarget_compLinearEquiv,
      MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe, LinearMap.compMultilinearMap_apply]
      using h
  normalization_zero := by
    intro a
    refine Eq.trans ?_ (F.normalization_zero (fun s ↦ e (a s)))
    apply congrArg (F.omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two 0)
    funext i
    cases i with
    | none => exact e.apply_symm_apply F.unit
    | some _ => rfl
  normalization_nonzero := by
    intro β hβ a
    refine Eq.trans ?_ (F.normalization_nonzero β hβ (fun s ↦ e (a s)))
    apply congrArg (F.omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two β)
    funext i
    cases i with
    | none => exact e.apply_symm_apply F.unit
    | some _ => rfl

/-- Every labelled ancestor is invariant under transport of its input vectors. -/
theorem comap_ancestor (F : CurveClassCohFT R V B D C) (e : W ≃ₗ[R] V)
    (P : PsiClasses C) (I : StableCurveIntegration C) (g : ℕ) (S : Type) [Fintype S]
    (h : StableArity g S) (β : B) (k : S → ℕ) (a : S → W) :
    (F.comap e).ancestor P I g S h β k a = F.ancestor P I g S h β k (fun s ↦ e (a s)) := rfl

end CurveClassCohFT
end AxiomaticGW
