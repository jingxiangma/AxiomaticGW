/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Basic
public import AxiomaticGW.CohFT.TopologicalPart
public import AxiomaticGW.Linear.BasisContraction
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! # Degree-zero projection of curve-resolved Gromov–Witten classes

Nonseparating sewing preserves the curve class. Separating sewing convolves the
scalar tensors using the two curve classes at the node. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GromovWittenTheory

universe u

variable {R V B : Type u} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}
    (Ω : GromovWittenTheory R V B D C) (Z : ConnectedDegreeZero C)

/-- The scalar projection at a fixed effective curve class. -/
def scalarOmega (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) :
    MultilinearMap R (fun _ : S ↦ V) R :=
  (Z.scalar g S h).toLinearMap.compMultilinearMap (Ω.omega g S h β)

theorem scalarOmega_relabel (g : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (hS : StableArity g S) (hT : StableArity g T) (e : S ≃ T) (β : B) :
    (Ω.scalarOmega Z g S hS β).domDomCongr e = Ω.scalarOmega Z g T hT β := by
  ext a
  have h := congrArg (fun f ↦ f a) (Ω.relabel g S T hS hT e β)
  change C.rename g S T hS hT e (Ω.omega g S hS β (a ∘ e)) = _ at h
  exact (Z.rename_scalar g S T hS hT e _).symm.trans (congrArg (Z.scalar g T hT) h)

theorem scalarOmega_nonseparating (g : ℕ) (S : Type) [Fintype S]
    (h : StableArity (g + 1) S) (β : B) :
    Ω.pairing.selfContract (Ω.scalarOmega Z g (S ⊕ Fin 2) (StableArity.sum_fin_two_iff.mpr h) β) =
      Ω.scalarOmega Z (g + 1) S h β := by
  rw [← Ω.scalarOmega_relabel Z g (Option (Option S)) (S ⊕ Fin 2)
    (StableArity.double_option_iff.mpr h) (StableArity.sum_fin_two_iff.mpr h) (doubleOptionEquiv S)]
  simp only [scalarOmega, LinearMap.compMultilinearMap_domDomCongr]
  rw [← Ω.pairing.selfContractTarget_comp, Ω.nonseparating g S h β]
  ext a
  exact Z.nonseparating_scalar g S h _

theorem scalarOmega_separating (g₁ g₂ : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T)) (β : B) :
    ∑ p ∈ D.splittings β, Ω.pairing.pairContract
      (Ω.scalarOmega Z g₁ (Option S) h₁ p.1) (Ω.scalarOmega Z g₂ (Option T) h₂ p.2) =
      Ω.scalarOmega Z (g₁ + g₂) (S ⊕ T) (StableArity.separating h₁ h₂) β := by
  simp only [scalarOmega, ← Ω.pairing.pairContractTarget_comp_lift]
  ext a
  simp only [sum_apply, LinearMap.compMultilinearMap_apply]
  rw [← map_sum]
  have he := congrArg (fun f ↦ f a) (Ω.separating g₁ g₂ S T h₁ h₂ β)
  simp only [sum_apply, LinearMap.compMultilinearMap_apply] at he
  rw [he]
  exact Z.separating_scalar g₁ g₂ S T h₁ h₂ _

end AxiomaticGW.GromovWittenTheory

namespace AxiomaticGW

/-- A scalar correlator on basis markings with a fixed inverse metric. This
coordinate form allows comparison across coefficient rings after truncation. -/
structure BasisSewing {I R : Type} [Fintype I] [CommRing R] (w : Matrix I I R) where
  /-- Scalar correlator on a labelled family of basis states in a stable genus and arity. -/
  correlator : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S → (S → I) → R
  relabel : ∀ (g : ℕ) (S T : Type) [Fintype S] [Fintype T]
    (hS : StableArity g S) (hT : StableArity g T) (e : S ≃ T) (a : T → I),
    correlator g S hS (a ∘ e) = correlator g T hT a
  nonseparating : ∀ (g : ℕ) (S : Type) [Fintype S] (h : StableArity (g + 1) S) (a : S → I),
    correlator (g + 1) S h a = ∑ i, ∑ j, w i j * correlator g (S ⊕ Fin 2)
      (StableArity.sum_fin_two_iff.mpr h) (Sum.elim a (Fin.cons i (fun _ ↦ j)))
  separating : ∀ (S T : Type) [Fintype S] [Fintype T]
    (hS : StableArity 0 (Option S)) (hT : StableArity 0 (Option T)) (a : S ⊕ T → I),
    correlator 0 (S ⊕ T) (StableArity.separating hS hT) a = ∑ i, ∑ j, w i j *
      (correlator 0 (Option S) hS (Option.elim · i (a ∘ Sum.inl)) *
       correlator 0 (Option T) hT (Option.elim · j (a ∘ Sum.inr)))

namespace BasisSewing

variable {I R : Type} [Fintype I] [CommRing R] {w : Matrix I I R} (F G : BasisSewing w)

private theorem genusZero_eq
    (hthree : ∀ a, F.correlator 0 (Fin 3) StableArity.zero_fin_three a =
      G.correlator 0 (Fin 3) StableArity.zero_fin_three a)
    (S : Type) [Fintype S] (h : StableArity 0 S) (a : S → I) :
    F.correlator 0 S h a = G.correlator 0 S h a := by
  induction hn : Fintype.card S using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have hn3 : 3 ≤ n := by simpa only [StableArity, mul_zero, zero_add, hn] using h
    rcases hn3.eq_or_lt with rfl | hn3
    · let e := (Fintype.equivFinOfCardEq hn).symm
      rw [← F.relabel 0 (Fin 3) S StableArity.zero_fin_three h e,
          ← G.relabel 0 (Fin 3) S StableArity.zero_fin_three h e, hthree]
    · have hr : StableArity 0 (Option (Fin (n - 2))) := by
        simp only [StableArity, mul_zero, Fintype.card_option, Fintype.card_fin, zero_add]
        omega
      let hl := StableArity.zero_option_fin_two
      let e : Fin 2 ⊕ Fin (n - 2) ≃ S := finSumFinEquiv.trans
        ((finCongr (show 2 + (n - 2) = n by omega)).trans (Fintype.equivFinOfCardEq hn).symm)
      rw [← F.relabel 0 _ _ (StableArity.separating hl hr) h e,
          ← G.relabel 0 _ _ (StableArity.separating hl hr) h e,
          F.separating _ _ hl hr, G.separating _ _ hl hr]
      have hleft (b : Option (Fin 2) → I) := ih 3 hn3 (Option (Fin 2)) hl b (by decide)
      have hlt : Fintype.card (Option (Fin (n - 2))) < n := by
        simp only [Fintype.card_option, Fintype.card_fin]
        omega
      have hright (b : Option (Fin (n - 2)) → I) := ih _ hlt (Option (Fin (n - 2))) hr b rfl
      simp only [hleft, hright]

/-- Equality of metric contractions and genus-zero triples gives equality of
all stable scalar correlators on basis insertions. -/
theorem eq_of_three
    (hthree : ∀ a, F.correlator 0 (Fin 3) StableArity.zero_fin_three a =
      G.correlator 0 (Fin 3) StableArity.zero_fin_three a)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → I) :
    F.correlator g S h a = G.correlator g S h a := by
  induction g generalizing S with
  | zero => exact genusZero_eq F G hthree S h a
  | succ g ih => rw [F.nonseparating, G.nonseparating]; simp only [ih]

end BasisSewing

private theorem comp_handle {I V : Type} (b : I → V) {S : Type} (a : S → I) (i j : I) :
    b ∘ Sum.elim a (Fin.cons i (fun _ : Fin 1 ↦ j)) =
      Sum.elim (b ∘ a) (Fin.cons (b i) (fun _ ↦ b j)) := by
  funext s
  cases s with
  | inl s => rfl
  | inr s => fin_cases s <;> rfl

private theorem comp_node {I V : Type} (b : I → V) {S : Type} (a : S → I) (i : I) :
    b ∘ (Option.elim · i a) = (Option.elim · (b i) (b ∘ a)) := by
  funext s
  cases s <;> rfl

variable {I R V : Type} [Fintype I] [DecidableEq I] [CommRing R]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- Coordinate sewing of a scalar TFT in the chosen basis. -/
def TopologicalCohFT.basisSewing (T : TopologicalCohFT R V) (b : Module.Basis I R V)
    (w : Matrix I I R) (hw : T.pairing.form.toMatrix b * w = 1) : BasisSewing w where
  correlator g S _ h a := T.omega g S h (b ∘ a)
  relabel g S U _ _ h h' e a := congrArg (fun f ↦ f (b ∘ a)) (T.relabel g S U h h' e)
  nonseparating g S _ h a := by
    rw [← T.nonseparating, T.pairing.selfContract_eq_basis_sum b w hw]
    simp only [comp_handle]
  separating S U _ _ h h' a := by
    change T.omega (0 + 0) _ _ _ = _
    rw [← T.separating 0 0 S U h h', T.pairing.pairContract_eq_basis_sum b w hw]
    simp only [comp_node, Function.comp_assoc]

namespace GromovWittenTheory

variable {B : Type} [Algebra ℚ R] [AddCancelCommMonoid B]
  {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}
  (Ω : GromovWittenTheory R V B D C) (Z : ConnectedDegreeZero C) (b : Module.Basis I R V)
  (w : Matrix I I R) (hw : Ω.pairing.form.toMatrix b * w = 1)

/-- The scalar GW tensor at the indicated class evaluated on a family of basis markings. -/
def basisScalar (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) (a : S → I) :=
  Ω.scalarOmega Z g S h β (b ∘ a)

include hw in
private theorem basisScalar_handle (g : ℕ) (S : Type) [Fintype S]
    (h : StableArity (g + 1) S) (β : B) (a : S → I) :
    Ω.basisScalar Z b (g + 1) S h β a = ∑ i, ∑ j, w i j *
      Ω.basisScalar Z b g (S ⊕ Fin 2) (StableArity.sum_fin_two_iff.mpr h) β
        (Sum.elim a (Fin.cons i (fun _ ↦ j))) := by
  rw [basisScalar, ← Ω.scalarOmega_nonseparating, Ω.pairing.selfContract_eq_basis_sum b w hw]
  simp only [basisScalar, comp_handle]

include hw in
private theorem basisScalar_split (S T : Type) [Fintype S] [Fintype T]
    (h : StableArity 0 (Option S)) (h' : StableArity 0 (Option T)) (β : B) (a : S ⊕ T → I) :
    Ω.basisScalar Z b 0 (S ⊕ T) (StableArity.separating h h') β a =
      ∑ p ∈ D.splittings β, ∑ i, ∑ j, w i j *
        (Ω.basisScalar Z b 0 (Option S) h p.1 (Option.elim · i (a ∘ Sum.inl)) *
         Ω.basisScalar Z b 0 (Option T) h' p.2 (Option.elim · j (a ∘ Sum.inr))) := by
  change Ω.scalarOmega Z (0 + 0) _ _ β _ = _
  rw [← Ω.scalarOmega_separating Z 0 0 S T h h']
  simp only [sum_apply, Ω.pairing.pairContract_eq_basis_sum b w hw, basisScalar, comp_node,
    Function.comp_assoc]

variable {J : Type} (β : J → B)

/-- The square-zero scalar records the zero curve class and the coefficient of
each selected primitive class, evaluated on base-ring basis insertions. -/
def primitiveScalar (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → I) :
    TrivSqZeroExt R (J → R) :=
  ⟨Ω.basisScalar Z b g S h 0 a, fun d ↦ Ω.basisScalar Z b g S h (β d) a⟩

/-- The curve-resolved GW axioms give the square-zero sewing law on all stable
basis markings as soon as the selected classes have exactly the two primitive splittings. -/
def primitiveSewing [DecidableEq B] (hn : ∀ d, β d ≠ 0)
    (hs : ∀ d, D.splittings (β d) = {(0, β d), (β d, 0)}) :
    BasisSewing ((algebraMap R (TrivSqZeroExt R (J → R))).mapMatrix w) where
  correlator := Ω.primitiveScalar Z b β
  relabel g S T _ _ h h' e a := by
    have he (γ : B) := congrArg (fun f ↦ f (b ∘ a)) (Ω.scalarOmega_relabel Z g S T h h' e γ)
    exact TrivSqZeroExt.ext (he 0) (funext fun d ↦ he (β d))
  nonseparating g S _ h a := by
    apply TrivSqZeroExt.ext
    · simpa only [primitiveScalar, TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_sum,
        TrivSqZeroExt.fst_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.fst_inl]
        using Ω.basisScalar_handle Z b w hw g S h 0 a
    · funext d
      simpa only [primitiveScalar, TrivSqZeroExt.snd_mk, TrivSqZeroExt.snd_sum, Finset.sum_apply,
        TrivSqZeroExt.snd_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero, add_zero,
        Pi.smul_apply, smul_eq_mul]
        using Ω.basisScalar_handle Z b w hw g S h (β d) a
  separating S T _ _ h h' a := by
    classical
    apply TrivSqZeroExt.ext
    · have he := Ω.basisScalar_split Z b w hw S T h h' 0 a
      rw [D.splittings_zero, Finset.sum_singleton] at he
      simpa only [primitiveScalar, TrivSqZeroExt.fst_mk, TrivSqZeroExt.fst_sum,
        TrivSqZeroExt.fst_mul,
        RingHom.mapMatrix_apply, Matrix.map_apply, TrivSqZeroExt.algebraMap_eq_inl,
        TrivSqZeroExt.fst_inl]
        using he
    · funext d
      have hd := Ω.basisScalar_split Z b w hw S T h h' (β d) a
      rw [hs, Finset.sum_insert (by simpa only [Finset.mem_singleton, Prod.mk.injEq] using
        show ¬ (0 = β d ∧ β d = 0) from fun h ↦ hn d h.2), Finset.sum_singleton] at hd
      simp only [primitiveScalar, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_sum,
        Finset.sum_apply, TrivSqZeroExt.snd_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, smul_zero,
        add_zero, Pi.smul_apply, smul_eq_mul, op_smul_eq_smul, Pi.add_apply]
      rw [hd, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

end GromovWittenTheory
end AxiomaticGW
