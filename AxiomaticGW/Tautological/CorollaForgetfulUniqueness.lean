/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.CorollaForgetfulProduct

/-!
# Uniqueness for the positive kappa corolla forgetful recurrence

Retaining every upstairs factor contributes the desired downstairs product
with coefficient one. Every proper retained sub-vector has fewer factors,
even if its merged index coincides with an existing index. Induction counts
factors rather than codimension because the merged terms preserve total weight.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.CorollaForgetful

/-- Evaluate the finite pushforward against a family of downstairs corolla values,
keeping the multiplicity for repeated upstairs indices. -/
def sumValues {M : Type*} [AddCommMonoid M] (α : ℕ+ →₀ ℕ) (b : ℕ+)
    (v : (ℕ+ →₀ ℕ) → M) : M :=
  ∑ β ∈ Finset.Iic α, multiplicity α β • v (β + Finsupp.single (mergedIndex b α β) 1)

private theorem degree_strict {α β : ℕ+ →₀ ℕ} (hle : β ≤ α) (hne : β ≠ α) :
    β.degree < α.degree := by
  obtain ⟨γ, rfl⟩ := le_iff_exists_add.mp hle
  have hp : 0 < γ.degree := Nat.pos_of_ne_zero fun hz ↦
    hne (by rw [(Finsupp.degree_eq_zero_iff γ).mp hz, add_zero])
  rw [map_add]
  omega

/-- Each proper row term is strictly earlier in the induction on the number of
kappa factors. Retaining all factors isolates the desired value without division. -/
theorem eq_top_of_sumValues {M : Type*} [AddCancelCommMonoid M] (α : ℕ+ →₀ ℕ) (b : ℕ+)
    (v w : (ℕ+ →₀ ℕ) → M) (hs : sumValues α b v = sumValues α b w)
    (hl : ∀ δ : ℕ+ →₀ ℕ, δ.degree < α.degree + 1 → v δ = w δ) :
    v (α + Finsupp.single b 1) = w (α + Finsupp.single b 1) := by
  classical
  let row (f : (ℕ+ →₀ ℕ) → M) (β : ℕ+ →₀ ℕ) :=
    multiplicity α β • f (β + Finsupp.single (mergedIndex b α β) 1)
  have ha : α ∈ Finset.Iic α := Finset.mem_Iic.mpr le_rfl
  have rest : ∑ β ∈ (Finset.Iic α).erase α, row v β =
      ∑ β ∈ (Finset.Iic α).erase α, row w β := by
    apply Finset.sum_congr rfl
    intro β hβ
    obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hβ
    have hn := degree_strict (Finset.mem_Iic.mp hle) hne
    apply congrArg (multiplicity α β • ·)
    apply hl
    rw [map_add, Finsupp.degree_single]
    omega
  change (∑ β ∈ Finset.Iic α, row v β) = ∑ β ∈ Finset.Iic α, row w β at hs
  rw [← Finset.add_sum_erase _ (row v) ha, ← Finset.add_sum_erase _ (row w) ha, rest] at hs
  simpa only [row, multiplicity_self, mergedIndex_self, one_smul] using add_right_cancel hs

/-- With arbitrary upstairs kappa powers the distinguished psi insertion acts on
the unique new marking, preserving every existing corolla decoration. -/
theorem source_addLegPsi (g : ℕ) (S : Type) [Fintype S] [DecidableEq S]
    (h : StableArity g S) (α : ℕ+ →₀ ℕ) (b : ℕ+) :
    source g S h α b = (TautologicalStratum.oneVertex g (Option S) h.option α 0).addLegPsi
      (Pi.single none (b.val + 1)) := by
  rw [TautologicalStratum.addLegPsi_oneVertex, zero_add]
  unfold source
  congr 1
  funext t
  cases t with
  | none => exact (Pi.single_eq_same (M := fun _ : Option S ↦ ℕ) none (b.val + 1)).symm
  | some s => exact (Pi.single_eq_of_ne (M := fun _ : Option S ↦ ℕ) (Option.some_ne_none s) _).symm

end AxiomaticGW.CorollaForgetful

namespace AxiomaticGW.StrataRealization

open CorollaForgetful

variable {R : Type*} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} {g : ℕ}
    (A : (S : Type) → [Fintype S] → StrataRealization C g S)
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

attribute [local instance] strataRealizationModule

/-- Uniqueness of downstairs corolla realizations satisfying the finite forgetful
recurrence at all arities. No multiplicativity of the strata realization is assumed. -/
theorem map_corolla_of_push
    (hc : ∀ (S : Type) [Fintype S] (s : StableArity g S),
      (A S).CorollaForgetfulCompatible (A (Option S)) U s)
    (hψ : ∀ (S : Type) [Fintype S] (s : StableArity g S), (A S).LegPsiCompatible P s)
    (h₁ : ∀ (S : Type) [Fintype S] (s : StableArity g S),
      (A S).map (StrataModule.basis (TautologicalStratum.fundamental g S s)) = 1)
    (v : (S : Type) → [Fintype S] → StableArity g S → (ℕ+ →₀ ℕ) → C.H g S)
    (hzero : ∀ (S : Type) [Fintype S] (s : StableArity g S), v S s 0 = 1)
    (hpush : ∀ (S : Type) [Fintype S] (s : StableArity g S) (α : ℕ+ →₀ ℕ) (b : ℕ+),
      U.push g S s (v (Option S) s.option α * P.psi g (Option S) s.option none ^ (b.val + 1)) =
        sumValues α b (v S s))
    (S : Type) [Fintype S] (s : StableArity g S) (δ : ℕ+ →₀ ℕ) :
    (A S).map (StrataModule.basis (TautologicalStratum.oneVertex g S s δ 0)) = v S s δ := by
  classical
  suffices main : ∀ n (δ : ℕ+ →₀ ℕ), δ.degree = n → ∀ (V : Type) [Fintype V] (k : StableArity g V),
      (A V).map (StrataModule.basis (TautologicalStratum.oneVertex g V k δ 0)) = v V k δ from
    main _ δ rfl S s
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro μ hμ V _ k
    by_cases hz : μ = 0
    · subst μ
      exact (h₁ V k).trans (hzero V k).symm
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hz
    have hle : Finsupp.single b 1 ≤ μ :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb))
    obtain ⟨α, rfl⟩ := le_iff_exists_add'.mp hle
    rw [map_add, Finsupp.degree_single] at hμ
    have hup := ih α.degree (by omega) α rfl (Option V) k.option
    let raw (β : ℕ+ →₀ ℕ) :=
      (A V).map (StrataModule.basis (TautologicalStratum.oneVertex g V k β 0))
    apply eq_top_of_sumValues α b raw (v V k)
    · have h := hc V k α b
      rw [source_addLegPsi, (A (Option V)).map_addLegPsi_single P k.option (hψ _ _), hup] at h
      exact (show sumValues α b raw = (A V).map (push g V k α b) by
        simp only [sumValues, raw, push, map_sum, Nat.cast_smul_eq_nsmul, map_nsmul]
        rfl).trans
        (h.trans (hpush V k α b))
    · exact fun β hβ ↦ ih β.degree (hμ ▸ hβ) β rfl V k

section Product
variable (hc : ∀ (S : Type) [Fintype S] (s : StableArity g S),
      (A S).CorollaForgetfulCompatible (A (Option S)) U s)
    (hψ : ∀ (S : Type) [Fintype S] (s : StableArity g S), (A S).LegPsiCompatible P s)
    (h₁ : ∀ (S : Type) [Fintype S] (s : StableArity g S),
      (A S).map (StrataModule.basis (TautologicalStratum.fundamental g S s)) = 1)
    {S : Type} [Fintype S]

include hc hψ h₁ in
/-- Realize all kappa and labelled cotangent decorations on a submitted raw
corolla from its universal forgetful and marking laws. -/
theorem map_decorated_corolla
    {F : SeparatingPushforward C I} (N : NonseparatingPushforward C I)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : PsiBoundaryExpansion.TailCompatible Kψ F N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C)
    (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    (A S).map (StrataModule.basis (TautologicalStratum.oneVertex g S s κ d)) =
      P.monomial g S s d * κ.prod (fun j n ↦ P.kappa U g S s j.val ^ n) := by
  let v (V : Type) [Fintype V] (k : StableArity g V) (α : ℕ+ →₀ ℕ) :=
    α.prod fun j n ↦ P.kappa U g V k j.val ^ n
  have hz (V : Type) [Fintype V] (k : StableArity g V) : v V k 0 = 1 := Finsupp.prod_zero_index
  have hp (V : Type) [Fintype V] (k : StableArity g V) (α : ℕ+ →₀ ℕ) (b : ℕ+) :
      U.push g V k (v (Option V) k.option α * P.psi g (Option V) k.option none ^ (b.val + 1)) =
        sumValues α b (v V k) := by
    rw [sumValues]
    have add (β : ℕ+ →₀ ℕ) (j : ℕ+) : v V k (β + Finsupp.single j 1) =
        v V k β * P.kappa U g V k j.val := by
      dsimp only [v]
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _),
        Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦ P.kappa U g V k j.val ^ n)
          (pow_zero _), pow_one]
    simp only [add]
    exact push_kappa_product U P N Q Kψ hK H k α b
  have h := (A S).map_addLegPsi P s (hψ _ _) (TautologicalStratum.oneVertex _ _ s κ 0) d
  rw [TautologicalStratum.addLegPsi_oneVertex, zero_add,
    map_corolla_of_push A U P hc hψ h₁ v hz hp] at h
  exact h.trans (mul_comm _ _)

end Product

end AxiomaticGW.StrataRealization
