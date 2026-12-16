/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverStabilization
public import AxiomaticGW.Tautological.ForgetfulIntegrals
public import AxiomaticGW.Tautological.ForgetfulKappa
public import AxiomaticGW.CohFT.PsiGluing

/-! # Elliptic Hodge and cotangent volumes through three markings

The raw ordered loop represents the elliptic Hodge line with coefficient
one twenty-fourth. At a top-degree profile a zero power permits a string
reduction. Otherwise each power is one and the dilaton equation applies.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairVolumes
open EquivariantCoefficients PsiBoundaryExpansion
open GenusOnePsi (stableArity)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)
    {S : Type} [Fintype S]

/-- The ordered-loop representative of λ₁ over the equivariant coefficient field. -/
def ellipticBoundary (s : StableArity 1 S) : C.H 1 S :=
  (1 / 24 : Coefficient) • N.push 0 S s 1

/-- Geometric input for forgetting one marking and integrating the ordered
loop. The one-marked cotangent identification follows from the elliptic row. -/
structure Geometry where
  /-- Cotangent pullback with the section divisor correction. -/
  K : PsiForgetFormula P
  /-- Identify the section divisor with the labelled rational tail. -/
  hK : TailCompatible K F N
  /-- Restricting a pullback along the tail recovers the base insertion. -/
  T : TailForgetCompatible C
  /-- Forgetting commutes with gluing the ordered loop. -/
  G : GluingForgetfulCompatibility F N
  /-- Base change and contraction on the resolved two-marking square. -/
  Q : ForgetfulSquareCompatibility U F
  /-- The universal-curve identities supply κ₀ on the one-marked curve. -/
  laws : EllipticCoverStabilization.Laws U P
  /-- The one-marked cotangent agrees with the normalized ordered loop. -/
  hp : P.psi 1 (Fin 1) stableArity 0 = ellipticBoundary N stableArity
  /-- The three-point rational curve has volume one. -/
  vol : I.integrate 0 (Option Bool) tailStable 1 = 1

/-- Numerator in units of 1/24 for one to three elliptic markings.
At three marks the multiplicity doubles unless a single marking carries
all the cotangent degree. -/
def moment (d : S → ℕ) (h : ℕ) : ℕ :=
  if h ≤ 1 ∧ (∑ i, d i) + h = Fintype.card S then
    if Fintype.card S = 3 ∧ ∀ i, d i + h < 3 then 2 else 1
  else 0

variable (L : Geometry U F N P)

/-- Relabelling preserves both the ordered boundary and its normalization. -/
theorem rename {T : Type} [Fintype T] (s : StableArity 1 S) (t : StableArity 1 T)
    (e : S ≃ T) : C.rename 1 S T s t e (ellipticBoundary N s) = ellipticBoundary N t := by
  have eq := congrArg (fun f ↦ f (1 : C.H 0 (Option (Option S)))) (N.push_rename 0 S T s t e)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at eq
  rw [ellipticBoundary, map_smul, ← eq, ellipticBoundary]

/-- The elliptic line descends unchanged along forgetting one marking. -/
theorem forget (G : GluingForgetfulCompatibility F N) (s : StableArity 1 S) :
    C.forget 1 S s (ellipticBoundary N s) = ellipticBoundary N s.option := by
  rw [ellipticBoundary, map_smul, G.nonseparating, map_one, map_one, ellipticBoundary]

/-- The raw pushforward of the fundamental class has codimension one. -/
theorem boundary_degree (s : StableArity 1 S) :
    ellipticBoundary N s ∈ (C.H 1 S).degree 1 :=
  ((C.H 1 S).degree 1).smul_mem _ (N.push_degree 0 S s 0 1 SetLike.GradedOne.one_mem)

/-- Pullback from the one-marked curve kills all higher Hodge powers. -/
theorem square_zero (G : GluingForgetfulCompatibility F N) (s : StableArity 1 S) :
    ellipticBoundary N s ^ 2 = 0 := by
  let st (n : ℕ) : StableArity 1 (Fin (n+1)) := by
    simp only [StableArity, Fintype.card_fin]
    omega
  have ordered (n : ℕ) : ellipticBoundary N (st n) ^ 2 = 0 := by
    induction n with
    | zero =>
      rw [pow_two]
      exact C.eq_zero_of_dimension_lt 1 _ (st 0) 2 _
        (SetLike.mul_mem_graded (boundary_degree N _) (boundary_degree N _)) (by decide)
    | succ n ih =>
      apply (C.rename 1 _ _ (st (n+1)) (st n).option (finSuccEquiv (n+1))).injective
      rw [map_pow, rename, map_zero, ← forget F N G (st n), ← map_pow, ih, map_zero]
  let n := Fintype.card S - 1
  let e : Fin (n+1) ≃ S := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    unfold StableArity at s
    dsimp only [n]
    omega)
  rw [← rename N (st n) s e, ← map_pow, ordered, map_zero]

private def number (s : StableArity 1 S) (d : S → ℕ) (h : ℕ) : Coefficient :=
  I.integrate 1 S s (ellipticBoundary N s ^ h * P.monomial 1 S s d)

private theorem number_rename {T : Type} [Fintype T] (s : StableArity 1 S)
    (t : StableArity 1 T) (e : S ≃ T) (d : T → ℕ) (h : ℕ) :
    number N P s (d ∘ e) h = number N P t d h := by
  rw [number, number, ← I.integrate_rename 1 _ _ s t e, map_mul, map_pow,
    rename, P.rename_monomial_comp]

private theorem moment_rename {T : Type} [Fintype T] (e : S ≃ T) (d : T → ℕ) (h : ℕ) :
    moment (d ∘ e) h = moment d h := by
  have all : (∀ i, (d ∘ e) i + h < 3) ↔ ∀ i, d i + h < 3 :=
    (e.surjective.forall (p := fun i ↦ d i + h < 3)).symm
  simp only [moment, Fintype.card_congr e, all,
    show (∑ i, (d ∘ e) i) = ∑ i, d i from e.sum_comp d]

private def Normalized (s : StableArity 1 S) : Prop :=
  ∀ (d : S → ℕ) (h : ℕ), h ≤ 1 → (∑ i, d i) + h = Fintype.card S →
    number N P s d h = 1 / 24

include L in
private theorem normalized_one : Normalized N P stableArity := by
  have hv : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1 := by
    let e : Option (Option (Fin 1)) ≃ Option Bool := Fintype.equivOfCardEq (by decide)
    rw [← I.integrate_rename 0 _ _ (StableArity.double_option_iff.mpr stableArity)
      tailStable e, map_one, L.vol]
  have vol := EllipticCoverStabilization.cotangent_volume P N L.hp hv
  intro d h hh ht
  simp only [Fin.sum_univ_one, Fintype.card_fin] at ht
  rw [number, ← L.hp]
  simp only [PsiClasses.monomial, Fin.prod_univ_one, ← pow_add, add_comm h, ht, pow_one]
  exact vol

include L in
private theorem reduce (s : StableArity 1 S)
    (lower : Normalized N P s) (hk : P.kappa U 1 S s 0 = (Fintype.card S : C.H 1 S))
    (d : Option S → ℕ) (h : ℕ) (hh : h ≤ 1)
    (ht : (∑ i, d i) + h = Fintype.card (Option S)) (hd : d none ≤ 1) :
    number N P s.option d h =
      ((if d none = 0 then ∑ i : S, if d (some i) = 0 then 0 else 1
        else Fintype.card S : ℕ) : Coefficient) / 24 := by
  classical
  let a (i : S) := d (some i)
  have ha : d = fun i : Option S ↦ i.elim (d none) a := by
    funext i
    cases i <;> rfl
  rw [Fintype.sum_option, Fintype.card_option] at ht
  change d none + (∑ i, a i) + h = _ at ht
  rw [number, ← forget F N L.G s, ← map_pow]
  rw [congrArg (P.monomial 1 (Option S) s.option) ha]
  by_cases dz : d none = 0
  · rw [if_pos dz, dz, string_integral U F N P L.K L.hK L.T L.vol,
      Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← div_eq_mul_inv]
    change (if a i = 0 then 0 else _) = ((if a i = 0 then 0 else 1 : ℕ) : Coefficient) / 24
    by_cases hi : a i = 0
    · rw [if_pos hi, if_pos hi, Nat.cast_zero, zero_div]
    rw [if_neg hi, if_neg hi, Nat.cast_one]
    apply lower _ _ hh
    rw [Finset.sum_update_of_mem (Finset.mem_univ i) a, Finset.sdiff_singleton_eq_erase]
    have := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
    omega
  · have ho : d none = 1 := by omega
    have hm : P.monomial 1 (Option S) s.option (fun i ↦ i.elim 1 a) =
        P.psi 1 _ s.option none * P.monomial 1 _ s.option (fun i ↦ i.elim 0 a) := by
      simp only [PsiClasses.monomial, Fintype.prod_option, Option.elim_none, Option.elim_some,
        pow_one, pow_zero, one_mul]
    rw [if_neg dz, ho, hm, ← mul_assoc, dilaton_integral U F N P L.K L.hK L.T,
      hk, mul_comm _ (Fintype.card S : C.H 1 S), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [← number, lower a h hh (by omega)]
    ring

/-- In a top-degree profile a marking with exponent zero or one can be
placed last. This permits reduction using only string and dilaton. -/
private theorem choose_small {T : Type} [Fintype T] (d : S → ℕ) (h : ℕ)
    (ht : (∑ i, d i) + h = Fintype.card S) (hc : Fintype.card (Option T) = Fintype.card S) :
    ∃ e : Option T ≃ S, (d ∘ e) none ≤ 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, d i ≤ 1 := by
    by_contra! hall
    have hge : (∑ _i : S, 2) ≤ ∑ i, d i := Finset.sum_le_sum fun i _ ↦ hall i
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
    rw [Fintype.card_option] at hc
    omega
  let e := Fintype.equivOfCardEq hc
  exact ⟨e.trans (Equiv.swap (e none) i), by
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.swap_apply_left] using hi⟩

include L in
private theorem kappa_one : P.kappa U 1 (Fin 1) stableArity 0 = 1 := by
  simpa only [PsiClasses.kappa, zero_add, pow_one] using L.laws.new

include L in
private theorem normalized_two (s : StableArity 1 S) (hc : Fintype.card S = 2) :
    Normalized N P s := by
  intro d h hh ht
  obtain ⟨e, he⟩ := choose_small (T := Fin 1) d h ht (by rw [hc]; decide)
  have hk : P.kappa U 1 (Fin 1) stableArity 0 = (Fintype.card (Fin 1) : C.H 1 (Fin 1)) := by
    rw [kappa_one U F N P L, Fintype.card_fin, Nat.cast_one]
  have ht' : (∑ i, (d ∘ e) i) + h = Fintype.card (Option (Fin 1)) := by
    rw [show (∑ i, (d ∘ e) i) = ∑ i, d i from e.sum_comp d, ht, Fintype.card_congr e]
  rw [← number_rename N P stableArity.option s e,
    reduce U F N P L stableArity (normalized_one U F N P L) hk _ _ hh ht' he]
  simp only [Fintype.sum_option, Fin.sum_univ_one, Fintype.card_option, Fintype.card_fin] at ht' ⊢
  split_ifs <;> first | rw [Nat.cast_one] | omega

include L in
private theorem top_three (s : StableArity 1 S) (hc : Fintype.card S = 3)
    (d : S → ℕ) (h : ℕ) (hh : h ≤ 1) (ht : (∑ i, d i) + h = Fintype.card S) :
    number N P s d h = (moment d h : Coefficient) / 24 := by
  obtain ⟨e, he⟩ := choose_small (T := Option (Fin 1)) d h ht (by rw [hc]; decide)
  have hk : P.kappa U 1 (Option (Fin 1)) stableArity.option 0 =
      (Fintype.card (Option (Fin 1)) : C.H 1 (Option (Fin 1))) := by
    have hrec := L.Q.forget_kappa N P L.K L.hK L.T 1 (Fin 1) stableArity 0
    rw [kappa_one U F N P L, map_one, pow_zero] at hrec
    rw [← eq_sub_iff_add_eq.mp hrec, Fintype.card_option, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one]
  have ht' : (∑ i, (d ∘ e) i) + h = Fintype.card (Option (Option (Fin 1))) := by
    rw [show (∑ i, (d ∘ e) i) = ∑ i, d i from e.sum_comp d, ht, Fintype.card_congr e]
  rw [← number_rename N P stableArity.option.option s e,
    reduce U F N P L stableArity.option
      (normalized_two U F N P L stableArity.option (by decide)) hk _ _ hh ht' he,
    ← moment_rename e, moment, if_pos (And.intro hh ht')]
  congr 2
  simp only [Fintype.sum_option, Fin.sum_univ_one, Fintype.card_option, Fintype.card_fin,
    Option.forall, Fin.forall_fin_one, true_and] at ht' ⊢
  split_ifs <;> omega

include L in
/-- Complete labelled table for the elliptic vertex of a primitive two-marked
cover. Arbitrary powers are allowed. Off-dimension insertions and Hodge
powers at least two integrate to zero. -/
theorem integral (s : StableArity 1 S) (d : S → ℕ) (h : ℕ) (hn : Fintype.card S ≤ 3) :
    I.integrate 1 S s (P.monomial 1 S s d * ellipticBoundary N s ^ h) =
      (moment d h : Coefficient) / 24 := by
  by_cases ht : (∑ i, d i) + h = Fintype.card S
  case neg =>
    have hd : ellipticBoundary N s ^ h ∈ (C.H 1 S).degree h := by
      simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded h (boundary_degree N s)
    rw [I.integrate_of_degree_ne 1 S s _ _
      (SetLike.mul_mem_graded (P.monomial_degree _ _ _ _) hd)
      (by unfold StableArity.dimension; omega), moment, if_neg (fun he ↦ ht he.2),
      Nat.cast_zero, zero_div]
  by_cases hh : h ≤ 1
  case neg =>
    have hz : ellipticBoundary N s ^ h = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ h)
      rw [pow_add, square_zero F N L.G, zero_mul]
    rw [hz, mul_zero, map_zero, moment, if_neg (fun he ↦ hh he.1), Nat.cast_zero, zero_div]
  rw [mul_comm, ← number]
  by_cases hc : Fintype.card S = 3
  · exact top_three U F N P L s hc d h hh ht
  rw [moment, if_pos (And.intro hh ht), if_neg (fun he ↦ hc he.1), Nat.cast_one]
  have hc' : Fintype.card S = 1 ∨ Fintype.card S = 2 := by
    unfold StableArity at s
    omega
  rcases hc' with h1 | h2
  · let e : Fin 1 ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_fin, h1])
    rw [← number_rename N P stableArity s e]
    exact normalized_one U F N P L _ _ hh (by
      rw [show (∑ i, (d ∘ e) i) = ∑ i, d i from e.sum_comp d, ht, Fintype.card_congr e])
  · exact normalized_two U F N P L s h2 d h hh ht

end AxiomaticGW.GKM.EllipticPairVolumes
