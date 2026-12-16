/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodalDivisorUnit
public import AxiomaticGW.Tautological.KappaRealization

/-! # Geometric decomposition of the first-order graph packet

The smooth summands of the quotient enumerator are exactly the κ₁ and labelled
ψ corollas. Identifying these orbits permits a flat-unit comparison of the
actual graph sum via the remaining stable nodal placements.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit
open GiventalGraphAction GiventalDivisorStrata TautologicalStratum

variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ}

/-- The κ₁ corolla or the selected labelled ψ corolla. -/
def smoothShape (st : StableArity d S) : Option S → TautologicalStratum d S
  | none => kappaGenerator d S st 1
  | some s => oneVertex d S st 0 (fun t ↦ if t = s then 1 else 0)

/-- Distinct smooth decorations give distinct labelled stratum orbits. -/
theorem smoothShape_injective (st : StableArity d S) :
    Function.Injective (smoothShape st) := by
  intro x y he
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · obtain ⟨i⟩ := Quotient.eq.mp he
    have h := i.legPsiPower_comm y
    change (if y = y then 1 else 0 : ℕ) = 0 at h
    simp only [if_true, one_ne_zero] at h
  · obtain ⟨i⟩ := Quotient.eq.mp he
    have h := i.legPsiPower_comm x
    change (0 : ℕ) = (if x = x then 1 else 0) at h
    simp only [if_true, zero_ne_one] at h
  · obtain ⟨i⟩ := Quotient.eq.mp he
    have h := i.legPsiPower_comm x
    change (if x = y then 1 else 0 : ℕ) = (if x = x then 1 else 0) at h
    by_contra! hne
    have hxy : x ≠ y := fun q ↦ hne (congrArg some q)
    simp only [if_neg hxy, if_true, zero_ne_one] at h

private theorem smooth_orbits (st : StableArity d S) :
    ((divisors S d).filter (fun x ↦ x.edgeCount = 0)) =
      Finset.univ.map ⟨smoothShape st, smoothShape_injective st⟩ := by
  ext x
  rw [Finset.mem_filter, Finset.mem_map, mem_divisors st]
  constructor
  · rintro ⟨hx,he⟩
    cases hx with
    | kappa => exact ⟨none, Finset.mem_univ _, rfl⟩
    | psi _ _ s =>
      refine ⟨some s, Finset.mem_univ _, ?_⟩
      apply congrArg (oneVertex d S st 0)
      funext x
      by_cases h : x = s <;> simp only [h, if_true, if_false]
    | irr l s => exact absurd (show (1 : ℕ) = 0 from he) (by decide)
    | sep l r e s t => exact absurd (show (1 : ℕ) = 0 from he) (by decide)
  · rintro ⟨_|s, _, rfl⟩
    · exact ⟨Shape.kappa .., rfl⟩
    · exact ⟨Shape.psi _ _ s, rfl⟩

variable {A W I K : Type*} [CommRing A] [Algebra ℚ A] [Fintype I] [CommRing K] [Algebra ℚ K]
    {C : StableCurveCohomology K} {Integ : StableCurveIntegration C} {N : ℕ}

/-- The sum over the actual edgeless divisor orbits in the graph-action enumerator
is the geometrically evaluated smooth divisor. Only primitive fundamental, marked
cotangent and one-generator forgetful realization laws are required. -/
theorem smooth_sum (J : Factors N A I W) (out : A → K)
    (st : StableArity d S) (a : S → W) (U : ForgetfulPushforward C Integ) (P : PsiClasses C)
    (Z : StrataRealization C d S) (Z' : StrataRealization C d (Option S))
    (hκ : Z.KappaForgetfulCompatible Z' U st 1) (hψ : Z.LegPsiCompatible P st)
    (hψ' : Z'.LegPsiCompatible P st.option)
    (h₀ : Z.map (StrataModule.basis (fundamental d S st)) = 1)
    (h₀' : Z'.map (StrataModule.basis (fundamental d (Option S) st.option)) = 1) :
    (∑ x ∈ divisors S d with x.edgeCount = 0,
      out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x)) =
      smoothDivisor U P J out st a := by
  rw [smooth_orbits st, Finset.sum_map, Fintype.sum_option]
  change out (kappaWeight J st a) • Z.map (StrataModule.basis (kappaGenerator d S st 1)) + _ = _
  rw [Z.map_kappaGenerator Z' U P st 1 hκ hψ' h₀']
  unfold smoothDivisor
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply congrArg (out (psiWeight J st a s) • ·)
  have h := Z.map_addLegPsi_one P st hψ (fundamental d S st) s
  rw [h₀, one_mul] at h
  change Z.map (StrataModule.basis (oneVertex d S st 0 (fun x ↦ if x = s then 1 else 0))) = _
  have hsingle : Pi.single s (1 : ℕ) = fun x ↦ if x = s then 1 else 0 := by
    funext x
    exact Pi.single_apply _ _ _
  simpa only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add, hsingle] using h


/-- The divisor orbits carrying a node. At codimension one their edge is bare. -/
def nodalDivisors (d : ℕ) (S : Type) [Fintype S] : Finset (TautologicalStratum d S) :=
  (divisors S d).filter (fun x ↦ x.edgeCount ≠ 0)

/-- Evaluate a specified finite set of quotient orbits with their graph-action coefficients. -/
def sector (J : Factors N A I W) (out : A → K) (Z : StrataRealization C d S)
    (a : S → W) (xs : Finset (TautologicalStratum d S)) : C.H d S :=
  ∑ x ∈ xs, out (J.stratumCoefficient x a) • Z.map (StrataModule.basis x)

/-- Splitting the complete first-order graph class at its nodal orbits. -/
theorem graphClass_one_split (J : Factors 1 A I W) (out : A → K)
    (st : StableArity d S) (a : S → W) (U : ForgetfulPushforward C Integ) (P : PsiClasses C)
    (Z : StrataRealization C d S) (Z' : StrataRealization C d (Option S))
    (hκ : Z.KappaForgetfulCompatible Z' U st 1) (hψ : Z.LegPsiCompatible P st)
    (hψ' : Z'.LegPsiCompatible P st.option)
    (h₀ : Z.map (StrataModule.basis (fundamental d S st)) = 1)
    (h₀' : Z'.map (StrataModule.basis (fundamental d (Option S) st.option)) = 1) :
    J.graphClass out d Z a = out (J.stratumCoefficient (fundamental d S st) a) • (1 : C.H d S) +
      smoothDivisor U P J out st a + sector J out Z a (nodalDivisors d S) := by
  rw [graphClass_one J out d st, h₀, ← smooth_sum J out st a U P Z Z' hκ hψ hψ' h₀ h₀',
    sector, nodalDivisors, add_assoc, Finset.sum_filter_add_sum_filter_not]

open GiventalTailSewing PsiBoundaryExpansion

/-- Within the nodal divisor set the collision sector and its set complement
use exactly the two restrictions of the original graph weights. -/
theorem nodal_split (J : Factors N A I W) (out : A → K) (st : StableArity d S)
    (Z : StrataRealization C d (Option S)) (a : Option S → W) :
    sector J out Z a (nodalDivisors d (Option S)) =
      collisionSector J out st Z a +
        sector J out Z a (nodalDivisors d (Option S) \ collisionStrata st) := by
  classical
  have sub : collisionStrata st ⊆ nodalDivisors d (Option S) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨(mem_divisors st.option _).mpr ((codimension_eq_one_iff st.option _).mp ?_), ?_⟩
    · simp only [Function.Embedding.coeFn_mk, tailExpression, GluingExpression.stratum_relabel,
        GluingExpression.stratum_separating, GluingExpression.stratum_fundamental,
        relabel_codimension, separating_codimension, fundamental_codimension, zero_add]
    · exact (show (1 : ℕ) ≠ 0 by decide)
  have aux : sector J out Z a (collisionStrata st) = collisionSector J out st Z a := by
    rw [sector, collisionStrata, Finset.sum_map]
    rfl
  rw [← aux, sector, sector, sector, add_comm, Finset.sum_sdiff sub]

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction

variable {B : Type*} [AddCancelCommMonoid B] [DecidableEq B] [DecidableEq I]
    {D : EffectiveCurveMonoid B} {E : ℕ} {g h : I → NovikovSeries D K}
    {R : ℕ → Matrix I I (NovikovSeries D K)} {T : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- For the actual first-order packet, the entire flat-unit discrepancy is the
difference between pullback of the old one-node sector and the stable marked
one-node sector upstairs. The fundamental, κ, cotangent and unstable rational
tail contributions have already cancelled at every stable arity. -/
theorem graphClass_unit_sub (U : ForgetfulPushforward C Integ) (P : PsiClasses C)
    (F : SeparatingPushforward C Integ) (NS : NonseparatingPushforward C Integ)
    (Q : PsiForgetFormula P) (hψ : TailCompatible Q F NS) (H : TailForgetCompatible C)
    (sq : ForgetfulSquareCompatibility U F) (c : Certified D E 1 g h R T)
    (out : Coefficients D K E →+ K) (st : StableArity d S) (a : S → I → NovikovSeries D K)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (hκ : ∀ (L : Type) [Fintype L] (k : StableArity d L),
      (Z d L).KappaForgetfulCompatible (Z d (Option L)) U k 1)
    (hp : ∀ (L : Type) [Fintype L] (k : StableArity d L), (Z d L).LegPsiCompatible P k)
    (hf : ∀ (L : Type) [Fintype L] (k : StableArity d L),
      (Z d L).map (StrataModule.basis (fundamental d L k)) = 1)
    (hz : ∀ s, (tailExpression d S st s).Compatible Z F NS) :
    let a' : Option S → I → NovikovSeries D K := fun t ↦ Option.elim t 1 a
    C.forget d S st ((factors c).graphClass out d (Z d S) a) -
        (factors c).graphClass out d (Z d (Option S)) a' =
      C.forget d S st (sector (factors c) out (Z d S) a (nodalDivisors d S)) -
        sector (factors c) out (Z d (Option S)) a'
          (nodalDivisors d (Option S) \ collisionStrata st) := by
  intro a'
  have hfund : (factors c).stratumCoefficient (fundamental d (Option S) st.option) a' =
      (factors c).stratumCoefficient (fundamental d S st) a := by
    simp only [Factors.fundamental_coefficient, Fintype.prod_option, a', Option.elim,
      leg_zero c, Pi.one_apply, map_one, one_mul]
  rw [graphClass_one_split _ _ st a U P _ _ (hκ S st) (hp S st) (hp _ st.option)
      (hf S st) (hf _ st.option),
    graphClass_one_split _ _ st.option a' U P _ _ (hκ _ st.option) (hp _ st.option)
      (hp _ st.option.option) (hf _ st.option) (hf _ st.option.option), hfund]
  simp only [map_add, map_smul, map_one]
  rw [forget_smoothDivisor U P F NS Q hψ H sq c le_rfl out st a Z hz,
    nodal_split (factors c) out st _ a']
  dsimp only [a']
  abel

end AxiomaticGW.GKM.GiventalDivisorUnit
