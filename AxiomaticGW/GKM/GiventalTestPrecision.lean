/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalNovikovRestriction
public import AxiomaticGW.GKM.SurfacePacketBoundary

/-! # Precision of tested surface classes

A boundary or integration functional can use a smaller loop jet than the
ambient dimension. Equality of the moving input coefficients on its visible
codimensions suffices, including when the two energy windows differ. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovRestriction
open Matrix GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction GiventalGraphAction

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E F N M p : ℕ}
    {m h m' h' u u' : ι → NovikovSeries D K} {P Q η P' Q' η' : Matrix ι ι (NovikovSeries D K)}
    {R R' : ℕ → Matrix ι ι (NovikovSeries D K)} {T T' : ℕ → ι → NovikovSeries D K}
    {S : Type} [Fintype S] {g : ℕ} {C : StableCurveCohomology K}
    (hEF : E ≤ F)
    (f : GiventalNovikovFrame.Certified D E m P Q η u)
    (f' : GiventalNovikovFrame.Certified D F m' P' Q' η' u')
    (c : Certified D E N m h R T) (c' : Certified D F M m' h' R' T')
    (β : B) (hb : β ∈ D.bounded E) (hN : p ≤ N) (hM : p ≤ M)
    (hg : ∀ i b, b ∈ D.bounded E → m i b = m' i b)
    (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ n ≤ p, ∀ i j b, b ∈ D.bounded E → R n i j b = R' n i j b)
    (hT : ∀ n ≤ p + 1, ∀ i b, b ∈ D.bounded E → T n i b = T' n i b)
    (hP : ∀ i j b, b ∈ D.bounded E → P i j b = P' i j b)
    (a a' : S → ι → NovikovSeries D K) (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b)

local instance testRatAlgebra (e : ℕ) : Algebra ℚ (Coefficients D K e) := rationalAlgebra D K e

include hN hM hg hh hR hT hP ha in
/-- A single supported orbit agrees at the requested full curve class as soon
as both packets and their submitted surface states agree through its codimension. -/
theorem surfaceTermWeight_agree (x : TautologicalStratum g S) (hd : x.codimension ≤ p) :
    f.surfaceTermWeight c β hb x a = f'.surfaceTermWeight c' β (bounded_subset hEF hb) x a' := by
  unfold GiventalNovikovFrame.Certified.surfaceTermWeight
  rw [← coeffAt_restrict hEF β hb, restrict_stratumCoefficient hEF c' x _
    (fun s ↦ P *ᵥ a s) (fun s i b h ↦ (mulVec_agree (a s) (a' s) hP (ha s) i b h).symm)]
  apply congrArg (coeffAt ⟨β, hb⟩)
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ p at hd
    change (if G.1.codimension ≤ N then _ else 0) = (if G.1.codimension ≤ M then _ else 0)
    rw [if_pos (hd.trans hN), if_pos (hd.trans hM)]
    exact coefficient_agree c _ hg hh hR hT G.1 hd _

/-- Two jets at the same retained order give the same finite graph class on every
arity once their input coefficients agree on that window. No stable-dimension
bound is needed to compare the two truncated sums. -/
theorem surfaceClass_at_order (c₂ : Certified D F N m' h' R' T')
    (hg : ∀ i b, b ∈ D.bounded E → m i b = m' i b)
    (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ j ≤ N, ∀ i k b, b ∈ D.bounded E → R j i k b = R' j i k b)
    (hT : ∀ j ≤ N + 1, ∀ i b, b ∈ D.bounded E → T j i b = T' j i b)
    (hP : ∀ i j b, b ∈ D.bounded E → P i j b = P' i j b)
    (a a' : S → ι → NovikovSeries D K) (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b)
    (Z : StrataRealization C g S) :
    f.surfaceClass c β hb g Z a = f'.surfaceClass c₂ β (bounded_subset hEF hb) g Z a' := by
  classical
  change (∑ x ∈ TautologicalStratum.boundedStrata S g N,
    f.surfaceTermWeight c β hb x a • Z.map (StrataModule.basis x)) = _
  apply Finset.sum_congr rfl
  intro x hx
  exact congrArg (· • Z.map (StrataModule.basis x))
    (surfaceTermWeight_agree hEF f f' c c₂ β hb le_rfl le_rfl hg hh hR hT hP a a' ha x
      ((TautologicalStratum.mem_boundedStrata ..).mp hx))

include hN hM hg hh hR hT hP ha in
/-- A linear observation that kills homogeneous classes above `p` agrees on
both packets. The bound can depend on a test class on the normalization. -/
theorem surfaceClass_test_agree {V : Type*} [AddCommMonoid V] [Module K V]
    (Z : StrataRealization C g S) (L : C.H g S →ₗ[K] V)
    (kill : ∀ d > p, ∀ y ∈ (C.H g S).degree d, L y = 0) :
    L (f.surfaceClass c β hb g Z a) = L (f'.surfaceClass c' β (bounded_subset hEF hb) g Z a') := by
  classical
  change L ((factors c).graphClass _ g Z _) = L ((factors c').graphClass _ g Z _)
  rw [GiventalBoundaryPrecision.map_sum_at _ hN _ _ _ L kill,
    GiventalBoundaryPrecision.map_sum_at _ hM _ _ _ L kill]
  apply Finset.sum_congr rfl
  intro x hx
  exact congrArg (fun k : K ↦ k • L (Z.map (StrataModule.basis x)))
    (surfaceTermWeight_agree hEF f f' c c' β hb hN hM hg hh hR hT hP a a' ha x
      ((TautologicalStratum.mem_boundedStrata ..).mp hx))

include hN hM hg hh hR hT hP ha in
/-- On a handle, the marked cotangent powers consume their true degree on the
normalization. The remaining codimension is the required loop precision. -/
theorem handle_monomial_agree {j : ℕ} (s : StableArity (j + 1) S)
    (Z : StrataRealization C (j + 1) S) (ψ : PsiClasses C) (k : Option (Option S) → ℕ)
    (hd : StableArity.dimension j (Option (Option S)) ≤ (∑ t, k t) + p) :
    let z := ψ.monomial j _ (StableArity.double_option_iff.mpr s) k
    C.nonseparating j S s (f.surfaceClass c β hb (j + 1) Z a) * z =
      C.nonseparating j S s (f'.surfaceClass c' β (bounded_subset hEF hb) (j + 1) Z a') * z := by
  dsimp only
  let z := ψ.monomial j _ (StableArity.double_option_iff.mpr s) k
  apply surfaceClass_test_agree hEF f f' c c' β hb hN hM hg hh hR hT hP a a' ha Z
    ((LinearMap.mulRight K z).comp (C.nonseparating j S s).toLinearMap)
  intro d high y hy
  exact C.eq_zero_of_dimension_lt _ _ (StableArity.double_option_iff.mpr s) _ _
    (SetLike.mul_mem_graded (C.nonseparating_degree j S s d y hy) (ψ.monomial_degree _ _ _ k))
    (by omega)

end AxiomaticGW.GKM.GiventalNovikovRestriction
