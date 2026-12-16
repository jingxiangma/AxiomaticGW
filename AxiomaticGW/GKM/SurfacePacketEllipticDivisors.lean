/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticDivisorShapes
public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalNovikovDivisorWeights
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometry
public import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # The tested handle restriction of a genus-one moving packet

On the ordered rational normalization, one degree below the top, a packet
sees the fundamental coefficient and all its divisors. The four divisor types
evaluate to kappa one, the same labelled cotangent, zero for the raw elliptic
loop, or the transverse rational tail with both node markings on its complement.
Divisor orbits are summed once, irrespective of their labelled presentations. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticDivisorShapes

open GiventalNodeFactorization GiventalRationalTailRestriction TautologicalStratum
open PsiBoundaryExpansion

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) {S : Type} [Fintype S]

/-- The four divisor images on the ordered rational normalization. -/
def EllipticDivisor.onHandle (s : StableArity 1 S) :
    EllipticDivisor S → C.H 0 (Option (Option S))
  | .kappa => P.kappa U 0 _ (StableArity.double_option_iff.mpr s) 1
  | .psi i => P.psi 0 _ (StableArity.double_option_iff.mpr s) (some (some i))
  | .loop => 0
  | @EllipticDivisor.tail _ M T _ _ h k e =>
    divisor F (g := 0) (M := Option (Option M)) (T := T)
      (StableArity.double_option_iff.mpr h) k (cutLabels e)

/-- Geometric inputs for evaluating genus-one divisors on the ordered handle.
The gluing, forgetful and cotangent laws belong to the stable-curve model.
The remaining fields specify how its raw strata are realized. -/
structure HandleDivisorRealization
    (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (s : StableArity 1 S) where
  gluing : GluingForgetfulCompatibility F N
  square : ForgetfulSquareCompatibility U F
  forgetPsi : PsiForgetFormula P
  tailPsi : TailCompatible forgetPsi F N
  tailForget : TailForgetCompatible C
  kappa : (Z 1 S).KappaForgetfulCompatible (Z 1 (Option S)) U s 1
  psi : (Z 1 S).LegPsiCompatible P s
  newPsi : (Z 1 (Option S)).LegPsiCompatible P s.option
  one : (Z 1 S).map (StrataModule.basis (fundamental 1 S s)) = 1
  newOne : (Z 1 (Option S)).map (StrataModule.basis (fundamental 1 _ s.option)) = 1
  cutOne : (Z 0 (Option (Option S))).map (StrataModule.basis
    (fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1
  loop : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s
  tail : ∀ {M T : Type} [Fintype M] [Fintype T] (h : StableArity 1 (Option M))
    (k : StableArity 0 (Option T)) (e : M ⊕ T ≃ S), ((bridge h k).relabel e).Compatible Z F N

variable (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N P Z s)

include geom in
/-- The geometric pullback of any labelled presentation is its explicit class on
the normalization. Only the ambient raw strata need realization compatibility. -/
theorem EllipticDivisor.pullback_source (d : EllipticDivisor S) :
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis (d.source s))) =
      d.onHandle U F P s := by
  classical
  cases d with
  | kappa =>
    change C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis (kappaGenerator 1 S s 1))) = _
    rw [(Z 1 S).map_kappaGenerator (Z 1 _) U P s 1 geom.kappa geom.newPsi geom.newOne]
    exact GiventalEllipticTwoGeometry.elliptic_kappa N P geom.square geom.forgetPsi geom.tailPsi
      geom.tailForget s 1 (by decide)
  | psi i =>
    have e := (Z 1 S).map_addLegPsi_single P s geom.psi (fundamental 1 S s) i 1
    rw [geom.one, one_mul, pow_one] at e
    have hv : (Z 1 S).map (StrataModule.basis ((EllipticDivisor.psi i).source s)) =
        P.psi 1 S s i := by
      have he : Pi.single i (1 : ℕ) = (fun t ↦ if t = i then 1 else 0) := by
        funext t
        by_cases hi : t = i
        · subst t
          simp only [Pi.single_eq_same, if_pos]
        · simp only [Pi.single_eq_of_ne hi, if_neg hi]
      simpa only [EllipticDivisor.source, fundamental, addLegPsi_oneVertex, ← Pi.zero_def,
        zero_add, he] using e
    rw [hv, P.nonseparating_psi]
    rfl
  | loop =>
    exact GiventalNonseparatingDivisors.elliptic_loop_stratum geom.gluing s _ _
      geom.cutOne geom.loop
  | tail h k e =>
    change C.nonseparating 0 S s
      ((Z 1 S).map (StrataModule.basis (((bridge h k).relabel e).stratum))) = _
    rw [GluingExpression.map_stratum_eq_classValue Z F N _ (geom.tail h k e)]
    exact nonseparating_divisor F geom.gluing P geom.forgetPsi geom.tailPsi h k e

open Classical in
/-- Read the divisor orbit on the rational normalization, counting the original
graph orbit once. The value on an orbit is independent of its presentation by
`EllipticDivisor.pullback_source`. -/
def cutDivisor (s : StableArity 1 S) (x : TautologicalStratum 1 S) : C.H 0 (Option (Option S)) :=
  if h : x.codimension = 1 then ((exists_source s x h).choose).onHandle U F P s else 0

include geom in
theorem pullback_divisor (x : TautologicalStratum 1 S) (hx : x.codimension = 1) :
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) = cutDivisor U F P s x := by
  rw [cutDivisor, dif_pos hx]
  let d := (exists_source s x hx).choose
  have e : d.source s = x := (exists_source s x hx).choose_spec
  exact (congrArg (fun t ↦ C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis t))) e.symm).trans
    (d.pullback_source U F N P Z s geom)

end AxiomaticGW.GKM.GiventalEllipticDivisorShapes


namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovEdge GiventalNovikovGraphAction GiventalNovikovJet
open GiventalDivisorStrata GiventalEllipticDivisorShapes GiventalNodeFactorization
open TautologicalStratum PsiBoundaryExpansion

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P₀ Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P₀ Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : B) (hb : β ∈ D.bounded E) (order : 1 ≤ n)
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) {S : Type} [Fintype S]
variable (Z : (j : ℕ) → (V : Type) → [Fintype V] → StrataRealization C j V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N P Z s)

local instance ellipticDivisorAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include geom order in
/-- Evaluate the handle restriction of the entire submitted surface packet
against a homogeneous test of degree at least one below the dimension of the
normalization. The full Novikov product is formed before taking its coefficient.
No pairing nondegeneracy or boundary value of the submitted theory is required. -/
theorem surface_elliptic_handle_divisors (a : S → ι → NovikovSeries D K) {q : ℕ}
    (z : C.H 0 (Option (Option S))) (hz : z ∈ (C.H 0 (Option (Option S))).degree q)
    (hd : StableArity.dimension 0 (Option (Option S)) ≤ q + 1) :
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) * z =
      frame.surfaceTermWeight c β hb (fundamental 1 S s) a • z +
        ∑ x ∈ divisors S 1, frame.surfaceTermWeight c β hb x a • (cutDivisor U F P s x * z) := by
  classical
  let f := (LinearMap.mulRight K z).comp (C.nonseparating 0 S s).toLinearMap
  let ins := fun j ↦ P₀ *ᵥ a j
  have cut := GiventalBoundaryPrecision.map_truncate (factors c) order (coeffAt ⟨β, hb⟩)
    (Z 1 S) ins f (fun d high y hy ↦
      C.eq_zero_of_dimension_lt 0 _ (StableArity.double_option_iff.mpr s) _ _
        (SetLike.mul_mem_graded (C.nonseparating_degree 0 S s d y hy) hz) (by omega))
  change f ((factors c).graphClass _ 1 (Z 1 S) ins) = _
  rw [cut, graphClass_one _ _ _ s, map_add, map_sum, map_smul, geom.one]
  apply congrArg₂ (· + ·)
  · rw [(factors c).truncate_stratumCoefficient order _ ((fundamental_codimension ..).trans_le
      (Nat.zero_le 1))]
    change _ • (C.nonseparating 0 S s 1 * z) = _
    rw [map_one, one_mul]
    rfl
  · apply Finset.sum_congr rfl
    intro x hx
    have deg : x.codimension = 1 := (codimension_eq_one_iff s x).mpr ((mem_divisors s x).mp hx)
    rw [map_smul, (factors c).truncate_stratumCoefficient order x deg.le]
    change _ • (C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) * z) = _
    rw [pullback_divisor U F N P Z s geom x deg]
    rfl

include geom order in
/-- For a cotangent test exactly one degree below the top, integration removes
the fundamental term as well. Both node powers and every old power stay labelled. -/
theorem surface_elliptic_handle_pair (a : S → ι → NovikovSeries D K)
    (powers : Option (Option S) → ℕ)
    (hd : (∑ j, powers j) + 1 = StableArity.dimension 0 (Option (Option S))) :
    let r := StableArity.double_option_iff.mpr s
    let z := P.monomial 0 _ r powers
    I.integrate 0 _ r (C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) * z) =
      ∑ x ∈ divisors S 1, frame.surfaceTermWeight c β hb x a *
        I.integrate 0 _ r (cutDivisor U F P s x * z) := by
  classical
  dsimp only
  have hz := P.monomial_degree 0 _ (StableArity.double_option_iff.mpr s) powers
  rw [frame.surface_elliptic_handle_divisors c β hb order U F N P Z s geom a _ hz hd.ge,
    map_add, map_sum, map_smul,
    I.integrate_of_degree_ne _ _ _ _ _ hz (by omega), smul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, smul_eq_mul]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
