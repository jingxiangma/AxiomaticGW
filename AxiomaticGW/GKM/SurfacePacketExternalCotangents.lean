/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementExternalPsi
public import AxiomaticGW.GKM.GiventalCutExternalPsi
public import AxiomaticGW.GKM.SurfacePacketEllipticFirstOrder
public import AxiomaticGW.Tautological.ExternalCotangents

/-! # Ordered handle comparisons with arbitrary external cotangents

Every discrepancy factors through the input stratum with the old cotangents
removed. In genus one this leaves only nodal strata with at least two degrees
coming from edges, internal cotangents and vertex κ decorations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementExternalPsi
open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalMarkedExternalPsi

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {S : Type} [Fintype S] {g : ℕ}

/-- The comparison error is linear over monomials in the old cotangent classes;
the two ordered node powers belong to the underlying stratum. -/
theorem handle_difference (s : StableArity (g + 1) S)
    (Z : StrataRealization C (g + 1) S) (A : StrataRealization C g (Option (Option S)))
    (ψ : PsiClasses C) (hp : Z.LegPsiCompatible ψ s)
    (ha : A.LegPsiCompatible ψ (StableArity.double_option_iff.mpr s))
    (x : TautologicalStratum (g + 1) S) (d : S → ℕ) :
    let B := OrderedBoundary.handle s
    let err (y : TautologicalStratum (g + 1) S) :=
      C.nonseparating g S s (Z.map (StrataModule.basis y)) - realize A (extend K (rawBasis y B))
    err (x.addLegPsi d) = err x * ψ.monomial g _ (StableArity.double_option_iff.mpr s)
      (PsiClasses.nonseparatingPowers d) := by
  dsimp only
  rw [Z.map_addLegPsi ψ s hp, map_mul, ψ.nonseparating_monomial, rawBasis_addLegPsi,
    extend_shift, realize_shift A ψ _ ha, sub_mul]

/-- The unique decomposition by the old markings applies to every decorated input. -/
theorem handle_difference_withoutLegPsi (s : StableArity (g + 1) S)
    (Z : StrataRealization C (g + 1) S) (A : StrataRealization C g (Option (Option S)))
    (ψ : PsiClasses C) (hp : Z.LegPsiCompatible ψ s)
    (ha : A.LegPsiCompatible ψ (StableArity.double_option_iff.mpr s))
    (x : TautologicalStratum (g + 1) S) :
    let B := OrderedBoundary.handle s
    let err (y : TautologicalStratum (g + 1) S) :=
      C.nonseparating g S s (Z.map (StrataModule.basis y)) - realize A (extend K (rawBasis y B))
    err x = err x.withoutLegPsi * ψ.monomial g _ (StableArity.double_option_iff.mpr s)
      (PsiClasses.nonseparatingPowers x.legPowers) := by
  simpa only [TautologicalStratum.withoutLegPsi_add] using
    handle_difference s Z A ψ hp ha x.withoutLegPsi x.legPowers

open GiventalEllipticDivisorShapes GiventalEllipticSelfPullback GiventalEllipticTailCut
open GiventalNodeFactorization PsiBoundaryExpansion

variable {I : StableCurveIntegration C} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}

/-- The raw refinement and geometric pullback agree on every elliptic nodal
divisor carrying only cotangents at the external markings, at arbitrary total degree. -/
theorem elliptic_divisor (s : StableArity 1 S) (G : GluingForgetfulCompatibility F N)
    (ψ : PsiClasses C) (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    (hp : (Z 1 S).LegPsiCompatible ψ s)
    (ha : (Z 0 (Option (Option S))).LegPsiCompatible ψ (StableArity.double_option_iff.mpr s))
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (hz : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (j : ℕ) (labels : Old j ≃ S) (hsep : ∀ i, (labelled j labels i).expression.Compatible Z F N)
    (tail : ∀ {M V : Type} [Fintype M] [Fintype V] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S),
      ((bridge h k).relabel e).Compatible Z F N ∧ (cutTail h k e).Compatible Z F N)
    (x : TautologicalStratum 1 S) (he : 0 < x.edgeCount) (hd : x.withoutLegPsi.codimension ≤ 1) :
    C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) =
      realize (Z 0 _) (extend K (rawBasis x (OrderedBoundary.handle s))) := by
  apply sub_eq_zero.mp
  refine (handle_difference_withoutLegPsi s (Z 1 S) (Z 0 _) ψ hp ha x).trans ?_
  dsimp only
  let y := x.withoutLegPsi
  have ne : 0 < y.edgeCount := he.trans_le (le_of_eq x.withoutLegPsi_edgeCount.symm)
  change y.codimension ≤ 1 at hd
  have one : y.codimension = 1 := by
    by_contra! h
    have eq := GiventalGraphAction.Factors.eq_fundamental_of_codimension_zero s y (by omega)
    rw [eq] at ne
    exact (Nat.lt_irrefl 0) ne
  have equal : C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis y)) =
      realize (Z 0 _) (extend K (rawBasis y (OrderedBoundary.handle s))) := by
    obtain ⟨d, eq⟩ := exists_source s y one
    rw [← eq] at ne ⊢
    cases d with
    | kappa => exact False.elim ((Nat.lt_irrefl 0) ne)
    | psi i => exact False.elim ((Nat.lt_irrefl 0) ne)
    | loop =>
      change C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis
        (loop (StableArity.double_option_iff.mpr s)).stratum)) = realize (Z 0 _) (extend K
          (rawBasis (loop (StableArity.double_option_iff.mpr s)).stratum
            (OrderedBoundary.handle s)))
      rw [GiventalEllipticHandleComparison.realize_raw_loop s G ψ Kψ hK Z ha h₁ j labels hsep,
        GiventalNonseparatingDivisors.elliptic_loop_stratum G s _ _ h₁ hz,
        GiventalNonseparatingDivisors.elliptic_irreducible G]
    | tail h k e => exact tail_comparison s h k e G ψ Kψ hK Z (tail h k e).1 (tail h k e).2
  rw [equal, sub_self, zero_mul]

end AxiomaticGW.GKM.GiventalRefinementExternalPsi

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization GiventalEllipticSelfPullback GiventalEllipticDivisorShapes
open GiventalEllipticTailCut PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : Λ) (hb : β ∈ D.bounded E) {S : Type} [Fintype S]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}

variable (U : ForgetfulPushforward C I) (ψ : PsiClasses C)
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (hc : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).CorollaForgetfulCompatible (Z l (Option V)) U s)
    (hp : ∀ l (V : Type) [Fintype V] (s : StableArity l V), (Z l V).LegPsiCompatible ψ s)
    (h₁ : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).map (StrataModule.basis (TautologicalStratum.fundamental l V s)) = 1)
    (s : StableArity 1 S) (hz : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (j : ℕ) (labels : Old j ≃ S)
    (hsep : ∀ i, (labelled j labels i).expression.Compatible Z F N)
    (tail : ∀ {M V : Type} [Fintype M] [Fintype V] (h : StableArity 1 (Option M))
      (k : StableArity 0 (Option V)) (e : M ⊕ V ≃ S),
      ((bridge h k).relabel e).Compatible Z F N ∧ (cutTail h k e).Compatible Z F N)

include Sq hK H G hc hp h₁ hz hsep tail

open GiventalRefinementExternalPsi

open Classical in
/-- The complete finite elliptic packet discrepancy is supported on nodal inputs
whose codimension still exceeds one after erasing the old cotangent powers.
The original weight at the specified curve and insertions multiplies each term. -/
theorem surface_elliptic_handle_internal_remainder (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let L := realize (Z 0 (Option (Option S)))
    let err (x : TautologicalStratum 1 S) :=
      C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) - L (extend K (rawBasis x B))
    let xs := (frame.surfaceBoundaryInputs c β hb 1 (StableArity.dimension 0 (Option (Option S))) a)
      |>.filter (fun x ↦ 0 < x.edgeCount ∧ 1 < x.withoutLegPsi.codimension)
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) -
      L (frame.surfaceBoundaryCurve c β hb 1 a B) =
      ∑ x ∈ xs, frame.surfaceTermWeight c β hb x a • (err x.withoutLegPsi *
        ψ.monomial 0 _ (StableArity.double_option_iff.mpr s)
          (PsiClasses.nonseparatingPowers x.legPowers)) := by
  dsimp only
  rw [frame.surface_elliptic_handle_higher_order c β hb U ψ Sq Kψ hK H G Z hc hp h₁ s hz
    j labels hsep tail a]
  let inputs := frame.surfaceBoundaryInputs c β hb 1 (StableArity.dimension 0 (Option (Option S))) a
  let wide := inputs.filter (fun x ↦ 0 < x.edgeCount ∧ 1 < x.codimension)
  let narrow := inputs.filter (fun x ↦ 0 < x.edgeCount ∧ 1 < x.withoutLegPsi.codimension)
  let err (x : TautologicalStratum 1 S) := C.nonseparating 0 S s ((Z 1 S).map
    (StrataModule.basis x)) - realize (Z 0 _) (extend K (rawBasis x (OrderedBoundary.handle s)))
  calc
    _ = ∑ x ∈ narrow, frame.surfaceTermWeight c β hb x a • err x := by
      symm
      apply Finset.sum_subset (s₂ := wide)
      · intro x hx
        obtain ⟨mem, edge, deg⟩ := Finset.mem_filter.mp hx
        have total := x.withoutLegPsi_codimension
        exact Finset.mem_filter.mpr ⟨mem, edge, by omega⟩
      · intro x hx hno
        obtain ⟨mem, edge, _⟩ := Finset.mem_filter.mp hx
        have hd : x.withoutLegPsi.codimension ≤ 1 := le_of_not_gt fun high ↦
          hno (Finset.mem_filter.mpr ⟨mem, edge, high⟩)
        have eq := elliptic_divisor s G ψ Kψ hK Z (hp 1 _ _) (hp 0 _ _) (h₁ 0 _ _) hz j
          labels hsep tail x edge hd
        simp only [err, eq, sub_self, smul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      exact congrArg (_ • ·)
        (handle_difference_withoutLegPsi s (Z 1 S) (Z 0 _) ψ (hp 1 _ _) (hp 0 _ _) x)

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
