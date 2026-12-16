/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
public import AxiomaticGW.GKM.GiventalRefinementHandleRealization
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness

/-! # Ordered handle realization of a smooth input stratum

Cut the distinguished loop of each marked output. Its sole vertex retains its
kappa factors and the two half-edge powers now belong to the two new markings.
The ordinary strata realization on this cut agrees with evaluating the
transfer polynomial in the geometric classes on the normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCorollaHandleRealization
open GiventalBoundaryType GiventalNodeOrbits GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalRefinementTerms GiventalRefinementDecoration GiventalRefinementGeometricComparison
open GiventalCorollaMultiplicity GiventalRefinementPacket GiventalNodeFactorization
open GiventalRefinementHandleRealization GiventalCorollaGeometricExpansion PsiBoundaryExpansion
open scoped TensorProduct

variable {g : ℕ} {S : Type} [Fintype S]

/-- The numbered bare incidence used in the smooth-vertex handle formula. -/
abbrev graph (s : StableArity (g + 1) S) := bare (OrderedBoundary.handle s).graph

/-- The cotangent powers on the ordered cut of a smooth loop. -/
def cutPowers (s : StableArity (g + 1) S) (u : Symbol (graph s) →₀ ℕ) :
    Option (Option S) → ℕ :=
  StableGraphCode.cutMark (fun i ↦ u (.leg i)) (fun b ↦ u (.flag ((0 : Fin 1), b)))

/-- Decode a decorated output on the one-loop incidence as the actual smooth
stratum of the normalization. Both new flag powers remain distinct. -/
theorem cut_term (s : StableArity (g + 1) S) (u : Symbol (graph s) →₀ ℕ) :
    let B := OrderedBoundary.handle s
    let κ := (decorate (graph s) u).kappaPower (0 : Fin 1)
    cutStratum g (term (graph s) (B.edge, B.first) u) = some
      (TautologicalStratum.oneVertex g _ (StableArity.double_option_iff.mpr s) κ
        (cutPowers s u)) := by
  let V := decorate (graph s) u
  let t : Flag V := ((0 : Fin 1), 0)
  have conn : V.graph.ConnectedAway t.1 := fun i j ↦ @Subsingleton.elim (Fin 1) _ i j ▸ .refl
  have hg : V.graph.totalGenus = g + 1 :=
    (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus
  dsimp only
  change cutStratum g (Quotient.mk _ ⟨V, t⟩) = _
  rw [cutStratum_mk g V t hg conn]
  apply congrArg some
  let W := orderedCut t conn
  have he : W.graph.edgeCount = 0 := by
    change Fintype.card {j : Fin 1 // j ≠ 0} = 0
    exact Fintype.card_eq_zero_iff.mpr ⟨fun j ↦ j.property (Subsingleton.elim ..)⟩
  apply Quotient.sound
  refine ⟨{
    graphIso := {
      vertexEquiv := Equiv.refl (Fin 1)
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun i _ ↦ Fin.elim0 (finCongr he i)
      genus_comm := fun _ ↦ rfl }
    kappaPower_comm := ?_
    legPsiPower_comm := ?_
    halfEdgePsiPower_comm := fun i _ ↦ Fin.elim0 (finCongr he i) }⟩
  · intro v j
    exact congrArg (fun i : Fin 1 ↦ V.kappaPower i j) (@Subsingleton.elim (Fin 1) _ _ v)
  · rintro (_ | (_ | i)) <;> rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- On an arbitrary decorated output of the canonical loop incidence, evaluating
its individual variables is the normalization corolla's geometric monomial. -/
theorem monomial_cut (s : StableArity (g + 1) S) (u : Symbol (graph s) →₀ ℕ) :
    let κ := (decorate (graph s) u).kappaPower (0 : Fin 1)
    monomial (decorate (graph s) u) (handleValue U P s) =
      smoothClass U P (StableArity.double_option_iff.mpr s) κ (cutPowers s u) := by
  let h := StableArity.double_option_iff.mpr s
  let ψ := P.psi g (Option (Option S)) h
  let prodK := (decorate (graph s) u).kappaPower (0 : Fin 1) |>.prod
    (fun j n ↦ P.kappa U g _ h j.val ^ n)
  change (∏ i : S, ψ (some (some i)) ^ u (.leg i)) *
      (∏ t : Fin 1 × Fin 2, ψ (if t.2 = 0 then none else some none) ^ u (.flag t)) *
      (∏ v : Fin 1, ((decorate (graph s) u).kappaPower v).prod
        (fun j n ↦ P.kappa U g _ h j.val ^ n)) =
    (∏ i : Option (Option S), ψ i ^ cutPowers s u i) * prodK
  rw [Fin.prod_univ_one, Fintype.prod_prod_type, Fin.prod_univ_one, Fin.prod_univ_two,
    Fintype.prod_option, Fintype.prod_option]
  let old := ∏ i : S, ψ (some (some i)) ^ u (.leg i)
  let first := ψ none ^ u (.flag ((0 : Fin 1), 0))
  let second := ψ (some none) ^ u (.flag ((0 : Fin 1), 1))
  change old * (first * second) * prodK = (first * (second * old)) * prodK
  rw [mul_comm old, mul_assoc first]

variable {F : SeparatingPushforward C I} (N : NonseparatingPushforward C I)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ (V : Type), [Fintype V] → StrataRealization C g V)
    (hc : ∀ (V : Type) [Fintype V] (v : StableArity g V),
      (Z V).CorollaForgetfulCompatible (Z (Option V)) U v)
    (hp : ∀ (V : Type) [Fintype V] (v : StableArity g V), (Z V).LegPsiCompatible P v)
    (h₁ : ∀ (V : Type) [Fintype V] (v : StableArity g V),
      (Z V).map (StrataModule.basis (TautologicalStratum.fundamental g V v)) = 1)

include N Q Kψ hK H hc hp h₁ in
/-- The geometric realization of a marked loop basis vector equals independent
variable evaluation, solely from the existing realization and curve laws. -/
theorem realize_term (s : StableArity (g + 1) S) (u : Symbol (graph s) →₀ ℕ) (r : K) :
    let B := OrderedBoundary.handle s
    let x := Finsupp.single (term (graph s) (B.edge, B.first) u) r
    realize (Z (Option (Option S))) x =
      readExpansion B (handleValue U P s) x := by
  dsimp only
  rw [realize_single, cut_term, Option.elim_some, readExpansion, Finsupp.linearCombination_single,
    markedValue_term, monomial_cut]
  apply congrArg (r • ·)
  exact StrataRealization.map_decorated_corolla Z U P hc hp h₁ N Q Kψ hK H _ _ _

include N Q Kψ hK H hc hp h₁ in
/-- The standard handle realization of the actual raw basis expansion agrees
with the full smooth-vertex expansion in normalization cohomology. -/
theorem realize_rawBasis (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    realize (Z (Option (Option S))) (extend K (rawBasis
      (TautologicalStratum.oneVertex (g + 1) S s κ d) (OrderedBoundary.handle s))) =
      handleExpansion U P s κ d := by
  classical
  let B := OrderedBoundary.handle s
  have orderOne : order (TautologicalStratum.oneVertex (g + 1) S s κ d) = 1 :=
    GiventalGraphAction.Factors.decoratedCorolla_automorphismCount (g + 1) s κ d
  rw [rawBasis, orderOne, Nat.cast_one, one_smul, handleExpansion,
    smooth_expansion B s κ d (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus]
  let m := canonical B s κ d
  let p := polynomial m (smoothFibre m)
  let φ : (MarkedClass S →₀ ℚ) →+ (MarkedClass S →₀ K) :=
    Finsupp.mapRange.addMonoidHom (algebraMap ℚ K).toAddMonoidHom
  let w (u : Symbol (graph s) →₀ ℕ) := Finsupp.single (term (graph s) (B.edge, B.first) u)
    (p.coeff u)
  change realize _ (φ (∑ u ∈ p.support, w u)) = readExpansion B _ (φ (∑ u ∈ p.support, w u))
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change realize _ (Finsupp.mapRange (algebraMap ℚ K) (map_zero _) (w u)) =
    readExpansion B _ (Finsupp.mapRange (algebraMap ℚ K) (map_zero _) (w u))
  simp only [w, Finsupp.mapRange_single]
  exact realize_term U P N Q Kψ hK H Z hc hp h₁ s u _

section Ambient
variable (A : ∀ (V : Type), [Fintype V] → StrataRealization C (g + 1) V)
    (ac : ∀ (V : Type) [Fintype V] (v : StableArity (g + 1) V),
      (A V).CorollaForgetfulCompatible (A (Option V)) U v)
    (ap : ∀ (V : Type) [Fintype V] (v : StableArity (g + 1) V), (A V).LegPsiCompatible P v)
    (a₁ : ∀ (V : Type) [Fintype V] (v : StableArity (g + 1) V),
      (A V).map (StrataModule.basis (TautologicalStratum.fundamental (g + 1) V v)) = 1)
    (G : GluingForgetfulCompatibility F N) (J : ForgetfulNonseparatingComposition U N)

include N Q Kψ hK H hc hp h₁ ac ap a₁ G J in
/-- Against every ordered handle insertion the usual ambient and cut strata
realizations agree on each raw smooth input, before any packet colour sum. -/
theorem pullback_pair (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (z : C.H g (Option (Option S))) :
    let x := TautologicalStratum.oneVertex (g + 1) S s κ d
    let l := StableArity.double_option_iff.mpr s
    I.integrate g _ l (C.nonseparating g S s ((A S).map (StrataModule.basis x)) * z) =
      I.integrate g _ l
        (realize (Z (Option (Option S)))
          (extend K (rawBasis x (OrderedBoundary.handle s))) * z) := by
  dsimp only
  rw [realize_rawBasis U P N Q Kψ hK H Z hc hp h₁,
    StrataRealization.map_decorated_corolla A U P ac ap a₁ N Q Kψ hK H]
  exact GiventalCorollaGeometricExpansion.handle_pair U P G J s κ d z

include N Q Kψ hK H hc hp h₁ ac ap a₁ G J in
/-- The actual per-stratum identity in the packet's handle discrepancy, under
injectivity of the normalization pairing. The raw input and both realizations
use the ordinary public strata interfaces. -/
theorem pullback_eq_realize (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (dual : Function.Injective (fun y : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (y * z))) :
    let x := TautologicalStratum.oneVertex (g + 1) S s κ d
    C.nonseparating g S s ((A S).map (StrataModule.basis x)) =
      realize (Z (Option (Option S))) (extend K (rawBasis x (OrderedBoundary.handle s))) := by
  dsimp only
  apply dual
  funext z
  exact pullback_pair U P N Q Kψ hK H Z hc hp h₁ A ac ap a₁ G J s κ d z

include N Q Kψ hK H hc hp h₁ ac ap a₁ in
/-- On an elliptic input the actual normalization realization already gives the
pullback class from the curve and corolla laws, without a duality condition. -/
theorem elliptic_pullback_eq_realize (hg : g = 0) (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    let x := TautologicalStratum.oneVertex (g + 1) S s κ d
    C.nonseparating g S s ((A S).map (StrataModule.basis x)) =
      realize (Z (Option (Option S))) (extend K (rawBasis x (OrderedBoundary.handle s))) := by
  subst g
  dsimp only
  rw [realize_rawBasis U P N Q Kψ hK H Z hc hp h₁,
    StrataRealization.map_decorated_corolla A U P ac ap a₁ N Q Kψ hK H]
  exact GiventalCorollaGeometricExpansion.elliptic_handle U P Q Kψ hK H s κ d

end Ambient
end AxiomaticGW.GKM.GiventalCorollaHandleRealization
