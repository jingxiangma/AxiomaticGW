/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaMultiplicity

/-! # Realizing the full ordered boundary expansion of a smooth stratum

On a fixed one-edge incidence the ordered node distinguishes every vertex and
half-edge. Thus the exponent vector of each marked output can be recovered from
its actual isomorphism class. Its coefficient and its cohomological evaluation
are computed on the full quotient-level expansion.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
open GiventalBoundaryType GiventalNodeOrbits GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalRefinementTerms GiventalRefinementDecoration GiventalRefinementGeometricComparison
open GiventalCorollaMultiplicity GiventalRefinementPacket GiventalNodeFactorization
open GiventalBoundaryLifts PsiBoundaryExpansion
open scoped TensorProduct

variable {S T : Type} [Fintype S] [Fintype T] {g h : ℕ} (B : OrderedBoundary S)

/-- On an ordered one-edge incidence the labelled decoration is recovered up to
literal equality from its marked isomorphism class. -/
theorem term_injective :
    Function.Injective (term (bare B.graph) (B.edge, B.first)) := by
  intro u v he
  obtain ⟨e, keep⟩ := Quotient.exact he
  let a : Aut (bare B.graph) := bareIso e.graphIso
  have ha : a = 1 := by
    apply aut_flag_injective B (B.edge, B.first)
    exact keep
  ext l
  cases l with
  | leg i => exact (e.legPsiPower_comm i).symm
  | flag p =>
    have hw := (e.halfEdgePsiPower_comm p.1 p.2).symm
    change u (.flag p) = v (.flag (a • p)) at hw
    simpa only [ha, one_smul] using hw
  | kappa w j =>
    have hw := (e.kappaPower_comm w j).symm
    change u (.kappa w j) = v (.kappa (a.graphIso.vertexEquiv w) j) at hw
    rw [ha] at hw
    exact hw

/-- Coefficient of a specified set of cotangent and kappa exponents on the two
branches and vertices of the prescribed incidence. Equal monomials already
carry their combined coefficient in the universal transfer polynomial. -/
theorem smooth_coefficient (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (hg : B.graph.totalGenus = g) (u : Symbol (bare B.graph) →₀ ℕ) :
    let m := canonical B s κ d
    onStratum (TautologicalStratum.oneVertex g S s κ d) B
      (term (bare B.graph) (B.edge, B.first) u) = (polynomial m (smoothFibre m)).coeff u := by
  classical
  dsimp only
  rw [smooth_expansion B s κ d hg]
  let p := polynomial (canonical B s κ d) (smoothFibre (canonical B s κ d))
  change (∑ v ∈ p.support, Finsupp.single (term (bare B.graph) (B.edge, B.first) v)
    (p.coeff v)) (term (bare B.graph) (B.edge, B.first) u) = p.coeff u
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, (term_injective B).eq_iff,
    Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ite_not]
  split_ifs with hz
  · exact hz.symm
  · rfl

variable {K A : Type*} [CommRing K] [Algebra ℚ K] [CommRing A] [Algebra K A]

open Classical in
/-- Read the decorations from a basis element on the requested ordered incidence.
Classes outside this incidence contribute zero to this evaluation. -/
def markedValue (x : Symbol (bare B.graph) → A) (q : MarkedClass S) : A :=
  if h : ∃ u, term (bare B.graph) (B.edge, B.first) u = q then
    monomial (decorate (bare B.graph) h.choose) x else 0

theorem markedValue_term (x : Symbol (bare B.graph) → A) (u : Symbol (bare B.graph) →₀ ℕ) :
    markedValue B x (term (bare B.graph) (B.edge, B.first) u) =
      monomial (decorate (bare B.graph) u) x := by
  classical
  have h : ∃ v, term (bare B.graph) (B.edge, B.first) v = term (bare B.graph) (B.edge, B.first) u :=
    ⟨u, rfl⟩
  rw [markedValue, dif_pos h, (term_injective B) h.choose_spec]

/-- Evaluate a marked output vector over the submitted coefficient ring. -/
def readExpansion (x : Symbol (bare B.graph) → A) : (MarkedClass S →₀ K) →ₗ[K] A :=
  Finsupp.linearCombination K (markedValue B x)

/-- The canonical evaluation of the actual full formal boundary expansion is
the complete decoded polynomial, with no separate basis-evaluation premise. -/
theorem read_smooth (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (hg : B.graph.totalGenus = g) (x : Symbol (bare B.graph) → A) :
    let m := canonical B s κ d
    readExpansion B x (extend K (onStratum (TautologicalStratum.oneVertex g S s κ d) B)) =
      decoded (K := K) m (smoothFibre m) x := by
  classical
  dsimp only
  rw [smooth_expansion B s κ d hg]
  let m := canonical B s κ d
  let p := polynomial m (smoothFibre m)
  let φ : (MarkedClass S →₀ ℚ) →+ (MarkedClass S →₀ K) :=
    Finsupp.mapRange.addMonoidHom (algebraMap ℚ K).toAddMonoidHom
  change readExpansion B x (φ (∑ u ∈ p.support,
    Finsupp.single (term (bare B.graph) (B.edge, B.first) u) (p.coeff u))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change readExpansion B x (Finsupp.mapRange (algebraMap ℚ K) (map_zero _)
    (Finsupp.single (term (bare B.graph) (B.edge, B.first) u) (p.coeff u))) = _
  rw [Finsupp.mapRange_single, readExpansion, Finsupp.linearCombination_single, markedValue_term]

variable {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- The geometric readout of the full smooth-vertex sum on a separating boundary. -/
def separatingExpansion (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) : C.H g (Option S) ⊗[K] C.H h (Option T) :=
  readExpansion (OrderedBoundary.bridge s t) (separatingValue U P s t) (extend K (onStratum
    (TautologicalStratum.oneVertex (g + h) _ (s.separating t) κ d) (OrderedBoundary.bridge s t)))

/-- The geometric readout of the full smooth-vertex sum on the nonseparating normalization. -/
def handleExpansion (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    C.H g (Option (Option S)) :=
  readExpansion (OrderedBoundary.handle s) (handleValue U P s) (extend K (onStratum
    (TautologicalStratum.oneVertex (g + 1) _ s κ d) (OrderedBoundary.handle s)))

private theorem separating_decoded (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) :
    let m := bridgeMap s t κ d 0
    separatingExpansion U P s t κ d =
      decoded (K := K) m (smoothFibre m) (separatingValue U P s t) :=
  (read_smooth (OrderedBoundary.bridge s t) (s.separating t) κ d
    (GiventalNodeFactorization.bridge s t).graph_totalGenus _).trans
    (bare_decoded (bridgeMap s t κ d 0) _ _ _ _)

private theorem handle_decoded (s : StableArity (g + 1) S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    let m := handleMap s κ d 0
    handleExpansion U P s κ d = decoded (K := K) m (smoothFibre m) (handleValue U P s) :=
  (read_smooth (OrderedBoundary.handle s) s κ d
    (loop (StableArity.double_option_iff.mpr s)).graph_totalGenus _).trans
    (bare_decoded (handleMap s κ d 0) _ _ _ _)

variable {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Bgn : GluingForgetfulCompatibility F N)

include Bgn in
/-- The full separating expansion agrees with geometric pullback against every
test insertion on the product, for arbitrary genus and external cotangents. -/
theorem separating_pair (J : ForgetfulSeparatingComposition U F)
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) (z : C.H g (Option S) ⊗[K] C.H h (Option T)) :
    I.tensorIntegral g h _ _ s t (C.separating g h S T s t
      (smoothClass U P (s.separating t) κ d) * z) =
    I.tensorIntegral g h _ _ s t (separatingExpansion U P s t κ d * z) := by
  rw [separating_decoded, ← transfer_decoded]
  exact GiventalRefinementGeometricComparison.separating_pair U P Bgn J s t κ d 0 z

include Bgn in
/-- The corresponding full nonseparating expansion against an arbitrary
normalization insertion, with any number of positive kappa factors. -/
theorem handle_pair (J : ForgetfulNonseparatingComposition U N) (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (z : C.H g (Option (Option S))) :
    I.integrate g _ (StableArity.double_option_iff.mpr s)
      (C.nonseparating g S s (smoothClass U P s κ d) * z) =
    I.integrate g _ (StableArity.double_option_iff.mpr s) (handleExpansion U P s κ d * z) := by
  rw [handle_decoded, ← transfer_decoded]
  exact GiventalRefinementGeometricComparison.handle_pair U P Bgn J s κ d 0 z

include Bgn in
/-- Equality in the product cohomology of the ordered components when its
cup-product pairing separates classes. -/
theorem separating (J : ForgetfulSeparatingComposition U F)
    (s : StableArity g (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ)
    (dual : Function.Injective (fun x : C.H g (Option S) ⊗[K] C.H h (Option T) ↦
      fun z ↦ I.tensorIntegral g h _ _ s t (x * z))) :
    C.separating g h S T s t (smoothClass U P (s.separating t) κ d) =
      separatingExpansion U P s t κ d := by
  rw [separating_decoded]
  exact GiventalRefinementGeometricComparison.separating U P Bgn J s t κ d 0 dual

include Bgn in
/-- Equality in cohomology on the ordered connected normalization under the
same injectivity condition on its own pairing. -/
theorem handle (J : ForgetfulNonseparatingComposition U N) (s : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (dual : Function.Injective (fun x : C.H g (Option (Option S)) ↦
      fun z ↦ I.integrate g _ (StableArity.double_option_iff.mpr s) (x * z))) :
    C.nonseparating g S s (smoothClass U P s κ d) = handleExpansion U P s κ d := by
  rw [handle_decoded]
  exact GiventalRefinementGeometricComparison.handle U P Bgn J s κ d 0 dual

include Q Kψ hK H in
/-- A rational separating component gives an unconditional class identity from
the primitive forgetful, tail and cotangent laws. -/
theorem rational_tail (s : StableArity 0 (Option S)) (t : StableArity h (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) :
    C.separating 0 h S T s t (smoothClass U P (s.separating t) κ d) =
      separatingExpansion U P s t κ d := by
  rw [separating_decoded, ← transfer_decoded]
  exact GiventalRefinementGeometricComparison.rational_tail U P Q Kψ hK H s t κ d 0

include Q Kψ hK H in
/-- The direct class identity for a rational component in the right-hand factor. -/
theorem rational_tail_right (s : StableArity g (Option S)) (t : StableArity 0 (Option T))
    (κ : ℕ+ →₀ ℕ) (d : S ⊕ T → ℕ) :
    C.separating g 0 S T s t (smoothClass U P (s.separating t) κ d) =
      separatingExpansion U P s t κ d := by
  rw [separating_decoded, ← transfer_decoded]
  exact GiventalRefinementGeometricComparison.rational_tail_right U P Q Kψ hK H s t κ d 0

include Q Kψ hK H in
/-- Normalization of a genus-one vertex gives the complete readout as a class
without assuming nondegeneracy of the genus-zero pairing. -/
theorem elliptic_handle (s : StableArity 1 S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    C.nonseparating 0 S s (smoothClass U P s κ d) = handleExpansion U P s κ d := by
  rw [handle_decoded, ← transfer_decoded]
  exact GiventalRefinementGeometricComparison.elliptic_handle U P Q Kψ hK H s κ d 0

end AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
