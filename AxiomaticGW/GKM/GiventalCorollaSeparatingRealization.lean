/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
public import AxiomaticGW.GKM.GiventalRefinementSeparatingRealization
public import AxiomaticGW.Tautological.CorollaForgetfulUniqueness

/-! # The geometric separating realization of a smooth input

On the canonical one-edge incidence, cutting a monomial yields two decorated
smooth vertices. Their individual ordered attaching cotangents and old legs
are the actual exponents of the supplied marked graph.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalCorollaSeparatingRealization

open GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalRefinementTerms GiventalRefinementDecoration GiventalRefinementPacket
open GiventalCorollaMultiplicity GiventalRefinementSeparatingRealization
open GiventalRefinementGeometricComparison
open scoped TensorProduct
variable {S : Type} [Fintype S] (B : OrderedBoundary S) (h : left B ≠ right B)

abbrev Exponent := Symbol (bare B.graph) →₀ ℕ

/-- The surviving cotangents, including that of the exposed branch. -/
def powers (u : Exponent B) (b : Fin 2) :
    Option (Mark B (B.graph.endpoint B.edge b)) → ℕ :=
  Option.elim' (u (.flag (B.edge, b))) (fun s ↦ u (.leg s.val))

/-- Decorations do not alter the identity contraction of this incidence. -/
def decorationContraction (u : Exponent B) :
    B.Contraction (G := decorate (bare B.graph) u) (B.edge, B.first) :=
  let f := identityContraction B
  { vertex := f.vertex, onto := f.onto, same := f.same, first := f.first, second := f.second,
    markings := f.markings, genera := f.genera }

/-- The identified component of an individual marked monomial is exactly the one-vertex
stratum of the prescribed genus, leg powers and kappa powers. -/
theorem component_oneVertex (u : Exponent B) (b : Fin 2) :
    let f := decorationContraction B u
    component B f (partition B f h) b (w := B.graph.endpoint B.edge b) rfl =
      TautologicalStratum.oneVertex _ _ (factor_stable B h b)
        ((decorate (bare B.graph) u).kappaPower (B.graph.endpoint B.edge b)) (powers B u b) := by
  classical
  let G := decorate (bare B.graph) u
  let f := decorationContraction B u
  let Q := partition B f h
  let w := B.graph.endpoint B.edge b
  have single (v : Q.Vertex b) : v.val = w :=
    (side_fiber B f Q b (w := w) rfl v.val).mp v.property
  have hv : Fintype.card (Q.Vertex b) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨w,Q.cut_side b⟩, fun z ↦ Subtype.ext (single z)⟩
  have he : Fintype.card (Q.Edge b) = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun e ↦ e.val.property (B.only e.val.val)⟩
  apply Quotient.sound
  refine ⟨{
    graphIso := {
      vertexEquiv := finCongr hv
      edgeEquiv := finCongr he
      branchEquiv := fun _ ↦ Equiv.refl _
      legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
      endpoint_comm := fun e _ ↦ Fin.elim0 (finCongr he e)
      genus_comm := fun v ↦ (congrArg B.graph.genus (single ((Q.vertices b).symm v))).symm }
    kappaPower_comm := fun v i ↦
      congrArg (fun v ↦ G.kappaPower v i) (single ((Q.vertices b).symm v)).symm
    legPsiPower_comm := ?_
    halfEdgePsiPower_comm := fun e _ ↦ Fin.elim0 (finCongr he e) }⟩
  rintro (_ | m) <;> rfl

private theorem two_prod {M : Type*} [CommMonoid M] (f : Fin 2 → M) (i : Fin 2) :
    (∏ j, f j) = f i * f (Equiv.swap 0 1 i) := by
  rw [Fin.prod_univ_two]
  fin_cases i
  · rfl
  · exact mul_comm _ _

private def flagEquiv : Fin 2 ≃ GiventalNodeOrbits.Flag (bare B.graph) where
  toFun i := (B.edge,i)
  invFun t := t.2
  left_inv _ := rfl
  right_inv t := Prod.ext (B.only t.1).symm rfl

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (P : PsiClasses C)

abbrev SideH (b : Fin 2) :=
  C.H (B.graph.genus (B.graph.endpoint B.edge b)) (Option (Mark B (B.graph.endpoint B.edge b)))

abbrev inclL : SideH B (C := C) B.first →ₐ[K] Target B C :=
  Algebra.TensorProduct.includeLeft

abbrev inclR : SideH B (C := C) (Equiv.swap 0 1 B.first) →ₐ[K] Target B C :=
  Algebra.TensorProduct.includeRight

abbrev psiSide (b : Fin 2) (s : Option (Mark B (B.graph.endpoint B.edge b))) :=
  P.psi _ _ (factor_stable B h b) s
abbrev kappaSide (b : Fin 2) (j : ℕ+) :=
  P.kappa U _ _ (factor_stable B h b) j.val

/-- Each variable lies in its actual factor of the ordered normalization. -/
def value : Symbol (bare B.graph) → Target B C
  | .leg s => Sum.elim (fun l ↦ inclL B (psiSide B h P _ (some l)))
      (fun r ↦ inclR B (psiSide B h P _ (some r))) ((labels B h).symm s)
  | .flag t => if t.2 = B.first then inclL B (psiSide B h P _ none)
      else inclR B (psiSide B h P _ none)
  | .kappa w j => if w = left B then inclL B (kappaSide B h U P _ j)
      else inclR B (kappaSide B h U P _ j)

private theorem leg_product (u : Exponent B) :
    (∏ s, value B h U P (.leg s) ^ u (.leg s)) =
      inclL B (∏ l : Mark B (left B), psiSide B h P _ (some l) ^ u (.leg l.val)) *
      inclR B (∏ r : Mark B (right B), psiSide B h P _ (some r) ^ u (.leg r.val)) := by
  let p (s : S) := value B h U P (.leg s) ^ u (.leg s)
  change (∏ s, p s) = _
  rw [← (labels B h).prod_comp p, Fintype.prod_sum_type, map_prod, map_prod]
  simp only [p, value, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, map_pow]
  rfl

private theorem flag_product (u : Exponent B) :
    (∏ t : GiventalNodeOrbits.Flag (bare B.graph), value B h U P (.flag t) ^ u (.flag t)) =
      inclL B (psiSide B h P _ none ^ u (.flag (B.edge, B.first))) *
      inclR B (psiSide B h P _ none ^ u (.flag (B.edge, Equiv.swap 0 1 B.first))) := by
  let p (t : GiventalNodeOrbits.Flag (bare B.graph)) := value B h U P (.flag t) ^ u (.flag t)
  change (∏ t, p t) = _
  rw [← (flagEquiv B).prod_comp p, two_prod _ B.first]
  have diff : ∀ i : Fin 2, Equiv.swap 0 1 i ≠ i := by decide +kernel
  simp only [p, flagEquiv, Equiv.coe_fn_mk, value, if_true, if_neg (diff B.first), map_pow]

private theorem vertex_product (k : B.Vertex → ℕ+ →₀ ℕ) :
    (∏ w, (k w).prod (fun j n ↦ value B h U P (.kappa w j) ^ n)) =
      inclL B ((k (left B)).prod (fun j n ↦ kappaSide B h U P _ j ^ n)) *
      inclR B ((k (right B)).prod (fun j n ↦ kappaSide B h U P _ j ^ n)) := by
  let p (w : B.Vertex) := (k w).prod (fun j n ↦ value B h U P (.kappa w j) ^ n)
  change (∏ w, p w) = _
  rw [← (endpointEquiv B h).prod_comp p, two_prod _ B.first]
  change p (left B) * p (right B) = _
  have vl (j : ℕ+) : value B h U P (.kappa (left B) j) = _ := if_pos rfl
  have vr (j : ℕ+) : value B h U P (.kappa (right B) j) = _ := if_neg h.symm
  simp only [p, vl, vr, Finsupp.prod, map_prod, map_pow]

private theorem monomial_split (u : Exponent B) :
    let G := decorate (bare B.graph) u
    monomial G (value B h U P) =
      smoothClass U P (factor_stable B h B.first) (G.kappaPower (left B)) (powers B u B.first)
        ⊗ₜ[K] smoothClass U P (factor_stable B h (Equiv.swap 0 1 B.first))
          (G.kappaPower (right B)) (powers B u (Equiv.swap 0 1 B.first)) := by
  let G := decorate (bare B.graph) u
  dsimp only
  change (∏ s, value B h U P (.leg s) ^ u (.leg s)) *
    (∏ t : GiventalNodeOrbits.Flag (bare B.graph), value B h U P (.flag t) ^ u (.flag t)) *
    (∏ w, (G.kappaPower w).prod (fun j n ↦ value B h U P (.kappa w j) ^ n)) = _
  rw [leg_product, flag_product]
  erw [vertex_product B h U P G.kappaPower]
  have combine (l : SideH B (C := C) B.first) (r : SideH B (C := C) (Equiv.swap 0 1 B.first)) :
      l ⊗ₜ[K] r = inclL B l * inclR B r := by
    simp only [inclL, inclR, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  rw [combine]
  simp only [smoothClass, PsiClasses.monomial, Fintype.prod_option, powers,
    Option.elim'_none, Option.elim'_some, map_mul]
  ac_rfl

variable (Z : (g : ℕ) → (V : Type) → [Fintype V] → StrataRealization C g V)
    (hc : ∀ g (V : Type) [Fintype V] (s : StableArity g V),
      (Z g V).CorollaForgetfulCompatible (Z g (Option V)) U s)
    (hψ : ∀ g (V : Type) [Fintype V] (s : StableArity g V), (Z g V).LegPsiCompatible P s)
    (h₁ : ∀ g (V : Type) [Fintype V] (s : StableArity g V),
      (Z g V).map (StrataModule.basis (TautologicalStratum.fundamental g V s)) = 1)
    {F : SeparatingPushforward C I} (N : NonseparatingPushforward C I)
    (Q : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula P)
    (hK : PsiBoundaryExpansion.TailCompatible Kψ F N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C)

include hc hψ h₁ Q hK H in
/-- Evaluating either orientation of an individual output of the smooth incidence yields
its complete labelled monomial in normalization cohomology. -/
theorem realize_term (u : Exponent B) (r : K) :
    realize B (Z _ _) (Z _ _) h (Finsupp.single (term (bare B.graph) (B.edge, B.first) u) r) =
      r • monomial (decorate (bare B.graph) u) (value B h U P) := by
  let f := decorationContraction B u
  rw [show term (bare B.graph) (B.edge, B.first) u =
    Quotient.mk _ ⟨decorate (bare B.graph) u, (B.edge, B.first)⟩ from rfl,
    realize_single B _ _ h f, monomial_split]
  let a := B.first
  let b := Equiv.swap 0 1 B.first
  apply congrArg (r • ·)
  change (Z _ _).map (StrataModule.basis (component B f (partition B f h) a rfl)) ⊗ₜ[K]
    (Z _ _).map (StrataModule.basis (component B f (partition B f h) b rfl)) = _
  erw [component_oneVertex B h u a, component_oneVertex B h u b,
    StrataRealization.map_decorated_corolla (Z _) U P (hc _) (hψ _) (h₁ _) N Q Kψ hK H,
    StrataRealization.map_decorated_corolla (Z _) U P (hc _) (hψ _) (h₁ _) N Q Kψ hK H]
  rfl

include hc hψ h₁ Q hK H in
/-- The generic raw-basis realization evaluates the entire canonical smooth polynomial,
including all mixed coefficients determined by repeated positive kappa factors. -/
theorem realize_smooth {g : ℕ} (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (hg : B.graph.totalGenus = g) :
    let m := canonical B s κ d
    realize B (Z _ _) (Z _ _) h (extend K (rawBasis (TautologicalStratum.oneVertex g S s κ d) B)) =
      transfer m (smoothFibre m) (value B h U P) := by
  classical
  dsimp only
  let G := TautologicalStratum.oneVertex g S s κ d
  have horder : order G = 1 :=
    GiventalGraphAction.Factors.decoratedCorolla_automorphismCount g s κ d
  rw [rawBasis, show order (TautologicalStratum.oneVertex g S s κ d) = 1 from horder,
    Nat.cast_one, one_smul, smooth_expansion B s κ d hg, transfer_decoded (K := K)]
  let m := canonical B s κ d
  let p := polynomial m (smoothFibre m)
  let φ : (MarkedClass S →₀ ℚ) →+ (MarkedClass S →₀ K) :=
    Finsupp.mapRange.addMonoidHom (algebraMap ℚ K).toAddMonoidHom
  change realize B (Z _ _) (Z _ _) h (φ (∑ u ∈ p.support,
    Finsupp.single (term (bare B.graph) (B.edge, B.first) u) (p.coeff u))) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  change realize B _ _ h (Finsupp.mapRange (algebraMap ℚ K) (map_zero _)
    (Finsupp.single (term (bare B.graph) (B.edge, B.first) u) (p.coeff u))) = _
  rw [Finsupp.mapRange_single]
  exact realize_term B h U P Z hc hψ h₁ N Q Kψ hK H u _

abbrev firstStable := factor_stable B h B.first
abbrev secondStable := factor_stable B h (Equiv.swap 0 1 B.first)

private theorem normalized_pullback (s : StableArity B.graph.totalGenus S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    geometricPullback B C h (smoothClass U P s κ d) =
      C.separating _ _ _ _ (firstStable B h) (secondStable B h)
        (smoothClass U P ((firstStable B h).separating (secondStable B h)) κ (d ∘ labels B h)) := by
  let l := firstStable B h
  let r := secondStable B h
  let e := (labels B h).symm
  have transport {g j : ℕ} (q : g = j) (hs : StableArity g S) :
      EvenGradedAlgebra.congr (congrArg (fun i ↦ C.H i S) q) (smoothClass U P hs κ d) =
        smoothClass U P (q ▸ hs) κ d := by cases q; rfl
  change C.separating _ _ _ _ l r (C.rename _ S _ _ _ e
    (EvenGradedAlgebra.congr _ (smoothClass U P s κ d))) = _
  rw [transport (genus_sum B h).symm]
  simp only [smoothClass, map_mul, Finsupp.prod, map_prod, map_pow, P.rename_monomial,
    P.kappa_rename]
  rfl

private theorem canonical_transfer {g : ℕ} (s : StableArity g S) (κ : ℕ+ →₀ ℕ) (d : S → ℕ) :
    let m := canonical B s κ d
    let k := bridgeMap (firstStable B h) (secondStable B h) κ (d ∘ labels B h) 0
    transfer m (smoothFibre m) (value B h U P) = transfer k (smoothFibre k)
      (separatingValue U P (firstStable B h) (secondStable B h)) := by
  dsimp only
  rw [smooth_transfer, smooth_transfer]
  let e := labels B h
  let l := firstStable B h
  let r := secondStable B h
  have leg (i : Mark B (left B) ⊕ Mark B (right B)) :
      value B h U P (.leg (e i)) = separatingValue U P l r (.leg i) := by
    change Sum.elim _ _ (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl
  have kv (j : ℕ+) : (∑ w, value B h U P (.kappa w j)) =
      ∑ w, separatingValue U P l r (.kappa w j) := by
    let f (w : B.Vertex) := value B h U P (.kappa w j)
    change (∑ w, f w) = ∑ w : Fin 2, separatingValue U P l r (.kappa w j)
    rw [← (endpointEquiv B h).sum_comp f, Fin.sum_univ_two, Fin.sum_univ_two]
    have both (v : Fin 2 → Target B C) : ∀ b, v 0 + v 1 = v b + v (Equiv.swap 0 1 b) := by
      intro b
      fin_cases b
      · rfl
      · exact add_comm _ _
    change f (B.graph.endpoint B.edge 0) + f (B.graph.endpoint B.edge 1) = _
    rw [both (fun i ↦ f (B.graph.endpoint B.edge i)) B.first]
    have vl : f (left B) = _ := if_pos rfl
    have vr : f (right B) = _ := if_neg h.symm
    exact congrArg₂ (· + ·) vl vr
  rw [← e.prod_comp (fun i ↦ value B h U P (.leg i) ^ d i)]
  simp only [leg, kv]
  rfl

include hc hψ h₁ Q hK H in
/-- The two constructions agree for every separating boundary and smooth input:
the generic gluing-graph realization is exactly the smooth normalization readout. -/
theorem realize_eq_separatingExpansion {g : ℕ} (s : StableArity g S) (κ : ℕ+ →₀ ℕ)
    (d : S → ℕ) (hg : B.graph.totalGenus = g) :
    realize B (Z _ _) (Z _ _) h (extend K (rawBasis (TautologicalStratum.oneVertex g S s κ d) B)) =
      GiventalCorollaGeometricExpansion.separatingExpansion U P (firstStable B h)
        (secondStable B h) κ (d ∘ labels B h) := by
  rw [realize_smooth B h U P Z hc hψ h₁ N Q Kψ hK H s κ d hg,
    canonical_transfer B h U P s κ d, GiventalCorollaGeometricExpansion.separatingExpansion,
    GiventalCorollaGeometricExpansion.read_smooth _ _ _ _
      (GiventalNodeFactorization.bridge (firstStable B h) (secondStable B h)).graph_totalGenus]
  rw [← transfer_decoded, smooth_transfer, smooth_transfer]
  rfl

variable (Bgn : GluingForgetfulCompatibility F N) (J : ForgetfulSeparatingComposition U F)

include hc hψ h₁ Q hK H Bgn J in
/-- Actual raw-graph and geometric pullback summands of the packet discrepancy agree
for all smooth decorations when the pairing on the boundary product separates classes. -/
theorem pullback_eq_realize (s : StableArity B.graph.totalGenus S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (dual : Function.Injective (fun x : Target B C ↦ fun z ↦ I.tensorIntegral _ _ _ _
      (firstStable B h) (secondStable B h) (x * z))) :
    let x := TautologicalStratum.oneVertex _ S s κ d
    geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) =
      realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) := by
  dsimp only
  rw [StrataRealization.map_decorated_corolla (Z _) U P (hc _) (hψ _) (h₁ _) N Q Kψ hK H,
    realize_eq_separatingExpansion B h U P Z hc hψ h₁ N Q Kψ hK H s κ d rfl]
  change geometricPullback B C h (smoothClass U P s κ d) = _
  rw [normalized_pullback]
  exact GiventalCorollaGeometricExpansion.separating U P Bgn J _ _ _ _ dual

include hc hψ h₁ Q hK H Bgn J in
/-- Even without injectivity of the boundary pairing, the two actual summands agree
after multiplication by every class on the ordered normalization and integration. -/
theorem pullback_realize_pair (s : StableArity B.graph.totalGenus S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (z : Target B C) :
    let x := TautologicalStratum.oneVertex _ S s κ d
    I.tensorIntegral _ _ _ _ (firstStable B h) (secondStable B h)
        (geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) * z) =
      I.tensorIntegral _ _ _ _ (firstStable B h) (secondStable B h)
        (realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) * z) := by
  dsimp only
  rw [StrataRealization.map_decorated_corolla (Z _) U P (hc _) (hψ _) (h₁ _) N Q Kψ hK H,
    realize_eq_separatingExpansion B h U P Z hc hψ h₁ N Q Kψ hK H s κ d rfl]
  change I.tensorIntegral _ _ _ _ _ _ (geometricPullback B C h (smoothClass U P s κ d) * z) = _
  rw [normalized_pullback]
  exact GiventalCorollaGeometricExpansion.separating_pair U P Bgn J _ _ _ _ z

include hc hψ h₁ Q hK H in
/-- When either component is rational the actual summands agree in cohomology
using the primitive rational-tail laws in place of nondegeneracy of the pairing. -/
theorem pullback_eq_realize_rational (s : StableArity B.graph.totalGenus S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ)
    (rat : B.graph.genus (left B) = 0 ∨ B.graph.genus (right B) = 0) :
    let x := TautologicalStratum.oneVertex _ S s κ d
    geometricPullback B C h ((Z _ _).map (StrataModule.basis x)) =
      realize B (Z _ _) (Z _ _) h (extend K (rawBasis x B)) := by
  dsimp only
  rw [StrataRealization.map_decorated_corolla (Z _) U P (hc _) (hψ _) (h₁ _) N Q Kψ hK H,
    realize_eq_separatingExpansion B h U P Z hc hψ h₁ N Q Kψ hK H s κ d rfl]
  change geometricPullback B C h (smoothClass U P s κ d) = _
  rw [normalized_pullback]
  have both {g j : ℕ} {V W : Type} [Fintype V] [Fintype W]
      (v : StableArity g (Option V)) (w : StableArity j (Option W)) (q : V ⊕ W → ℕ)
      (r : g = 0 ∨ j = 0) :
      C.separating g j V W v w (smoothClass U P (v.separating w) κ q) =
        GiventalCorollaGeometricExpansion.separatingExpansion U P v w κ q := by
    rcases r with rfl | rfl
    · exact GiventalCorollaGeometricExpansion.rational_tail U P Q Kψ hK H v w κ q
    · exact GiventalCorollaGeometricExpansion.rational_tail_right U P Q Kψ hK H v w κ q
  exact both _ _ _ rat

end AxiomaticGW.GKM.GiventalCorollaSeparatingRealization
