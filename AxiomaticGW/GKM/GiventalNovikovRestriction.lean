/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Restricting the energy window of the Givental graph action

Projection from a larger Novikov quotient to a smaller one preserves each
retained curve coefficient and the entire stable-graph contraction. This also
compares two calibrations and moving insertions that agree only to the energy
and loop precision required by the given stable arity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovRestriction

open GiventalNovikovJet GiventalNovikovEdge GiventalGraphAction
open GiventalNovikovGraphAction (coeffAt factors graphClass)

variable {B K : Type*} [AddCancelCommMonoid B] [CommRing K]
variable {D : EffectiveCurveMonoid B} {E F P : ℕ}

/-- Increasing the energy bound retains every previously available curve class. -/
theorem bounded_subset (hEF : E ≤ F) : D.bounded E ⊆ D.bounded F :=
  fun b hb ↦ (D.mem_bounded F b).mpr (((D.mem_bounded E b).mp hb).trans hEF)

/-- The energy ideals decrease as the retained energy increases. -/
theorem energyIdeal_antitone (hEF : E ≤ F) :
    energyIdeal (K := K) D F ≤ energyIdeal D E :=
  fun _ hf b hb ↦ hf b (bounded_subset hEF hb)

/-- The canonical transition map between the finite-energy coefficient rings. -/
def restrict (hEF : E ≤ F) : Coefficients D K F →+* Coefficients D K E :=
  Ideal.Quotient.factor (energyIdeal_antitone hEF)

/-- Restricting a projected Novikov series agrees with projecting straight to the smaller ring. -/
theorem restrict_project (hEF : E ≤ F) (a : NovikovSeries D K) :
    restrict hEF (project D F a) = project D E a :=
  Ideal.Quotient.factor_mk _ _

/-- Restricting twice agrees with restricting directly to the innermost window. -/
theorem restrict_comp (hEF : E ≤ F) (hFP : F ≤ P) :
    (restrict (D := D) (K := K) hEF).comp (restrict hFP) = restrict (hEF.trans hFP) :=
  Ideal.Quotient.factor_comp _ _

/-- Coefficient extraction commutes with restriction at every retained full class. -/
theorem coeffAt_restrict (hEF : E ≤ F) (β : B) (hb : β ∈ D.bounded E)
    (x : Coefficients D K F) :
    coeffAt ⟨β, hb⟩ (restrict hEF x) = coeffAt ⟨β, bounded_subset hEF hb⟩ x := by
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x
  change project D F f = x at hf
  rw [← hf, restrict_project, GiventalNovikovGraphAction.coeffAt_project,
    GiventalNovikovGraphAction.coeffAt_project]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq B]
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {N M : ℕ}

/-- An accepted jet remains accepted at every smaller energy and loop order. -/
theorem _root_.AxiomaticGW.GKM.GiventalNovikovJet.Certified.restrictEnergy
    (c : Certified D F N g h R T) (hEF : E ≤ F) (hMN : M ≤ N) :
    Certified D E M g h R T where
  inverseMetric b hb := c.inverseMetric b (bounded_subset hEF hb)
  normalized b hb := c.normalized b (bounded_subset hEF hb)
  symplectic n b hb := c.symplectic ⟨n, by have := n.isLt; omega⟩ b (bounded_subset hEF hb)
  flatUnit n b hb := c.flatUnit ⟨n, by have := n.isLt; omega⟩ b (bounded_subset hEF hb)

omit [Fintype ι] [DecidableEq ι] [DecidableEq B] in
/-- The coefficients of the signed-adjoint inverse leg are compatible at every power. -/
theorem restrict_inverseLeg (hEF : E ≤ F) (p : ℕ) (i j : ι) :
    restrict hEF (inverseLeg D F g h R p i j) = inverseLeg D E g h R p i j := by
  simp only [inverseLeg, map_mul, map_pow, map_neg, map_one, restrict_project]

omit [DecidableEq B] in
/-- The two-flag bivector, including both ordered matrix entries, restricts coefficientwise. -/
theorem restrict_edge (hEF : E ≤ F) (p q : ℕ) (i j : ι) :
    restrict hEF (GiventalNovikovEdge.edge D F g h R p q i j) =
      GiventalNovikovEdge.edge D E g h R p q i j := by
  simp only [GiventalNovikovEdge.edge, GiventalMetricEdge.edge, GiventalMetricEdge.numerator,
    Matrix.map_apply, map_sum, map_sub, map_pow, map_mul, map_neg, map_one, apply_ite,
    map_zero, restrict_project]

variable [Algebra ℚ K]
local instance restrictionRatAlgebra (d : ℕ) : Algebra ℚ (Coefficients D K d) :=
  rationalAlgebra D K d

omit [DecidableEq B] in
/-- The transition preserves the rational weights used for automorphisms and translations. -/
theorem restrict_rational (hEF : E ≤ F) (r : ℚ) :
    restrict hEF (algebraMap ℚ (Coefficients D K F) r) =
      algebraMap ℚ (Coefficients D K E) r := rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq B] in
/-- Every forgotten-mark translation, including its factorial and collision terms, restricts. -/
theorem restrict_translation (hEF : E ≤ F) (i : ι) (κ : ℕ+ →₀ ℕ) :
    restrict hEF (translation (fun n j ↦ project D F (T n j)) i κ) =
      translation (fun n j ↦ project D E (T n j)) i κ := by
  simp only [translation, map_sum, map_mul, map_natCast, map_prod, restrict_rational,
    restrict_project]

/-- The complete vertex weight, including handles and all translations, restricts. -/
theorem restrict_vertex (hEF : E ≤ F) (c : Certified D F N g h R T)
    (i : ι) (genus : ℕ) (κ : ℕ+ →₀ ℕ) :
    restrict hEF ((factors c).vertex i genus κ) =
      (factors (c.restrictEnergy hEF (Nat.le_refl N))).vertex i genus κ := by
  simp only [factors, map_mul, map_pow, restrict_translation, restrict_project]

/-- A marked leg permits a different representative of each insertion in the smaller ring. -/
theorem restrict_leg (hEF : E ≤ F) (c : Certified D F N g h R T)
    (p : ℕ) (i : ι) (a a' : ι → NovikovSeries D K)
    (ha : ∀ j b, b ∈ D.bounded E → a j b = a' j b) :
    restrict hEF ((factors c).leg p i a) =
      (factors (c.restrictEnergy hEF (Nat.le_refl N))).leg p i a' := by
  have hs (j) : project D E (a j) = project D E (a' j) := (quotient_eq_iff D E _ _).mpr (ha j)
  simp only [factors, map_sum, map_mul, restrict_inverseLeg, restrict_project, hs]

variable {S : Type} [Fintype S]

/-- Restriction of a complete graph includes the automorphism denominator and the sum over
all colourings. The marked states can be changed outside the smaller energy window. -/
theorem restrict_coefficient (hEF : E ≤ F) (c : Certified D F N g h R T)
    (G : DecoratedStableGraph S) (a a' : S → ι → NovikovSeries D K)
    (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b) :
    restrict hEF ((factors c).coefficient G a) =
      (factors (c.restrictEnergy hEF (Nat.le_refl N))).coefficient G a' := by
  have hl (p i s) := restrict_leg hEF c p i (a s) (a' s) (ha s)
  have he (p q i j) : restrict hEF ((factors c).edge p q i j) =
      (factors (c.restrictEnergy hEF (Nat.le_refl N))).edge p q i j :=
    restrict_edge hEF p q i j
  simp only [Factors.coefficient, Factors.colored, map_mul, map_sum, map_prod, restrict_rational,
    restrict_vertex, hl, he]

/-- The same comparison on a stratum modulo isomorphism, including zero above the loop bound. -/
theorem restrict_stratumCoefficient (hEF : E ≤ F) (c : Certified D F N g h R T)
    {genus : ℕ} (x : TautologicalStratum genus S) (a a' : S → ι → NovikovSeries D K)
    (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b) :
    restrict hEF ((factors c).stratumCoefficient x a) =
      (factors (c.restrictEnergy hEF (Nat.le_refl N))).stratumCoefficient x a' := by
  induction x using Quotient.inductionOn with
  | h G =>
    change restrict hEF (if G.1.codimension ≤ N then _ else 0) =
      (if G.1.codimension ≤ N then _ else 0)
    split
    · exact restrict_coefficient hEF c G.1 a a' ha
    · exact map_zero _

variable {C : StableCurveCohomology K}

/-- At any loop order, restricting energy preserves the realized class at every retained β. -/
theorem graphClass_restrict (hEF : E ≤ F) (c : Certified D F N g h R T) (β : B)
    (hb : β ∈ D.bounded E) (genus : ℕ) (Z : StrataRealization C genus S)
    (a a' : S → ι → NovikovSeries D K)
    (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b) :
    graphClass c β (bounded_subset hEF hb) genus Z a =
      graphClass (c.restrictEnergy hEF (Nat.le_refl N)) β hb genus Z a' := by
  classical
  unfold graphClass Factors.graphClass
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun t : K ↦ t • Z.map (StrataModule.basis x))
  rw [← coeffAt_restrict hEF β hb, restrict_stratumCoefficient hEF c x a a' ha]

/-- Enlarging both packet windows and extending the moving input data preserves the original
class if each packet covers the stable dimension. Only source coefficients through that
dimension, one extra translation power, and states through the smaller energy are compared. -/
theorem graphClass_independent (hEF : E ≤ F) {g' h' : ι → NovikovSeries D K}
    {R' : ℕ → Matrix ι ι (NovikovSeries D K)} {T' : ℕ → ι → NovikovSeries D K}
    (c : Certified D E N g h R T) (c' : Certified D F M g' h' R' T')
    (β : B) (hb : β ∈ D.bounded E) {genus : ℕ} (st : StableArity genus S)
    (hN : StableArity.dimension genus S ≤ N) (hM : StableArity.dimension genus S ≤ M)
    (hg : ∀ i b, b ∈ D.bounded E → g i b = g' i b)
    (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ n ≤ StableArity.dimension genus S, ∀ i j b, b ∈ D.bounded E → R n i j b = R' n i j b)
    (hT : ∀ n ≤ StableArity.dimension genus S + 1, ∀ i b, b ∈ D.bounded E → T n i b = T' n i b)
    (Z : StrataRealization C genus S) (a a' : S → ι → NovikovSeries D K)
    (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b) :
    graphClass c β hb genus Z a = graphClass c' β (bounded_subset hEF hb) genus Z a' := by
  rw [graphClass_restrict hEF c' β hb genus Z a' a (fun s i b h ↦ (ha s i b h).symm)]
  exact GiventalNovikovGraphAction.graphClass_independent c _ β hb st hN hM hg hh hR hT Z a

open Matrix
variable {P Q η P' Q' η' : Matrix ι ι (NovikovSeries D K)} {u u' : ι → NovikovSeries D K}

omit [Algebra ℚ K] in
/-- The inverse basis maps, flat unit, and pullback metric remain certified on a smaller window. -/
theorem _root_.AxiomaticGW.GKM.GiventalNovikovFrame.Certified.restrictEnergy
    (f : GiventalNovikovFrame.Certified D F g P Q η u) (hEF : E ≤ F) :
    GiventalNovikovFrame.Certified D E g P Q η u where
  forwardInverse b hb := f.forwardInverse b (bounded_subset hEF hb)
  inverseForward b hb := f.inverseForward b (bounded_subset hEF hb)
  unit b hb := f.unit b (bounded_subset hEF hb)
  metric b hb := f.metric b (bounded_subset hEF hb)

omit [DecidableEq B] [DecidableEq ι] [Algebra ℚ K] in
/-- The idempotent coordinates of a moving surface state require only the bounded coefficients
of that state and the forward basis matrix. -/
theorem mulVec_agree (a a' : ι → NovikovSeries D K)
    (hP : ∀ i j b, b ∈ D.bounded E → P i j b = P' i j b)
    (ha : ∀ j b, b ∈ D.bounded E → a j b = a' j b) (i : ι) :
    ∀ b ∈ D.bounded E, (P *ᵥ a) i b = (P' *ᵥ a') i b := by
  apply (quotient_eq_iff D E _ _).mp
  have ep (j) : project D E (P i j) = project D E (P' i j) :=
    (quotient_eq_iff D E _ _).mpr (hP i j)
  have es (j) : project D E (a j) = project D E (a' j) := (quotient_eq_iff D E _ _).mpr (ha j)
  change project D E (∑ j, P i j * a j) = project D E (∑ j, P' i j * a' j)
  simp only [map_sum, map_mul, ep, es]

/-- Cross-window independence for the packet entry point in the original surface basis.
Only the forward basis coefficients entering the marked states need to agree. -/
theorem surfaceClass_independent (hEF : E ≤ F) {g' h' : ι → NovikovSeries D K}
    {R' : ℕ → Matrix ι ι (NovikovSeries D K)} {T' : ℕ → ι → NovikovSeries D K}
    (f : GiventalNovikovFrame.Certified D E g P Q η u)
    (f' : GiventalNovikovFrame.Certified D F g' P' Q' η' u')
    (c : Certified D E N g h R T) (c' : Certified D F M g' h' R' T')
    (β : B) (hb : β ∈ D.bounded E) {genus : ℕ} (st : StableArity genus S)
    (hN : StableArity.dimension genus S ≤ N) (hM : StableArity.dimension genus S ≤ M)
    (hg : ∀ i b, b ∈ D.bounded E → g i b = g' i b)
    (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ n ≤ StableArity.dimension genus S, ∀ i j b, b ∈ D.bounded E → R n i j b = R' n i j b)
    (hT : ∀ n ≤ StableArity.dimension genus S + 1, ∀ i b, b ∈ D.bounded E → T n i b = T' n i b)
    (hP : ∀ i j b, b ∈ D.bounded E → P i j b = P' i j b)
    (Z : StrataRealization C genus S) (a a' : S → ι → NovikovSeries D K)
    (ha : ∀ s i b, b ∈ D.bounded E → a s i b = a' s i b) :
    f.surfaceClass c β hb genus Z a = f'.surfaceClass c' β (bounded_subset hEF hb) genus Z a' :=
  graphClass_independent hEF c c' β hb st hN hM hg hh hR hT Z _ _
    (fun s ↦ mulVec_agree (a s) (a' s) hP (ha s))

end AxiomaticGW.GKM.GiventalNovikovRestriction
