/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRationalTailDecorations
public import AxiomaticGW.GKM.GiventalDecoratedRationalTail
public import AxiomaticGW.GKM.GiventalRefinementPacket
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Isolating a decorated rational-tail term in a submitted packet

Use the packet's original surface basis and energy window. Restricting its
graph class to a boundary can evaluate a chosen supported term and retain the
precise complementary sum. The moving metric, basis change and both ordered
node decorations enter the weight before the requested curve coefficient is taken. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovEdge GiventalNovikovGraphAction PsiBoundaryExpansion
open scoped TensorProduct

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : B) (hβ : β ∈ D.bounded E)
    {C : StableCurveCohomology K}

local instance surfaceBoundaryRationalAlgebra : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- One stratum's weight in the original surface basis and retained curve class. -/
def surfaceTermWeight (_frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : B) (hβ : β ∈ D.bounded E)
    {g : ℕ} {S : Type} [Fintype S] (x : TautologicalStratum g S)
    (a : S → ι → NovikovSeries D K) : K :=
  coeffAt ⟨β, hβ⟩ ((factors c).stratumCoefficient x (fun j ↦ P *ᵥ a j))

/-- Original graph sum over every bounded stratum except the supplied isomorphism class. -/
def surfaceClassExcept {g : ℕ} {S : Type} [Fintype S] (Z : StrataRealization C g S)
    (a : S → ι → NovikovSeries D K) (x : TautologicalStratum g S) : C.H g S := by
  classical
  exact ∑ y ∈ (TautologicalStratum.boundedStrata S g n).erase x,
    frame.surfaceTermWeight c β hβ y a • Z.map (StrataModule.basis y)

/-- Split off a supported term once, including its original graph automorphism factor. -/
theorem surfaceClass_eq_term_add {g : ℕ} {S : Type} [Fintype S] (Z : StrataRealization C g S)
    (a : S → ι → NovikovSeries D K) (x : TautologicalStratum g S) (hx : x.codimension ≤ n) :
    frame.surfaceClass c β hβ g Z a =
      frame.surfaceTermWeight c β hβ x a • Z.map (StrataModule.basis x) +
        frame.surfaceClassExcept c β hβ Z a x := by
  classical
  exact (Finset.add_sum_erase (TautologicalStratum.boundedStrata S g n)
    (fun y ↦ frame.surfaceTermWeight c β hβ y a • Z.map (StrataModule.basis y))
    ((TautologicalStratum.mem_boundedStrata S g n x).mpr hx)).symm

/-- The formal common-refinement expansion in the submitted surface basis, before curve
coefficient extraction or geometric realization on the normalization. -/
def surfaceFormalBoundary (_frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (g : ℕ) {S : Type} [Fintype S]
    (a : S → ι → NovikovSeries D K) (boundary : GiventalBoundaryType.OrderedBoundary S) :
    GiventalRefinementOrbits.MarkedClass S →₀ Coefficients D K E :=
  GiventalRefinementPacket.movingPacket c g (fun j ↦ P *ᵥ a j) boundary

open Classical in
/-- The coefficient of one marked output of the formal expansion. Summing the source
graph's colours uses its actual Novikov weights, with one input automorphism divisor. -/
theorem surface_formalBoundary_coefficient (g : ℕ) (S : Type) [Fintype S]
    (a : S → ι → NovikovSeries D K) (boundary : GiventalBoundaryType.OrderedBoundary S)
    (y : GiventalRefinementOrbits.MarkedClass S) :
    coeffAt ⟨β, hβ⟩ (frame.surfaceFormalBoundary c g a boundary y) =
      ∑ x ∈ TautologicalStratum.boundedStrata S g n,
        (∑ colors, coeffAt ⟨β, hβ⟩ ((factors c).colored x.out.1 colors (fun j ↦ P *ᵥ a j))) *
          algebraMap ℚ K (GiventalRefinementEnumeration.onStratum x boundary y) :=
  GiventalRefinementPacket.curve_coefficient c g (fun j ↦ P *ᵥ a j) boundary ⟨β, hβ⟩ y

/-- Evaluate the selected term in the pullback of a submitted surface class along the
same rational boundary. Each old marking and each of the two flags has its specified
cotangent power. The remaining summands are exactly the other supported strata. -/
theorem surface_rationalTail_self (I : StableCurveIntegration C) (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (G : GluingForgetfulCompatibility F N) (Sq : ForgetfulSquareCompatibility U F)
    (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V) (g : ℕ) (A S : Type)
    [Fintype A] [Fintype S] (k : StableArity 0 (Option A)) (s : StableArity g (Option S))
    (q : Option A → ℕ) (p : Option S → ℕ) (a : A ⊕ S → ι → NovikovSeries D K)
    (hw : ((GiventalNodeFactorization.bridge k s).decoratedStratum (q, p)).codimension ≤ n)
    (hc : (GiventalNodeFactorization.bridge k s).Compatible Z F N)
    (hp : (GiventalNodeFactorization.bridge k s).CotangentCompatible Z ψ) :
    let x := (GiventalNodeFactorization.bridge k s).decoratedStratum (q, p)
    let w := frame.surfaceTermWeight c β hβ x a
    C.separating 0 g A S k s (frame.surfaceClass c β hβ (0 + g) (Z _ _) a) =
      w • (-(ψ.psi 0 _ k none ⊗ₜ[K] (1 : C.H g (Option S)) +
        (1 : C.H 0 (Option A)) ⊗ₜ[K] ψ.psi g _ s none) *
          (ψ.monomial 0 _ k q ⊗ₜ[K] ψ.monomial g _ s p)) +
        C.separating 0 g A S k s (frame.surfaceClassExcept c β hβ (Z _ _) a x) := by
  dsimp only
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add]
  exact congrArg (· + _) (GiventalRationalTailDecorations.bridge_term U F ψ G Sq Kψ hK H
    (factors c) (coeffAt ⟨β, hβ⟩) (fun j ↦ P *ᵥ a j) Z k s q p hc hp)

/-- Evaluate the same input term on a nonseparating normalization. The original
tail retains all of its powers and weight; the two new flags have zero cotangent power. -/
theorem surface_rationalTail_handle (I : StableCurveIntegration C)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (G : GluingForgetfulCompatibility F N) (Kψ : PsiForgetFormula ψ)
    (hK : TailCompatible Kψ F N) (H : TailForgetCompatible C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V) (g : ℕ) (M A S : Type)
    [Fintype M] [Fintype A] [Fintype S] (s : StableArity (g + 1) (Option M))
    (k : StableArity 0 (Option A)) (e : M ⊕ A ≃ S)
    (p : Option M → ℕ) (q : Option A → ℕ) (a : S → ι → NovikovSeries D K)
    (hw : (((GiventalNodeFactorization.bridge s k).relabel e).decoratedStratum
      (p, q)).codimension ≤ n)
    (hc : ((GiventalNodeFactorization.bridge s k).relabel e).Compatible Z F N)
    (hp : ((GiventalNodeFactorization.bridge s k).relabel e).CotangentCompatible Z ψ)
    (hc' : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr s) k).relabel
      (GiventalRationalTailRestriction.cutLabels e)).Compatible Z F N)
    (hp' : ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr s) k).relabel
      (GiventalRationalTailRestriction.cutLabels e)).CotangentCompatible Z ψ) :
    let x := ((GiventalNodeFactorization.bridge s k).relabel e).decoratedStratum (p, q)
    let cut := ((GiventalNodeFactorization.bridge (StableArity.double_option_iff.mpr s) k).relabel
      (GiventalRationalTailRestriction.cutLabels e)).decoratedStratum
        (GiventalDecoratedRationalTail.cutMainPowers p, q)
    let st := (StableArity.equiv e).mp (s.separating k)
    let w := frame.surfaceTermWeight c β hβ x a
    C.nonseparating g S st (frame.surfaceClass c β hβ (g + 1) (Z _ _) a) =
      w • (Z g (Option (Option S))).map (StrataModule.basis cut) +
        C.nonseparating g S st (frame.surfaceClassExcept c β hβ (Z _ _) a x) := by
  dsimp only
  rw [frame.surfaceClass_eq_term_add c β hβ _ _ _ hw, map_add]
  exact congrArg (· + _) (GiventalDecoratedRationalTail.bridge_term F (factors c) (coeffAt ⟨β, hβ⟩)
    (fun j ↦ P *ᵥ a j) G ψ Kψ hK H Z s k e p q hc hp hc' hp')

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
