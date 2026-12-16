/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTwoSewing
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # Twice-marked elliptic sewing from primitive stable-curve geometry

Specify how the fundamental strata, ordinary and forgotten cotangent markings,
relabellings and elementary gluings are realized on the elliptic target and its
four-point normalization. The finite divisor tables follow from those operations.
This geometry is independent of the submitted packet and selected curve class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticTwoFrame PsiBoundaryExpansion

variable {L : Type*} [CommRing L] [Algebra ℚ L] {M : StableCurveCohomology L}
local notation "four" => WDVV.stableArity
local notation "three" => StableArity.zero_option_fin_two

/-- Primitive geometry on the two target spaces and the auxiliary strata used
in forgetting a mark or realizing a node. All compatibility laws refer to
actual cohomological operations on these fixed local realizations. -/
structure Geometry (Z : StrataRealization M 1 (Fin 2)) (V : StrataRealization M 0 (Fin 4)) where
  integration : StableCurveIntegration M
  forget : ForgetfulPushforward M integration
  sep : SeparatingPushforward M integration
  irr : NonseparatingPushforward M integration
  psi : PsiClasses M
  psiForget : PsiForgetFormula psi
  square : ForgetfulSquareCompatibility forget sep
  baseChange : GluingForgetfulCompatibility sep irr
  tail : TailCompatible psiForget sep irr
  sectionLaw : TailForgetCompatible M
  ellipticNew : StrataRealization M 1 (Option (Fin 2))
  rationalNew : StrataRealization M 0 (Option (Fin 4))
  ellipticComponent : StrataRealization M 1 (Option (Fin 0))
  rationalComponent : StrataRealization M 0 (Option (Fin 2))
  ellipticSplit : StrataRealization M 1 (Fin 0 ⊕ Fin 2)
  rationalSplit : StrataRealization M 0 (Fin 2 ⊕ Fin 2)
  normalization : StrataRealization M 0 (Option (Option (Fin 2)))
  elliptic_one : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1
  rational_one : V.map (StrataModule.basis (fundamental 0 _ four)) = 1
  elliptic_kappa : Z.KappaForgetfulCompatible ellipticNew forget stable 1
  rational_kappa : V.KappaForgetfulCompatible rationalNew forget four 1
  elliptic_psi : Z.LegPsiCompatible psi stable
  rational_psi : V.LegPsiCompatible psi four
  elliptic_new_psi : ellipticNew.LegPsiCompatible psi stable.option
  rational_new_psi : rationalNew.LegPsiCompatible psi (four).option
  elliptic_new_one : ellipticNew.map (StrataModule.basis (fundamental 1 _ stable.option)) = 1
  rational_new_one : rationalNew.map (StrataModule.basis (fundamental 0 _ (four).option)) = 1
  elliptic_component_one : ellipticComponent.map (StrataModule.basis
    (fundamental 1 _ handleStable)) = 1
  rational_component_one : rationalComponent.map (StrataModule.basis (fundamental 0 _ three)) = 1
  normalization_one : normalization.map (StrataModule.basis
    (fundamental 0 _ (StableArity.double_option_iff.mpr stable))) = 1
  elliptic_sep : ellipticComponent.SeparatingCompatible rationalComponent ellipticSplit sep
    handleStable three
  rational_sep : rationalComponent.SeparatingCompatible rationalComponent rationalSplit sep
    three three
  elliptic_relabel : ellipticSplit.RelabelCompatible Z (handleStable.separating three) stable
    finSumFinEquiv
  rational_relabel : ∀ j, rationalSplit.RelabelCompatible V ((three).separating three) four
    (WDVV.labels j)
  elliptic_irr : normalization.NonseparatingCompatible Z irr stable

open GiventalEllipticTwoGeometry (pull)

variable {Z : StrataRealization M 1 (Fin 2)} {V : StrataRealization M 0 (Fin 4)}

/-- Both finite divisor tables in the ordered normalization follow from the
same primitive geometry. Their shared value is the geometric kappa class. -/
theorem Geometry.divisors (G : Geometry Z V) :
    let η := G.psi.kappa G.forget 0 _ four 1
    (pull M (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) = η ∧
      (∀ i, pull M (Z.map (StrataModule.basis (GiventalEllipticTwoFrame.psi i))) = η) ∧
      pull M (Z.map (StrataModule.basis GiventalEllipticTwoFrame.tail)) = η ∧
      pull M (Z.map (StrataModule.basis irreducible)) = 0) ∧
      (V.map (StrataModule.basis (kappaGenerator 0 _ four 1)) = η ∧
        (∀ s : Fin 4, V.map (StrataModule.basis (oneVertex 0 _ four 0 (Pi.single s 1))) = η) ∧
        ∀ j, V.map (StrataModule.basis (WDVV.columns j)) = η) :=
  ⟨GiventalEllipticTwoGeometry.divisors G.irr G.psi G.square G.psiForget G.tail G.sectionLaw
      G.baseChange Z G.ellipticNew G.ellipticComponent G.rationalComponent G.ellipticSplit
      G.normalization G.elliptic_one G.elliptic_kappa G.elliptic_new_psi G.elliptic_new_one
      G.elliptic_psi G.elliptic_component_one G.rational_component_one G.elliptic_sep
      G.elliptic_relabel G.normalization_one G.elliptic_irr,
    GiventalFourPointUnit.divisors G.square G.irr G.psi G.psiForget G.tail G.sectionLaw
      V G.rationalNew G.rationalComponent G.rationalSplit G.rational_one G.rational_psi
      G.rational_kappa G.rational_new_psi G.rational_new_one G.rational_component_one
      G.rational_sep G.rational_relabel⟩

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Sewing after applying an additive map to each full graph coefficient.
The moving inverse metric enters before the output map. -/
theorem sewing_map (c : Certified D E N g h R T) (hn : 1 ≤ N) (out : Coefficients D K E →+ L)
    (a : Fin 2 → ι → NovikovSeries D K) (G : Geometry Z V) :
    pull M ((factors c).graphClass out 1 Z a) =
      ∑ i, (factors c).graphClass (fun x ↦ out (project D E (h i) * x)) 0 V
        (GiventalEllipticTwoCoefficients.inputs i a) :=
  GiventalEllipticTwoSewing.sewing_map c hn out a Z V _ G.elliptic_one G.rational_one
    G.divisors.1 G.divisors.2

variable {C : StableCurveCohomology (Coefficients D K E)}

/-- In the bounded Novikov ring the full ordered nonseparating restriction is
the inverse-metric contraction of the two flags of the four-point class. -/
theorem sewing (c : Certified D E N g h R T) (hn : 1 ≤ N) (a : Fin 2 → ι → NovikovSeries D K)
    (Z : StrataRealization C 1 (Fin 2)) (V : StrataRealization C 0 (Fin 4)) (G : Geometry Z V) :
    pull C ((factors c).graphClass id 1 Z a) =
      ∑ i, project D E (h i) •
        (factors c).graphClass id 0 V (GiventalEllipticTwoCoefficients.inputs i a) :=
  GiventalEllipticTwoSewing.sewing c hn a Z V _ G.elliptic_one G.rational_one
    G.divisors.1 G.divisors.2

open GiventalNodeFactorization (insertFlag)

/-- Use the clutching map's original ordered labels on the normalization.
The first two slots are the branches of the new node, followed by the two
old markings in their submitted order. -/
theorem sewing_ordered (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (a : Fin 2 → ι → NovikovSeries D K) (Z : StrataRealization C 1 (Fin 2))
    (V : StrataRealization C 0 (Fin 4)) (G : Geometry Z V)
    (Y : StrataRealization C 0 (Option (Option (Fin 2))))
    (hY : Y.RelabelCompatible V (StableArity.double_option_iff.mpr stable) four labels.symm) :
    C.nonseparating 0 (Fin 2) stable ((factors c).graphClass id 1 Z a) =
      ∑ i, project D E (h i) • (factors c).graphClass id 0 Y (insertFlag i (insertFlag i a)) := by
  have aligned (i : ι) : (GiventalEllipticTwoCoefficients.inputs i a) ∘ labels.symm =
      insertFlag i (insertFlag i a) := by
    funext x
    rcases x with _ | (_ | s)
    · rfl
    · rfl
    · fin_cases s <;> rfl
  apply (C.rename 0 _ _ (StableArity.double_option_iff.mpr stable) four labels.symm).injective
  change pull C _ = C.rename 0 _ _ _ _ labels.symm _
  rw [sewing c hn a Z V G, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← aligned i, (factors c).graphClass_relabel id Y V _ _ labels.symm hY]

end AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovEdge GiventalNovikovGraphAction

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K}

local instance ellipticSurfaceRationalAlgebra : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- For two submitted surface states, pull the retained curve coefficient back to
the ordered elliptic normalization. On each four-point term the moving basis and
the inverse node metric both multiply before the full curve class is extracted. -/
theorem surface_twoPointElliptic_sewing_of_geometry
    (frame : GiventalNovikovFrame.Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E) (hn : 1 ≤ N)
    (Z : StrataRealization C 1 (Fin 2)) (V : StrataRealization C 0 (Fin 4))
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V) (a : Fin 2 → ι → NovikovSeries D K) :
    GiventalEllipticTwoGeometry.pull C (frame.surfaceClass c β hβ 1 Z a) =
      ∑ i, (factors c).graphClass (fun x ↦ coeffAt ⟨β, hβ⟩ (project D E (h i) * x)) 0 V
        (GiventalEllipticTwoCoefficients.inputs i (fun s ↦ P *ᵥ a s)) :=
  GiventalEllipticTwoGeometricSewing.sewing_map c hn
    (coeffAtLinear (K := K) (D := D) (E := E) ⟨β, hβ⟩).toAddMonoidHom (fun s ↦ P *ᵥ a s) G

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
