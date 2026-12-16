/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointPullback
public import AxiomaticGW.GKM.SurfaceFivePointCut

/-! # Separating gluing on the five-point rational curve

The normal cotangent and the nested boundaries on the four-point
component have independent coefficient identities. Equality holds in
the cohomology of the product before applying an integration map.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open GiventalFivePointGeometry GiventalFivePointCoefficients GiventalFivePointLabels
open GiventalNovikovEdge GiventalNovikovJet
open StableArity (zero_option_fin_two)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K}
    {Z : StrataRealization C 0 Marks} {V : StrataRealization C 0 (Option (Fin 3))}
    {U : StrataRealization C 0 (Option (Fin 2))}

/-- Coefficients of labelled graph sums include rational symmetry factors. -/
local instance fivePointSewingRat : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The cut uses the three original labels on the first component and the
two original labels on the tail, with each attaching flag at `none`. -/
theorem fivePoint_separating (c : Certified D E n g h R T) (hn : 1 ≤ n)
    (β : B) (hb : β ∈ D.bounded E) (G : Geometry Z V U) (a : Marks → ι → NovikovSeries D K) :
    C.separating 0 0 _ _ main zero_option_fin_two (graphClass c β hb 0 Z a) =
    separatingCut c β hb V U (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  let out := (coeffAtLinear (K := K) (D := D) (E := E) ⟨β, hb⟩).toAddMonoidHom
  change C.separating 0 0 _ _ main zero_option_fin_two ((factors c).graphClass out 0 Z a) = _
  rw [pull_eq G _ hn out, fivePoint_cut c hn β hb _ G.main_one _ G.rational_one]
  simp only [fundamental_sewing, kappa_sewing c hn, old_psi_sewing c hn, psi_sewing c hn,
    nested_sewing c hn]
  rfl

end AxiomaticGW.GKM.GiventalNovikovGraphAction
