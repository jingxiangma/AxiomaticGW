/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.PacketDescendant

/-! # Transport of descendants between identified packet classes

When using the same two-point operators, equality of the primary graph classes
on their retained curve classes transports the entire labelled descendant.
The insertions at each recursion step may be arbitrary equivariant surface states.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PacketDescendant
open EquivariantCoefficients

variable {ι B S : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype S] [DecidableEq S] {D : EffectiveCurveMonoid B} {E N M : ℕ}
    {g h u g' h' u' : ι → NovikovSeries D Coefficient}
    {P Q eta P' Q' eta' : Matrix ι ι (NovikovSeries D Coefficient)}
    {R R' : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T T' : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {genus : ℕ}

/-- Flat-state equality of every retained graph class transports all terms of the
descendant–ancestor reduction, including lower classes and changed insertions. -/
theorem descendant_eq_of_surfaceClass_eq
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T)
    (F' : GiventalNovikovFrame.Certified D E g' P' Q' eta' u')
    (J' : GiventalNovikovJet.Certified D E M g' h' R' T')
    (st : StableArity genus S) (Z : StrataRealization C genus S)
    (psi : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → B → (ι → Coefficient) →ₗ[Coefficient] (ι → Coefficient))
    (hn : StableArity.dimension genus S ≤ N) (hm : StableArity.dimension genus S ≤ M)
    (classes : ∀ b (hb : b ∈ D.bounded E) (a : S → ι → Coefficient),
      F.surfaceClass J b hb genus Z (fun s i ↦ NovikovSeries.C D (a s i)) =
        F'.surfaceClass J' b hb genus Z (fun s i ↦ NovikovSeries.C D (a s i)))
    (b : B) (hb : b ∈ D.bounded E) (d : S → ℕ) (a : S → ι → Coefficient) :
    descendant F J st Z psi I cal hn b hb d a =
      descendant F' J' st Z psi I cal hm b hb d a := by
  unfold descendant
  have eqAnc (v : B) (hv : v ∈ D.bounded E) (e : S → ℕ) (x : S → ι → Coefficient) :
      ancestor F J st Z psi I v hv e x = ancestor F' J' st Z psi I v hv e x := by
    unfold ancestor
    rw [classes]
  simp only [eqAnc]

end AxiomaticGW.GKM.PacketDescendant
