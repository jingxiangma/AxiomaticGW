/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.DescendantSpecialization
public import AxiomaticGW.GKM.GiventalNovikovFrame

/-! # From a finite moving-frame packet to a stable descendant

The graph packet supplies the primary classes at the requested genus and
arity. The positive two-point tail operators are separate inputs. Ordinary
comparison uses regular complete ancestors in the surface basis.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PacketDescendant
open EquivariantCoefficients CurveClassCohFT
variable {ι B S : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype S] [DecidableEq S] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {norm invNorm flatUnit : ι → NovikovSeries D Coefficient}
    {forward inverse eta : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    (F : GiventalNovikovFrame.Certified D E norm forward inverse eta flatUnit)
    (J : GiventalNovikovJet.Certified D E N norm invNorm R T)
    {C : StableCurveCohomology Coefficient} {genus : ℕ} (hs : StableArity genus S)
    (hN : StableArity.dimension genus S ≤ N) (Z : StrataRealization C genus S)
    (P : PsiClasses C) (I : StableCurveIntegration C)

/-- Integrate one retained curve coefficient against the labelled ancestor powers. -/
def ancestor (b : B) (hb : b ∈ D.bounded E) (e : S → ℕ) (a : S → ι → Coefficient) : Coefficient :=
  I.integrate genus S hs (F.surfaceClass J b hb genus Z
    (fun s i ↦ NovikovSeries.C D (a s i)) * P.monomial genus S hs e)

variable (cal : ℕ → B → (ι → Coefficient) →ₗ[Coefficient] (ι → Coefficient))

/-- Compute a labelled stable descendant from a dimension-sufficient packet and
the two-point tail operators. All effective splittings stay in the submitted energy range. -/
def descendant (_hN : StableArity.dimension genus S ≤ N) (β : B) (_hb : β ∈ D.bounded E)
    (d : S → ℕ) (a : S → ι → Coefficient) : Coefficient :=
  reduceWith D cal (fun b e v ↦ if h : b ∈ D.bounded E then ancestor F J hs Z P I b h e v else 0)
    Finset.univ.toList β d 0 a

variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module.Free ℚ W] [Module.Finite ℚ W]
    {CQ : StableCurveCohomology ℚ} {Ω : GromovWittenTheory ℚ W B D CQ}
    {M : StableMapDescendants Ω} {IQ : StableCurveIntegration CQ}
    {U : UnstableDescendantConventions M IQ} {G : StableMapIntersection U}
    {St : StableMapStabilization G} {PQ : PsiClasses CQ}

/-- Geometric applicability of the finite graph ancestors and the positive two-point
action suffices for the ordinary stable-map descendant. The ordinary theory alone needs
the usual virtual dimension grading. No individual locus needs a regular limit. -/
theorem ordinary_descendant (K : RationalTailIntersection G St PQ)
    (rel : (ι → Coefficient) → W → Prop) (m : ℕ)
    (regular : ∀ b (hb : b ∈ D.bounded E) (e : S → ℕ) (a : S → ι → Coefficient) (v : S → W),
      (∀ s, rel (a s) (v s)) →
      Specializes (I.integrate genus S hs (F.surfaceClass J b hb genus Z
        (fun s i ↦ NovikovSeries.C D (a s i)) * P.monomial genus S hs e))
        (Ω.ancestorInvariant PQ IQ genus S hs b e v))
    (tails : ∀ k, 0 < k → k ≤ m → ∀ b ∈ D.bounded E, b ≠ 0 → ∀ x y, rel x y →
      rel (cal k b x) (U.calibrationCoefficient k b y))
    (β : B) (hb : β ∈ D.bounded E) (d : S → ℕ) (a : S → ι → Coefficient) (v : S → W)
    (ha : ∀ s, rel (a s) (v s)) (hd : ∀ s, d s ≤ m) :
    Specializes (descendant F J hs Z P I cal hN β hb d a) (M.invariant IQ genus S hs β d v) := by
  have complete (s : S) (hn : s ∉ Finset.univ.toList) : d s = 0 :=
    (hn (Finset.mem_toList.mpr (Finset.mem_univ s))).elim
  rw [descendant_eq_bounded K hs (fun b e v ↦ Ω.ancestorInvariant PQ IQ genus S hs b e v)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl) _ β hb d v hd complete]
  apply reduceWith_specializes (m := m) (E := E) _ tails _ β hb d 0 a v ha hd
  intro b hb e a v hav
  simpa only [dif_pos hb, ancestor] using regular b hb e a v hav

end AxiomaticGW.GKM.PacketDescendant
