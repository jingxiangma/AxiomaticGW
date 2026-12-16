/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.PacketDescendant

/-! # A primitive one-marked descendant of a finite packet

For one cotangent power at a primitive class the only positive rational tail
uses the entire effective curve class. Its contracted state is inserted into
the class-zero graph in the same surface frame.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PacketDescendant
open EquivariantCoefficients CurveClassCohFT

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {g h u : ι → NovikovSeries D Coefficient}
    {P Q eta : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T)
    {C : StableCurveCohomology Coefficient} {genus : ℕ} (hs : StableArity genus (Fin 1))
    (Z : StrataRealization C genus (Fin 1)) (psi : PsiClasses C) (I : StableCurveIntegration C)

/-- The first cotangent on a primitive one-marked packet has exactly two ancestor terms. -/
theorem primitive_one (cal : ℕ → B → Module.End Coefficient (ι → Coefficient))
    (hd : StableArity.dimension genus (Fin 1) ≤ N) (b : B) (hb : b ∈ D.bounded E)
    (h0 : 0 ∈ D.bounded E) (hp : D.positiveTailSplittings b = {(0, b)}) (a : ι → Coefficient) :
    descendant F J hs Z psi I cal hd b hb 1 (fun _ ↦ a) =
      ancestor F J hs Z psi I b hb 1 (fun _ ↦ a) +
        ancestor F J hs Z psi I 0 h0 0 (fun _ ↦ cal 1 b a) := by
  have upd {W : Type} (x y : W) : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  let tail (p : B × B) := if h : p.1 ∈ D.bounded E then
    ancestor F J hs Z psi I p.1 h 0 (fun _ ↦ cal 1 p.2 a) else 0
  have ht : (∑ p : ↥(D.positiveTailSplittings b), tail p.val) = tail (0, b) := by
    rw [Finset.sum_coe_sort, hp, Finset.sum_singleton]
  simp only [descendant, Finset.univ_unique, Fin.default_eq_zero, Finset.toList_singleton,
    reduceWith, transferPower, Pi.zero_def, upd, dif_pos hb]
  change _ + ∑ p : ↥(D.positiveTailSplittings b), tail p.val = _
  rw [ht]
  simp only [tail, dif_pos h0, zero_add]
  rfl

end AxiomaticGW.GKM.PacketDescendant
