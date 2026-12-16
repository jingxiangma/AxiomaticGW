/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalBoundaryPrecision
public import AxiomaticGW.GKM.GiventalEllipticTwoCoefficients
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometry
public import AxiomaticGW.GKM.GiventalFourPointUnit

/-! # The full nonseparating boundary of the twice-marked elliptic graph class

The four-point normalization retains the fundamental term and codimension one.
The realized elliptic loop restricts to zero. The separating elliptic term
restricts to the collision of the two old marks. In the inverse-metric
contraction two flagged cotangents cancel exactly the two transverse channels
which put the flags on different rational components.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalEllipticTwoSewing
open TautologicalStratum GiventalEllipticTwoFrame GiventalEllipticTwoGeometry
open GiventalEllipticTwoCoefficients GiventalGraphAction
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction

local notation "four" => WDVV.stableArity

variable {A I W L : Type*} [CommRing A] [Algebra ℚ A] [Fintype I]
    [CommRing L] [Algebra ℚ L] {N : ℕ} {M : StableCurveCohomology L}

/-- Evaluate the actual boundary pullback on the complete six-stratum elliptic frame. -/
theorem pull_eq (J : Factors N A I W) (hn : 1 ≤ N) (out : A →+ L)
    (Z : StrataRealization M 1 (Fin 2)) (a : Fin 2 → W) (η : M.H 0 (Fin 4))
    (hz : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1)
    (ht : pull M (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) = η ∧
      (∀ i, pull M (Z.map (StrataModule.basis (psi i))) = η) ∧
      pull M (Z.map (StrataModule.basis tail)) = η ∧
      pull M (Z.map (StrataModule.basis irreducible)) = 0) :
    pull M (J.graphClass out 1 Z a) =
      out (J.stratumCoefficient (fundamental 1 _ stable) a) • (1 : M.H 0 (Fin 4)) +
      out (J.stratumCoefficient (kappaGenerator 1 _ stable 1) a +
        (J.stratumCoefficient (psi 0) a + J.stratumCoefficient (psi 1) a) +
        J.stratumCoefficient tail a) • η := by
  obtain ⟨hk, hp, hb, hi⟩ := ht
  have cut (d : ℕ) (hd : 1 < d) (x : M.H 1 (Fin 2)) (hx : x ∈ (M.H 1 (Fin 2)).degree d) :
      (pull M).toLinearMap x = 0 := by
    change M.rename 0 _ _ _ _ _ (M.nonseparating 0 _ stable x) = 0
    rw [M.eq_zero_of_dimension_lt 0 _ (StableArity.double_option_iff.mpr stable) d _
      (M.nonseparating_degree 0 _ stable d x hx) (by simpa [StableArity.dimension] using hd),
      map_zero]
  change (pull M).toLinearMap (J.graphClass out 1 Z a) = _
  rw [GiventalBoundaryPrecision.map_sum_at J hn out Z a _ cut,
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2)) from Subsingleton.elim _ _,
    sum_frame]
  simp only [AlgHom.toLinearMap_apply, hz, map_one, hk, hp, hb, hi, smul_zero,
    map_add, add_smul, add_zero]
  abel

variable {B K : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [DecidableEq I] {D : EffectiveCurveMonoid B} {E : ℕ} {g h : I → NovikovSeries D K}
    {R : ℕ → Matrix I I (NovikovSeries D K)} {T : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- Sewing after any additive evaluation of a complete Novikov coefficient. The inverse
metric is multiplied into each source graph weight before the evaluation. -/
theorem sewing_map (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (out : Coefficients D K E →+ L) (a : Fin 2 → I → NovikovSeries D K)
    (Z : StrataRealization M 1 (Fin 2)) (V : StrataRealization M 0 (Fin 4))
    (η : M.H 0 (Fin 4)) (hz : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1)
    (hv : V.map (StrataModule.basis (fundamental 0 _ four)) = 1)
    (ht : pull M (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) = η ∧
      (∀ i, pull M (Z.map (StrataModule.basis (psi i))) = η) ∧
      pull M (Z.map (StrataModule.basis tail)) = η ∧
      pull M (Z.map (StrataModule.basis irreducible)) = 0)
    (hs : V.map (StrataModule.basis (kappaGenerator 0 _ four 1)) = η ∧
      (∀ s, V.map (StrataModule.basis (markedPsi s)) = η) ∧
      ∀ t, V.map (StrataModule.basis (WDVV.columns t)) = η) :
    pull M ((factors c).graphClass out 1 Z a) =
      ∑ i, (factors c).graphClass (fun x ↦ out (project D E (h i) * x)) 0 V (inputs i a) := by
  rw [pull_eq _ hn out Z a η hz ht]
  have right (i : I) := GiventalFourPointUnit.graphClass_eq (factors c) hn
    (out.comp (AddMonoidHom.mulLeft (project D E (h i)))) V (inputs i a) η hv hs.1 hs.2.1 hs.2.2
  change _ = ∑ i, (factors c).graphClass
    (out.comp (AddMonoidHom.mulLeft (project D E (h i)))) 0 V (inputs i a)
  simp only [right, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← map_sum]
  rw [fundamental_sewing, divisor_sewing c hn]

variable {C : StableCurveCohomology (Coefficients D K E)}

/-- Over the moving Novikov ring the nonseparating restriction is the inverse-metric
contraction of the full four-point class, at any verified loop order at least one. -/
theorem sewing (c : Certified D E N g h R T) (hn : 1 ≤ N) (a : Fin 2 → I → NovikovSeries D K)
    (Z : StrataRealization C 1 (Fin 2)) (V : StrataRealization C 0 (Fin 4))
    (η : C.H 0 (Fin 4)) (hz : Z.map (StrataModule.basis (fundamental 1 _ stable)) = 1)
    (hv : V.map (StrataModule.basis (fundamental 0 _ four)) = 1)
    (ht : pull C (Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1))) = η ∧
      (∀ i, pull C (Z.map (StrataModule.basis (psi i))) = η) ∧
      pull C (Z.map (StrataModule.basis tail)) = η ∧
      pull C (Z.map (StrataModule.basis irreducible)) = 0)
    (hs : V.map (StrataModule.basis (kappaGenerator 0 _ four 1)) = η ∧
      (∀ s, V.map (StrataModule.basis (markedPsi s)) = η) ∧
      ∀ t, V.map (StrataModule.basis (WDVV.columns t)) = η) :
    pull C ((factors c).graphClass id 1 Z a) =
      ∑ i, project D E (h i) • (factors c).graphClass id 0 V (inputs i a) := by
  change pull C ((factors c).graphClass (AddMonoidHom.id _) 1 Z a) = _
  rw [sewing_map c hn (AddMonoidHom.id _) a Z V η hz hv ht hs]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Factors.graphClass, Finset.smul_sum, smul_smul, AddMonoidHom.id_apply, id_eq]

end AxiomaticGW.GKM.GiventalEllipticTwoSewing
