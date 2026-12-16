/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundary

/-! # Comparing native localization strata with a semisimple surface packet

The two computations use the same labelled raw-pushforward basis. A witness
expresses their actual difference as a finite combination of rational relations,
with arbitrary character-field coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.StrataRealization

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {g : ℕ} {S : Type} [Fintype S]

attribute [local instance] strataRealizationModule

/-- A rational tautological relation can be inserted into the coefficient module
of a localized packet or a native fixed-locus expression. -/
def extendRational (row : StrataModule g S) : TautologicalStratum g S →₀ K :=
  Finsupp.mapRange (algebraMap ℚ K) (map_zero _) row

/-- Evaluating all extended coefficients gives the original rational-row realization. -/
theorem realize_extendRational (Z : StrataRealization C g S) (row : StrataModule g S) :
    Finsupp.linearCombination K (fun x ↦ Z.map (StrataModule.basis x)) (extendRational row) =
      Z.map row := by
  induction row using Finsupp.induction_linear with
  | zero => simp only [extendRational, Finsupp.mapRange_zero, map_zero]
  | add f h hf hh =>
    simp only [extendRational, Finsupp.mapRange_add (map_add (algebraMap ℚ K)), map_add] at *
    rw [hf, hh]
  | single i b =>
    have single : Finsupp.single i b = b • StrataModule.basis i := by
      rw [StrataModule.basis, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [extendRational, Finsupp.mapRange_single, Finsupp.linearCombination_single, single, map_smul]
    rfl

end AxiomaticGW.StrataRealization

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : Λ) (hb : β ∈ D.bounded E) {C : StableCurveCohomology K}
    {g : ℕ} {S : Type} [Fintype S]

/-- The finite graph expression of the semisimple action at exactly the requested
curve, with the original surface insertions and all graph weights intact. -/
def rawSurfaceClass (g : ℕ) (a : S → ι → NovikovSeries D K) : TautologicalStratum g S →₀ K := by
  classical
  exact ∑ y ∈ TautologicalStratum.boundedStrata S g n,
    Finsupp.single y (frame.surfaceTermWeight c β hb y a)

/-- Reading one graph coefficient preserves the imported weight through the
retained order, including the graph automorphism divisor already in the action. -/
theorem rawSurfaceClass_apply (a : S → ι → NovikovSeries D K) (x : TautologicalStratum g S) :
    frame.rawSurfaceClass c β hb g a x =
      if x.codimension ≤ n then frame.surfaceTermWeight c β hb x a else 0 := by
  classical
  simp only [rawSurfaceClass, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq', TautologicalStratum.mem_boundedStrata]

/-- Realizing the raw coefficients recovers the surface class used by the
descendant and boundary interfaces. -/
theorem realize_rawSurfaceClass (Z : StrataRealization C g S) (a : S → ι → NovikovSeries D K) :
    Finsupp.linearCombination K (fun x ↦ Z.map (StrataModule.basis x))
      (frame.rawSurfaceClass c β hb g a) = frame.surfaceClass c β hb g Z a := by
  simp only [rawSurfaceClass, map_sum, Finsupp.linearCombination_single]
  rfl

/-- A checked graph-coordinate identity with independently valid rational rows
compares the submitted action with a sum of native fixed-locus classes. Repeated
isomorphic graphs are added by the finitely supported coefficient module. -/
theorem surfaceClass_eq_localization_of_relations (Z : StrataRealization C g S)
    (a : S → ι → NovikovSeries D K) (loci : List (TautologicalStratum g S →₀ K))
    {m : ℕ} (rows : Fin m → StrataModule g S) (weights : Fin m → K)
    (witness : frame.rawSurfaceClass c β hb g a - loci.sum =
      ∑ i, weights i • StrataRealization.extendRational (rows i))
    (valid : ∀ i, Z.map (rows i) = 0) :
    frame.surfaceClass c β hb g Z a =
      Finsupp.linearCombination K (fun x ↦ Z.map (StrataModule.basis x)) loci.sum := by
  apply sub_eq_zero.mp
  rw [← frame.realize_rawSurfaceClass c β hb Z a, ← map_sub, witness, map_sum]
  simp only [map_smul, StrataRealization.realize_extendRational, valid, smul_zero,
    Finset.sum_const_zero]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
