/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticTailGeometryData
public import AxiomaticGW.GKM.GiventalFivePointGeometryData
public import AxiomaticGW.GKM.GiventalSmallSplits
public import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # Realization data for all separating boundaries through dimension two

The five-point and elliptic calculations refer to the same family on the
components used for sewing. Naturality is required only in the range
where it is applied. The auxiliary realizations used in each geometric
calculation can be supplied locally.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalSmallSplits

open TautologicalStratum GiventalGraphAction
open GiventalEllipticTwoFrame (handleStable stable)
open GiventalFivePointLabels (Marks main)
open StableArity (zero_option_fin_two)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)

/-- Realization laws for the two boundary shapes with a positive-dimensional
factor. The four-point case follows from normalization and relabelling. -/
structure Geometry where
  /-- Renaming the external marks commutes with realization through dimension two. -/
  relabel : ∀ {g : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g S) (t : StableArity g T) (e : S ≃ T), StableArity.dimension g S ≤ 2 →
    (Z g S).RelabelCompatible (Z g T) s t e
  /-- Divisors for a rational curve split into components with three and two old labels. -/
  five : GiventalFivePointGeometry.Geometry (Z 0 Marks) (Z 0 (Option (Fin 3)))
    (Z 0 (Option (Fin 2)))
  /-- Elliptic and rational realizations for the two old labels on the tail. -/
  elliptic : GiventalEllipticTwoGeometricSewing.Geometry (Z 1 (Fin 2)) (Z 0 (Fin 4))
  /-- Realize the divisors on the elliptic branch of this split. -/
  operations : GiventalEllipticTailGeometry.Operations elliptic
  /-- The left branch uses the chosen family at the elliptic flag. -/
  left : elliptic.ellipticComponent = Z 1 (Option (Fin 0))
  /-- The right branch uses the same three-point realization as in the rational split. -/
  right : elliptic.rationalComponent = Z 0 (Option (Fin 2))

variable {Z} (G : Geometry Z)

include G

/-- Transport the normalized four-point class to two pairs of original marks. -/
theorem Geometry.four_one :
    (Z 0 (Fin 2 ⊕ Fin 2)).map (StrataModule.basis (fundamental 0 _
      (zero_option_fin_two.separating zero_option_fin_two))) = 1 := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm
  have h := G.relabel WDVV.stableArity (zero_option_fin_two.separating zero_option_fin_two)
    e (by decide) (fundamental 0 _ WDVV.stableArity)
  rw [G.elliptic.rational_one, map_one, Factors.eq_fundamental_of_codimension_zero
    (zero_option_fin_two.separating zero_option_fin_two)
      ((fundamental 0 _ WDVV.stableArity).relabel e) (by
        rw [relabel_codimension, fundamental_codimension])] at h
  exact h

/-- The split presentation is determined by naturality on the original
pair of labels. No separate choice of a split class is needed. -/
theorem Geometry.split_class (x : TautologicalStratum 1 (Fin 0 ⊕ Fin 2)) :
    (Z 1 (Fin 0 ⊕ Fin 2)).map (StrataModule.basis x) =
    G.elliptic.ellipticSplit.map (StrataModule.basis x) := by
  apply (C.rename 1 _ _ (handleStable.separating zero_option_fin_two) stable
    finSumFinEquiv).injective
  rw [← G.elliptic.elliptic_relabel, ← G.relabel _ _ _ (by decide)]

end AxiomaticGW.GKM.GiventalSmallSplits
