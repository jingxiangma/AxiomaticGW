/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCorollaGeometricExpansion
public import AxiomaticGW.GKM.SurfacePacketBoundary
public import AxiomaticGW.GKM.GiventalRefinementEvaluation
public import AxiomaticGW.GKM.GiventalRefinementHandleRealization
public import AxiomaticGW.GKM.GiventalRefinementSeparatingRealization

/-! # Realizing the full refinement sum of a surface packet

A researcher can evaluate the ordered common-refinement expansion of an imported
packet on the connected normalization or on the two separating components.
Only strata through the dimension of the normalization contribute. Identifying
these realized sums with the ambient geometric pullback also requires the
geometric comparison for the individual input strata.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementPacket
open GiventalRefinementEvaluation GiventalNovikovEdge GiventalNovikovGraphAction

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {S : Type} [Fintype S] {C : StableCurveCohomology K}

/-- A marked boundary graph combination in one retained curve class of the submitted frame. -/
def surfaceBoundaryCurve (_frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    (g : ℕ) {S : Type} [Fintype S] (a : S → ι → NovikovSeries D K) (B : OrderedBoundary S) :
    MarkedClass S →₀ K :=
  curvePacket c g (fun j ↦ P *ᵥ a j) B ⟨β, hβ⟩

theorem surfaceBoundaryCurve_apply (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) (q : MarkedClass S) :
    frame.surfaceBoundaryCurve c β hβ g a B q =
      coeffAt ⟨β, hβ⟩ (frame.surfaceFormalBoundary c g a B q) :=
  rfl

open GiventalCorollaGeometricExpansion GiventalRefinementDecoration GiventalCorollaMultiplicity in
/-- Contribution of one supported smooth input at a specific ordered boundary monomial.
The coefficient multiplies the original surface-basis weight by the exact transfer
polynomial coefficient, including the multiplicities of repeated kappa factors. -/
theorem surface_smooth_boundary_coefficient {g : ℕ} (s : StableArity g S) (κ : ℕ+ →₀ ℕ)
    (d : S → ℕ) (B : OrderedBoundary S) (hg : B.graph.totalGenus = g)
    (u : Symbol (bare B.graph) →₀ ℕ) (a : S → ι → NovikovSeries D K) :
    let x := TautologicalStratum.oneVertex g S s κ d
    let m := canonical B s κ d
    let q := term (bare B.graph) (B.edge, B.first) u
    (frame.surfaceTermWeight c β hβ x a • extend K (rawBasis x B)) q =
      frame.surfaceTermWeight c β hβ x a *
        algebraMap ℚ K
          ((polynomial m (GiventalRefinementGeometricComparison.smoothFibre m)).coeff u) := by
  dsimp only
  have one : order (TautologicalStratum.oneVertex g S s κ d) = 1 :=
    GiventalGraphAction.Factors.decoratedCorolla_automorphismCount g s κ d
  rw [rawBasis, one, Nat.cast_one, one_smul, Finsupp.smul_apply, extend_apply,
    smooth_coefficient B s κ d hg u, smul_eq_mul]

open Classical in
/-- The entire marked-graph packet realized on the connected normalization of a
handle. Strata beyond the dimension of this normalization contribute zero. -/
theorem surface_handle_realization {g : ℕ} (s : StableArity (g + 1) S)
    (Z : StrataRealization C g (Option (Option S))) (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let d := StableArity.dimension g (Option (Option S))
    let L := GiventalRefinementHandleRealization.realize Z
    L (frame.surfaceBoundaryCurve c β hβ (g + 1) a B) =
      ∑ x ∈ TautologicalStratum.boundedStrata S (g + 1) (min n d),
        frame.surfaceTermWeight c β hβ x a • L (extend K (rawBasis x B)) := by
  dsimp only
  exact realize_curvePacket_at (GiventalRefinementHandleRealization.realize Z) c (g + 1)
    (fun j ↦ P *ᵥ a j) (OrderedBoundary.handle s) ⟨β, hβ⟩ _
    (fun x hx ↦ GiventalRefinementHandleRealization.realize_rawBasis_eq_zero Z s x _ hx)

open GiventalRefinementSeparatingRealization in
open Classical in
/-- The entire packet on the tensor of the two labelled separating components,
through the sum of their dimensions. The first component is selected by the ordered flag. -/
theorem surface_separating_realization (B : OrderedBoundary S) (h : left B ≠ right B)
    (ZL : StrataRealization C _ (Option (Mark B (left B))))
    (ZR : StrataRealization C _ (Option (Mark B (right B)))) (a : S → ι → NovikovSeries D K) :
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B ZL ZR h
    L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ x ∈ TautologicalStratum.boundedStrata S B.graph.totalGenus (min n d),
        frame.surfaceTermWeight c β hβ x a • L (extend K (rawBasis x B)) := by
  dsimp only
  exact realize_curvePacket_at (realize B ZL ZR h) c B.graph.totalGenus
    (fun j ↦ P *ᵥ a j) B ⟨β, hβ⟩ _
    (fun x hx ↦ realize_rawBasis_of_dimension_lt B ZL ZR h (factor_stable B h _)
      (factor_stable B h _) x hx)

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
