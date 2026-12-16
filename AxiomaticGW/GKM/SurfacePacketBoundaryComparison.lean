/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundaryRealization

/-! # Comparing a submitted packet with its geometric boundary pullback

The difference of the two classes is a finite weighted sum over just those input
strata that survive the dimension bound and have nonzero coefficient in the
requested curve class. Thus a proof for one packet may use cancellations among
different strata in its input. The geometric pullback and the graph realization
in each summand are the ones supplied by the ordered normalization. -/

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

/-- Strata with nonzero weight in this curve class through both the packet order
and the dimension of the normalization. The weights use the submitted surface basis. -/
def surfaceBoundaryInputs (g d : ℕ) (a : S → ι → NovikovSeries D K) :
    Finset (TautologicalStratum g S) := by
  classical
  exact (TautologicalStratum.boundedStrata S g (min n d)).filter (fun x ↦
    frame.surfaceTermWeight c β hβ x a ≠ 0)

theorem mem_surfaceBoundaryInputs {g d : ℕ} (a : S → ι → NovikovSeries D K)
    (x : TautologicalStratum g S) :
    x ∈ frame.surfaceBoundaryInputs c β hβ g d a ↔
      x.codimension ≤ n ∧ x.codimension ≤ d ∧ frame.surfaceTermWeight c β hβ x a ≠ 0 := by
  classical
  rw [surfaceBoundaryInputs, Finset.mem_filter, TautologicalStratum.mem_boundedStrata,
    le_min_iff, and_assoc]

private theorem discrepancy {M : Type*} [AddCommGroup M] [Module K M] {g : ℕ}
    (Y : StrataRealization C g S) (a : S → ι → NovikovSeries D K) (B : OrderedBoundary S)
    (p : C.H g S →ₗ[K] M) (L : (MarkedClass S →₀ K) →ₗ[K] M) (d : ℕ)
    (hd : ∀ x : TautologicalStratum g S, d < x.codimension →
      p (Y.map (StrataModule.basis x)) = L (extend K (rawBasis x B))) :
    p (frame.surfaceClass c β hβ g Y a) - L (frame.surfaceBoundaryCurve c β hβ g a B) =
      ∑ x ∈ frame.surfaceBoundaryInputs c β hβ g d a, frame.surfaceTermWeight c β hβ x a •
        (p (Y.map (StrataModule.basis x)) - L (extend K (rawBasis x B))) := by
  classical
  let w (x : TautologicalStratum g S) := frame.surfaceTermWeight c β hβ x a
  change p (∑ x ∈ TautologicalStratum.boundedStrata S g n, w x • Y.map (StrataModule.basis x)) -
    L (curvePacket c g (fun j ↦ P *ᵥ a j) B ⟨β, hβ⟩) = _
  rw [map_sum, realize_curvePacket]
  change (∑ x ∈ _, p (w x • Y.map (StrataModule.basis x))) -
    (∑ x ∈ _, w x • L (extend K (rawBasis x B))) = _
  simp only [map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (TautologicalStratum.mem_boundedStrata ..).mpr
      ((frame.mem_surfaceBoundaryInputs c β hβ a x).mp hx).1
  · intro x hx hn
    by_cases hw : frame.surfaceTermWeight c β hβ x a = 0
    · rw [hw, zero_smul]
    · have high : d < x.codimension := by
        by_contra! h
        exact hn ((frame.mem_surfaceBoundaryInputs c β hβ a x).mpr
          ⟨(TautologicalStratum.mem_boundedStrata ..).mp hx, h, hw⟩)
      rw [hd x high, sub_self, smul_zero]

open GiventalRefinementHandleRealization in
/-- Geometric minus graph restriction along a handle, with every surviving source
stratum and its original curve-specific weight. The two new markings are ordered. -/
theorem surface_handle_discrepancy {g : ℕ} (s : StableArity (g + 1) S)
    (Y : StrataRealization C (g + 1) S) (Z : StrataRealization C g (Option (Option S)))
    (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let d := StableArity.dimension g (Option (Option S))
    let L := realize Z
    C.nonseparating g S s (frame.surfaceClass c β hβ (g + 1) Y a) -
      L (frame.surfaceBoundaryCurve c β hβ (g + 1) a B) =
      ∑ x ∈ frame.surfaceBoundaryInputs c β hβ (g + 1) d a, frame.surfaceTermWeight c β hβ x a •
        (C.nonseparating g S s (Y.map (StrataModule.basis x)) - L (extend K (rawBasis x B))) := by
  dsimp only
  apply discrepancy frame c β hβ Y a (OrderedBoundary.handle s)
    (C.nonseparating g S s).toLinearMap (realize Z)
  intro x hx
  rw [realize_rawBasis_eq_zero Z s x _ hx]
  exact C.eq_zero_of_dimension_lt g _ (StableArity.double_option_iff.mpr s) _ _
    (C.nonseparating_degree g S s _ _ (Y.map_basis_degree x)) hx

open GiventalRefinementSeparatingRealization in
/-- Geometric minus graph restriction on the two components of a separating
boundary, indexed in their prescribed order and labelled by the original markings. -/
theorem surface_separating_discrepancy (B : OrderedBoundary S) (h : left B ≠ right B)
    (Y : StrataRealization C B.graph.totalGenus S)
    (ZL : StrataRealization C _ (Option (Mark B (left B))))
    (ZR : StrataRealization C _ (Option (Mark B (right B)))) (a : S → ι → NovikovSeries D K) :
    let d := StableArity.dimension (B.graph.genus (left B)) (Option (Mark B (left B))) +
      StableArity.dimension (B.graph.genus (right B)) (Option (Mark B (right B)))
    let L := realize B ZL ZR h
    geometricPullback B C h (frame.surfaceClass c β hβ B.graph.totalGenus Y a) -
      L (frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B) =
      ∑ x ∈ frame.surfaceBoundaryInputs c β hβ B.graph.totalGenus d a,
        frame.surfaceTermWeight c β hβ x a •
          (geometricPullback B C h (Y.map (StrataModule.basis x)) - L (extend K (rawBasis x B))) :=
  discrepancy frame c β hβ Y a B (geometricPullback B C h).toLinearMap (realize B ZL ZR h) _
    (fun x hx ↦ pullback_eq_refinement_of_dimension_lt B ZL ZR h Y x hx)

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
