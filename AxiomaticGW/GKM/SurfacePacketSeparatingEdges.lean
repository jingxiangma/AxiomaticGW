/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalCoincidentTransport
public import AxiomaticGW.GKM.SurfacePacketBoundaryRealization

/-! # Separating-edge contributions in the imported surface basis

Incompatible marked splits have zero weight in the formal pullback, even when
their ambient graph coefficient is nonzero. A labelled one-edge input restricted
to its own split contributes the two signed normal cotangent insertions when
markings or the unique positive-genus component distinguish both sides. Both
identities retain the full curve class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalBoundaryType GiventalRefinementOrbits
open GiventalRefinementPacket GiventalRefinementEvaluation GiventalCrossedRefinement
open GiventalCoincidentSplit GiventalSharedEdgeExpansion
variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E m P Q η u)
    (c : GiventalNovikovJet.Certified D E n m v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {S : Type} [Fintype S]

/-- A labelled representative certifies a four-mark crossing or a crossing
where positive genus accounts for the absence of complementary markings. -/
def hasCrossedSplit {g : ℕ} (x : TautologicalStratum g S) (B : OrderedBoundary S) : Prop :=
  ∃ (H : DecoratedStableGraph S) (hg : H.graph.totalGenus = g),
    x = TautologicalStratum.mk H hg ∧ (Crossed H B ∨ RationalCrossed H B)

open Classical in
/-- The full curve coefficient is the sum over the inputs left after excluding
incompatible marked partitions. The filter can use any labelled representative. -/
theorem surface_boundary_uncrossed (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) :
    frame.surfaceBoundaryCurve c β hβ g a B =
      ∑ x ∈ TautologicalStratum.boundedStrata S g n with ¬ hasCrossedSplit x B,
        frame.surfaceTermWeight c β hβ x a • extend K (rawBasis x B) := by
  apply (curvePacket_raw c g _ B ⟨β, hβ⟩).trans
  symm
  apply Finset.sum_filter_of_ne
  rintro x _ hn ⟨H, hg, rfl, hc⟩
  have hz := hc.elim (rawBasis_eq_zero H B hg) (rawBasis_rational_eq_zero H B hg)
  exact hn (by rw [hz, extend, Finsupp.mapRange_zero, smul_zero])

open Classical in
/-- Evaluate the self-boundary of one supported stratum in the original
surface frame, keeping the exact complementary sum for that curve class. -/
theorem surface_boundary_marked_self (H : DecoratedStableGraph S) (B : OrderedBoundary S)
    (i : H.graph.Iso B.graph)
    (sep : B.graph.endpoint B.edge B.first ≠ B.graph.endpoint B.edge (Equiv.swap 0 1 B.first))
    (anchors : Anchored (bare B.graph)) (a : S → ι → NovikovSeries D K)
    (degree : H.codimension ≤ n) :
    let x := TautologicalStratum.mk H i.totalGenus_eq
    frame.surfaceBoundaryCurve c β hβ B.graph.totalGenus a B =
      frame.surfaceTermWeight c β hβ x a •
        extend K (signedExcess (H := H) B i (B.edge, B.first)) +
      ∑ y ∈ (TautologicalStratum.boundedStrata S B.graph.totalGenus n).erase x,
        frame.surfaceTermWeight c β hβ y a • extend K (rawBasis y B) := by
  classical
  dsimp only
  let x := TautologicalStratum.mk H i.totalGenus_eq
  let w (y : TautologicalStratum B.graph.totalGenus S) :=
    frame.surfaceTermWeight c β hβ y a • extend K (rawBasis y B)
  have hx := (TautologicalStratum.mem_boundedStrata S _ n x).mpr degree
  refine (curvePacket_raw c _ _ B ⟨β, hβ⟩).trans ?_
  refine (Finset.add_sum_erase _ w hx).symm.trans ?_
  exact congrArg (· + _) (congrArg (fun z ↦ frame.surfaceTermWeight c β hβ x a • extend K z)
    (rawBasis_self_iso H B i sep anchors))

open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalRefinementTerms GiventalRefinementDecoration

open Classical in
/-- The signed multiplicity at the requested exponent is multiplied by exactly
the submitted graph's full curve coefficient in the original surface basis.
The two branch tests use the input's own numbering and original decorations. -/
theorem surface_boundary_self_coordinate (H : DecoratedStableGraph S) (t : Flag H)
    (one : ∀ j, j = t.1) (sep : atFlag H t ≠ atFlag H (mate t)) (anchors : Anchored H)
    (a : S → ι → NovikovSeries D K) (u : Symbol H →₀ ℕ) :
    let x := TautologicalStratum.mk H rfl
    let w := frame.surfaceTermWeight c β hβ x a
    (w • extend K (rawBasis x (boundary H t one))) (term (bare H.graph) t u) =
      w * algebraMap ℚ K
        (-((if indices H + Finsupp.single (.flag t) 1 = u then 1 else 0) +
          (if indices H + Finsupp.single (.flag (mate t)) 1 = u then 1 else 0))) := by
  classical
  dsimp only
  rw [Finsupp.smul_apply, extend_apply, rawBasis_self_coefficient H t one sep anchors u,
    smul_eq_mul]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
