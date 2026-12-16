/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeRealization
public import AxiomaticGW.GKM.SurfacePacketBoundaryComparison

/-! # The singly cotangent-decorated elliptic loop in a finite surface packet

For an arbitrary test monomial on the ordered normalization, the contribution
of this loop is its submitted curve-class weight times the rational node
pairing. The remaining packet sum omits its graph isomorphism class once.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open GiventalEllipticSelfPullback GiventalHandleDecoratedLoop GiventalEllipticNodeExcess
open GiventalEllipticNodeRealization GiventalNodeFactorization GiventalBoundaryType
open GiventalRefinementHandleRealization GiventalRefinementPacket PointTarget

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {metric v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : GiventalNovikovFrame.Certified D E metric P Q η u)
    (c : GiventalNovikovJet.Certified D E n metric v R T) (β : Λ) (hβ : β ∈ D.bounded E)
    {S : Type} [Fintype S] (s : StableArity 1 S) (a : S → ι → NovikovSeries D K)
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ j V, [Fintype V] → StrataRealization C j V)
    (hp : (Z 0 (Option (Option S))).LegPsiCompatible ψ (StableArity.double_option_iff.mpr s))
    (h₁ : (Z 0 (Option (Option S))).map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _ (StableArity.double_option_iff.mpr s))) = 1)
    (b : Fin 2) (k : ℕ) (e : Old k ≃ S)
    (hc : ∀ i, (labelled k e i).expression.Compatible Z F N)
    (hd : ∀ i, (labelled k e i).expression.CotangentCompatible Z ψ)
    (G : GenusZeroPsiFormula ψ I) (d : Option (Option S) → ℕ)

include hp h₁ hc hd G in
/-- The rational signed node pairing multiplied by the original packet weight.
The numbered branch is supplied by the input graph. -/
theorem surface_elliptic_node_term_pairing :
    let sn := StableArity.double_option_iff.mpr s
    let x := TautologicalStratum.mk (source s b) (loop sn).graph_totalGenus
    let w := frame.surfaceTermWeight c β hβ x a
    I.integrate 0 _ sn (realize (Z 0 _) (w • extend K (rawBasis x (.handle s))) *
      ψ.monomial 0 _ sn d) = w * algebraMap ℚ K (pairing k e d) := by
  dsimp only
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul,
    integrate_raw_labelled F N ψ Z s hp h₁ b k e hc hd G d]

open Classical in
include hp h₁ hc hd G in
/-- Integrate the actual finite boundary packet. A supported singly decorated loop
is extracted once, and its complement retains all the other nonzero weights. -/
theorem surface_elliptic_node_packet_pairing :
    let sn := StableArity.double_option_iff.mpr s
    let x := TautologicalStratum.mk (source s b) (loop sn).graph_totalGenus
    let B := OrderedBoundary.handle s
    let L := realize (Z 0 (Option (Option S)))
    let z := ψ.monomial 0 _ sn d
    let inputs := frame.surfaceBoundaryInputs c β hβ 1
      (StableArity.dimension 0 (Option (Option S))) a
    I.integrate 0 _ sn (L (frame.surfaceBoundaryCurve c β hβ 1 a B) * z) =
      (if x ∈ inputs then frame.surfaceTermWeight c β hβ x a * algebraMap ℚ K (pairing k e d)
       else 0) + ∑ y ∈ inputs.erase x, frame.surfaceTermWeight c β hβ y a *
          I.integrate 0 _ sn (L (extend K (rawBasis y B)) * z) := by
  classical
  let sn := StableArity.double_option_iff.mpr s
  let x := TautologicalStratum.mk (source s b) (loop sn).graph_totalGenus
  let B := OrderedBoundary.handle s
  let L := realize (Z 0 (Option (Option S)))
  let z := ψ.monomial 0 _ sn d
  let inputs := frame.surfaceBoundaryInputs c β hβ 1 (StableArity.dimension 0 (Option (Option S))) a
  let w (y : TautologicalStratum 1 S) := frame.surfaceTermWeight c β hβ y a
  let f (y : TautologicalStratum 1 S) := I.integrate 0 _ sn (L (extend K (rawBasis y B)) * z)
  have expand : I.integrate 0 _ sn (L (frame.surfaceBoundaryCurve c β hβ 1 a B) * z) =
      ∑ y ∈ inputs, w y * f y := by
    rw [frame.surface_handle_realization c β hβ s (Z 0 _) a]
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    symm
    apply Finset.sum_filter_of_ne
    intro y _ hy h
    change w y = 0 at h
    exact hy (by rw [h, zero_mul])
  change I.integrate 0 _ sn _ = (if x ∈ inputs then w x * algebraMap ℚ K (pairing k e d)
    else 0) + ∑ y ∈ inputs.erase x, w y * f y
  rw [expand]
  by_cases hx : x ∈ inputs
  · rw [if_pos hx, ← Finset.add_sum_erase inputs (fun y ↦ w y * f y) hx]
    exact congrArg (fun v ↦ w x * v + _) (integrate_raw_labelled F N ψ Z s hp h₁ b k e hc hd G d)
  · rw [if_neg hx, zero_add, Finset.erase_eq_of_notMem hx]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
