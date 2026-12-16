/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovClassical
public import AxiomaticGW.GKM.SurfacePacketMetricContraction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Sewing with a constant metric in the surface basis

The idempotent norms and the basis matrices may move in the Novikov
window. If the transported metric is constant, its inverse is constant
too. At a node the entire curve class then belongs to the lower-genus
packet. No separate invertibility certificate for the constant matrix
is needed.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovGraphAction GiventalNovikovJet GiventalNovikovEdge
open GiventalNovikovClassical (zeroCoeff zeroCoeff_project)
open GiventalGraphNode GiventalEllipticHandleContraction

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (η₀ : Matrix ι ι K) (hη : η = η₀.map (NovikovSeries.C D))

include hη

/-- Augmenting the inverse equation supplies an actual inverse over the
ground ring. Lifting the equation back into the quotient gives the
claimed constant inverse by uniqueness. -/
theorem surfaceInverseMetric_flat :
    frame.surfaceInverseMetric c = (η₀⁻¹.map (NovikovSeries.C D)).map (project D E) := by
  have h₀ : η₀ * (frame.surfaceInverseMetric c).map (zeroCoeff D E) = 1 := by
    have ha := congrArg ((zeroCoeff D E).mapMatrix (m := ι)) (frame.mul_surfaceInverseMetric c)
    have he : (η.map (project D E)).map (zeroCoeff D E) = η₀ := by
      rw [hη]
      ext i j
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, zeroCoeff_project,
        NovikovSeries.coeff_C_zero]
    rw [map_mul, map_one, RingHom.mapMatrix_apply, he, RingHom.mapMatrix_apply] at ha
    exact ha
  have hinv : η₀ * η₀⁻¹ = 1 := by rw [Matrix.inv_eq_right_inv h₀, h₀]
  apply Matrix.right_inv_eq_right_inv (frame.mul_surfaceInverseMetric c)
  rw [hη, ← Matrix.map_mul, ← Matrix.map_mul, hinv]
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_one, map_one]

/-- All positive curve coefficients of the transported inverse vanish. -/
theorem surfaceInverseMetric_flat_coeffAt (β : B) (hb : β ∈ D.bounded E) (j k : ι) :
    coeffAt ⟨β, hb⟩ (frame.surfaceInverseMetric c j k) = if β = 0 then η₀⁻¹ j k else 0 := by
  rw [frame.surfaceInverseMetric_flat c η₀ hη, Matrix.map_apply, Matrix.map_apply, coeffAt_project]
  change NovikovSeries.C D (η₀⁻¹ j k) β = _
  by_cases h : β = 0
  · subst β
    rw [if_pos rfl, NovikovSeries.coeff_C_zero]
  · rw [if_neg h]
    exact NovikovSeries.coeff_C_ne D h _

/-- The metric convolution collapses to the splitting `(0, β)` for
any family of values depending on the remaining bounded curve. -/
theorem surfaceInverseMetric_convolution_flat (β : B) (hb : β ∈ D.bounded E) (j k : ι)
    {M : Type*} [AddCommMonoid M] [Module K M] (w : ∀ γ, γ ∈ D.bounded E → M) :
    (∑ b : ↥(D.splittings β),
      coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩
        (frame.surfaceInverseMetric c j k) • w b.val.2 (split_bounded hb b.val b.property).2) =
      η₀⁻¹ j k • w β hb := by
  let z : ↥(D.splittings β) := ⟨(0, β), (D.mem_splittings _ _ _).mpr (zero_add β)⟩
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · rw [frame.surfaceInverseMetric_flat_coeffAt c η₀ hη, if_pos (show z.val.1 = 0 from rfl)]
  · intro b _ hne
    have hn : b.val.1 ≠ 0 := by
      intro he
      have hs := (D.mem_splittings _ _ _).mp b.property
      rw [he, zero_add] at hs
      exact hne (Subtype.ext (Prod.ext he hs))
    rw [frame.surfaceInverseMetric_flat_coeffAt c η₀ hη, if_neg hn, zero_smul]

variable [Algebra ℚ K] {S : Type} [Fintype S] {C : StableCurveCohomology K}
/-- The graph symmetry factors use the rational structure of the energy quotient. -/
local instance surfaceFlatMetricRat : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- Contract two ordered flags with the inverse of the original constant
surface metric. The graph and all its insertions retain the requested
curve class, with no positive-degree summand assigned to the pairing. -/
theorem surface_node_contraction_flat (β : B) (hb : β ∈ D.bounded E)
    (l : ℕ) (Z : StrataRealization C l (Option (Option S))) (a : S → ι → NovikovSeries D K) :
    (∑ i, (factors c).graphClass
      (fun w ↦ coeffAt ⟨β,hb⟩ (project D E (h i) * w)) l Z (inputs i (fun s ↦ P *ᵥ a s))) =
      ∑ j, ∑ k, η₀⁻¹ j k • frame.surfaceClass c β hb l Z
        (nodeInputs a (Pi.single j 1) (Pi.single k 1)) := by
  rw [frame.surface_node_contraction c β hb l Z a]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  exact frame.surfaceInverseMetric_convolution_flat c η₀ hη β hb j k
    (fun γ hγ ↦ frame.surfaceClass c γ hγ l Z (nodeInputs a (Pi.single j 1) (Pi.single k 1)))

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
