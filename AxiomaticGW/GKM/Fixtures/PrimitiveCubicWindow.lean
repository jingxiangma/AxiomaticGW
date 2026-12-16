/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLoop
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicTransport
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow
public import AxiomaticGW.GKM.GiventalNovikovCubic

/-! # A normalized cubic candidate in the first positive energy window

The coefficient in each retained primitive direction solves the normalized
commutator equations. Applying those equations to the geometric calibration
remains a separate hypothesis. The finite jet certificate is unconditional.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow

open EquivariantCoefficients SemisimpleCalibration FirstOrderFixedPoints Matrix
open BlowupQuantumIdempotents (Index Direction)
open GiventalNovikovJet (cubicLoop cubicTranslation energyIdeal)
open PrimitiveCubicLoop (cubic)
open PrimitiveBlowupPacket (representative_curve)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open EllipticClassicalDiagonal (tangent)
open GenusTwoClassicalCubic (cubicLog)
open PrimitiveTaylorTranslation (offDiagonal)

variable (X : SurfaceTarget)

/-- With zero diagonal gauge the linear loop is the first pure Taylor coefficient. -/
theorem linear_eq_offDiagonal (t : Direction X) (i j : Index X) :
    PrimitiveElliptic.linear X t 0 i j = offDiagonal X t 1 i j := by
  rw [PrimitiveElliptic.linear, diagonal_zero', add_zero]
  rfl

/-- Cubic coefficient with the same support and frame as the previous two orders. -/
def cubicSeries (i j : Index X) : NovikovSeries X.effective Coefficient :=
  representative X Coefficient (cubic X i j)

theorem cubic_zero (i j : Index X) :
    cubicSeries X i j 0 = diagonal (fun k ↦ bernoulliOne X k ^ 3 / 6 + cubicLog X k) i j := by
  rw [cubicSeries, representative_zero, PrimitiveCubicLoop.cubic_constant]

/-- Bind the full positive coefficient to the normalized transport problem. -/
theorem cubic_curve (d : Fin (count X)) :
    (fun i j ↦ cubicSeries X i j (curve X d)) =
      PrimitiveCubicTransport.cubic X (direction X d) := by
  funext i j
  rw [cubicSeries, representative_curve, PrimitiveCubicLoop.cubic_coefficient,
    PrimitiveCubicTransport.cubic]
  abel

/-- The finite certificate checks every curve in the window using the moving norms. -/
theorem certified_three :
    GiventalNovikovJet.Certified X.effective (bound X) 3 (seriesNorm X) (seriesInverseNorm X)
      (cubicLoop X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X))
      (cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)) := by
  apply GiventalNovikovJet.certified_cubic _ _ _ _ _ _ _ (certified_two X)
  intro i j
  have h := PrimitiveCubicLoop.metric X
  have hg : (presentation X).gram = diagonal (norm (presentation X).request.euler
      (presentation X).pairs (presentation X).weights) := by
    funext k l
    exact (presentation X).projector_metric k l
  rw [hg] at h
  have e := congrFun (congrFun h i) j
  rw [Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.mul_apply,
    Matrix.mul_apply] at e
  simpa only [mul_diagonal, transpose_apply, seriesNorm, seriesLoop, quadraticSeries, cubicSeries,
    map_add, map_mul, map_sum, mk_representative] using congrArg (exportHom X Coefficient) e

local notation "T" =>
  cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)

/-- The unit correction in the packet is computed in the full Novikov ring.
Projection to the retained window agrees with the square-zero presentation. -/
theorem translation_four (i : Index X) (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X)) :
    T 4 i b = representative X Coefficient (PrimitiveCubicLoop.translation X i) b := by
  suffices h : Ideal.Quotient.mk (energyIdeal X.effective (bound X)) (T 4 i) =
      Ideal.Quotient.mk _ (representative X Coefficient (PrimitiveCubicLoop.translation X i)) from
    (GiventalNovikovJet.quotient_eq_iff _ _ _ _).mp h b hb
  simp only [cubicTranslation, PrimitiveCubicLoop.translation, mulVec, dotProduct, Pi.one_apply,
    mul_one, Matrix.sub_apply, Matrix.mul_apply, seriesLoop, quadraticSeries, cubicSeries,
    map_sum, map_sub, map_mul, mk_representative]

theorem translation_four_zero (i : Index X) :
    T 4 i 0 = bernoulliOne X i ^ 3 / 6 + cubicLog X i := by
  rw [translation_four X i 0 ((X.effective.mem_bounded _ _).mpr (by
    simp only [map_zero, Nat.zero_le])), representative_zero,
    PrimitiveCubicLoop.translation_constant]

theorem translation_four_curve (d : Fin (count X)) (i : Index X) :
    T 4 i (curve X d) =
      ∑ j, (offDiagonal X (direction X d) 3 i j - bernoulliOne X i *
        offDiagonal X (direction X d) 2 i j + bernoulliOne X i ^ 2 / 2 *
          PrimitiveElliptic.linear X (direction X d) 0 i j) := by
  have hb : curve X d ∈ X.effective.bounded (bound X) := by
    rw [bounded_frame]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d))
  rw [translation_four X i _ hb, representative_curve,
    PrimitiveCubicLoop.translation_coefficient]

/-- The constant coefficient in the signed tangent character convention. -/
theorem cubic_zero_explicit (i j : Index X) :
    cubicSeries X i j 0 = diagonal (fun k ↦ bernoulliOne X k ^ 3 / 6 +
      ((tangent X k 0)⁻¹ ^ 3 + (tangent X k 1)⁻¹ ^ 3) / 360) i j := by
  simp only [cubic_zero, cubicLog, ClassicalBernoulliLoop.logWeight_three]

/-- The normalized off-diagonal recurrence plus the zero diagonal from extendibility. -/
theorem cubic_from_lower (d : Fin (count X)) (i j : Index X) :
    cubicSeries X i j (curve X d) = seriesLoop X i j (curve X d) *
      (bernoulliOne X j ^ 2 / 2) + quadraticSeries X i j (curve X d) /
        gap X (direction X d) i j := by
  have hc := congrFun (congrFun (cubic_curve X d) i) j
  rw [hc, seriesLoop, representative_curve, PrimitiveElliptic.linear_coefficient, Pi.zero_apply]
  by_cases h : i = j
  · subst j
    rw [PrimitiveCubicTransport.cubic_diagonal, PrimitiveElliptic.linear_diagonal,
      Pi.zero_apply, zero_mul, quadratic_curve, PrimitiveElliptic.linear_diagonal,
      Pi.zero_apply, zero_mul, offDiagonal, if_pos rfl, zero_add, zero_add, zero_div]
  have hq : quadraticSeries X i j (curve X d) =
      PrimitiveCubicTransport.second X (direction X d) i j := by
    rw [quadraticSeries, representative_curve, PrimitiveCubicTransport.second]
  rw [hq, add_comm, ← sub_eq_iff_eq_add, eq_div_iff (gap_ne_zero X _ i j h), mul_comm]
  exact PrimitiveCubicTransport.recurrence X _ i j h

/-- Ordered curve splittings in the coefficient of the quartic unit translation. -/
theorem translation_four_sum
    (L Q C : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient))
    (i : Index X) (b : X.Curve) :
    cubicTranslation X.effective L Q C 4 i b =
      ∑ j, (C i j b - (∑ s ∈ X.effective.splittings b,
        Q i j s.1 * GiventalNovikovJet.linearTranslation X.effective L 2 j s.2) -
          ∑ s ∈ X.effective.splittings b,
            L i j s.1 * GiventalNovikovJet.quadraticTranslation X.effective L Q 3 j s.2) := by
  change NovikovSeries.coeff X.effective b (((C - Q * L - L * (Q - L * L)) *ᵥ 1) i) = _
  rw [sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply,
    Pi.sub_apply, map_sub, map_sub, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 2
  · simp only [mulVec, dotProduct, Pi.one_apply, mul_one, map_sum, NovikovSeries.coeff_apply]
  · rw [mulVec, dotProduct, map_sum]
    rfl
  · rw [mulVec, dotProduct, map_sum]
    rfl

end AxiomaticGW.GKM.PrimitiveNovikovWindow
