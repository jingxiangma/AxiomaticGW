/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow
public import AxiomaticGW.GKM.GiventalEllipticTwoFrame

/-! # Divisor coefficients of the primitive two-marked packet

Pair each inverse-loop leg with a copy of the translation. The resulting
difference of transported states kills the diagonal of the loop before
curve extraction. The ordered self-gluing instead sees precisely the
classical diagonal and the motion of the two input states.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow.PairDivisor

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GiventalEllipticTwoFrame (stable psi irreducible)
open GiventalNovikovJet (quadraticLoop)
open BlowupQuantumIdempotents (Index)
open PrimitiveElliptic (moving)
open TautologicalStratum

variable (X : SurfaceTarget) (d : Fin (count X)) (j l : Index X)

/-- The original ordered toric inputs as constant Novikov vectors. -/
def inputs (s : Fin 2) : Index X → NovikovSeries X.effective Coefficient :=
  Pi.single (![j, l] s) 1

/-- The actual coefficient extracted from a single graph of the order-two jet. -/
def weight (x : TautologicalStratum 1 (Fin 2)) : Coefficient :=
  (frame X).surfaceTermWeight (certified_two X) (curve X d) (curve_mem X d) x (inputs X j l)

private theorem combine {A ι : Type*} [CommRing A] [Fintype ι]
    (R a : ι → A) (b u : A) :
    (∑ k, R k) * (u * b) + b * -(∑ k, R k * a k) =
      ∑ k, R k * ((u - a k) * b) := by
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem paired :
    (extract X Coefficient (∑ i, seriesNorm X i * seriesInverseNorm X i *
      (∑ k, seriesLoop X i k) * (forwardSeries X i j * forwardSeries X i l))).snd d +
    (extract X Coefficient (∑ i, seriesNorm X i * seriesInverseNorm X i *
      forwardSeries X i l * -(∑ k, seriesLoop X i k * forwardSeries X k j))).snd d =
    ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X (direction X d) i k *
      (((request X).restrictions i j - (request X).restrictions k j) *
        (request X).restrictions i l) := by
  simp only [map_sum, map_mul, map_neg, cancel_norm, one_mul, TrivSqZeroExt.snd_sum,
    Finset.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Pi.add_apply, ← TrivSqZeroExt.snd_add, combine, TrivSqZeroExt.snd_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : i = k
  · subst k
    simp only [sub_self, zero_mul, mul_zero, TrivSqZeroExt.snd_zero, Pi.zero_apply]
  · simp only [TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul,
      smul_eq_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, loop_zero, state_zero,
      extract_loop, diagonal_apply_ne _ he, zero_mul, zero_add, PrimitiveElliptic.linear,
      Matrix.add_apply, add_zero]
    exact mul_comm _ _

/-- The translation and the leg at the selected label leave an
off-diagonal difference times the opposite insertion. -/
theorem translation_leg (s : Fin 2) :
    weight X d j l (kappaGenerator 1 _ stable 1) + weight X d j l (psi s) =
    ∑ i, ∑ k, PrimitiveLoopTranslation.offDiagonal X (direction X d) i k *
      (((request X).restrictions i (![j, l] s) - (request X).restrictions k (![j, l] s)) *
        (request X).restrictions i (![j, l] (1 - s))) := by
  have he (i : Index X) :
      (∏ t ∈ (Finset.univ : Finset (Fin 2)).erase s, forwardSeries X i (![j, l] t)) =
        forwardSeries X i (![j, l] (1 - s)) := by
    rw [show (Finset.univ : Finset (Fin 2)).erase s = {1 - s} by fin_cases s <;> decide,
      Finset.prod_singleton]
  have hp (i : Index X) : (∏ t : Fin 2, forwardSeries X i (![j, l] t)) =
      forwardSeries X i (![j, l] s) * forwardSeries X i (![j, l] (1 - s)) := by
    rw [← he]
    exact (Finset.mul_prod_erase _ (fun t ↦ forwardSeries X i (![j, l] t))
      (Finset.mem_univ s)).symm
  have hs : (Pi.single s 1 : Fin 2 → ℕ) = fun t ↦ if t = s then 1 else 0 := by
    funext t
    exact Pi.single_apply _ _ _
  rw [weight, weight, kappaGenerator, psi, hs,
    GiventalNovikovFrame.Certified.surface_kappa_divisor_weight_of_loop _ _ _ _ (by decide),
    GiventalNovikovFrame.Certified.surface_psi_divisor_weight _ _ _ _ (by decide)]
  simp only [pow_one, inputs, mulVec_single_one, col_apply, quadraticLoop, hp, he]
  exact paired X d _ _

/-- The two branch orderings share one decorated loop orbit. Its primitive
linear diagonal is zero, leaving only the variation of the inputs. -/
theorem ordered_loop :
    weight X d j l irreducible =
      (∑ i, EllipticClassicalDiagonal.diagonal X i *
        (moving X (direction X d) ((request X).restrictions.col j) i *
          (request X).restrictions i l +
         moving X (direction X d) ((request X).restrictions.col l) i *
          (request X).restrictions i j)) / 2 := by
  rw [weight, irreducible,
    GiventalNovikovFrame.Certified.surface_loop_divisor_weight _ _ _ _ (by decide)]
  simp only [pow_zero, mul_one, Fin.prod_univ_two, inputs, cons_val_zero, cons_val_one,
    mulVec_single_one, col_apply, quadraticLoop, map_inv₀, map_ofNat, div_eq_mul_inv]
  apply congrArg (· * _)
  change (extract X Coefficient (∑ i, seriesInverseNorm X i * seriesLoop X i i *
    (seriesNorm X i * (forwardSeries X i j * forwardSeries X i l)))).snd d = _
  rw [map_sum, TrivSqZeroExt.snd_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul]
  rw [mul_mul_mul_comm, mul_comm (extract X Coefficient (seriesInverseNorm X i)), cancel_norm,
    one_mul]
  simp only [TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul,
    loop_zero, diagonal_apply_eq, state_zero, extract_loop, PrimitiveElliptic.linear_diagonal,
    Pi.zero_apply, mul_zero, add_zero, extract_state]
  ring

end AxiomaticGW.GKM.PrimitiveNovikovWindow.PairDivisor
