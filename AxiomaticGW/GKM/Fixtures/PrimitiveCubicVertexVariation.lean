/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicWindow
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint
public import AxiomaticGW.GKM.Fixtures.GeneratorGraphProjection
import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticCoefficients

/-! # Vertex variation in the primitive cubic packet

The variation of the norm and its inverse powers contributes the signed
factor twice the genus minus two. The remaining term differentiates the
ordered forgetful sum at the Bernoulli translation. Its infinitesimal
coefficients are the Taylor row sums dressed by the inverse classical leg.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicVertexVariation

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveElliptic (moving linear_constant linear_coefficient)
open PrimitiveBlowupPacket (representative_curve translation_two)
open PrimitiveTaylorTranslation (offDiagonal)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GenusTwoClassicalCubic (cubicLog)
open GiventalNovikovGraphAction (coeffAt factors)
open GiventalNovikovClassical (zeroCoeff)
open GiventalGraphAction (kappaDegree)


/-- The factorials of forgotten markings have zero tangent coefficient. -/
local instance : Algebra ℚ (DualNumber Coefficient) := GeneratorProjection.dualAlgebra Coefficient

variable (X : SurfaceTarget) (d : Fin (count X))

local notation "α" => direction X d
local notation "π" => GeneratorProjection.project X Coefficient α (curve_mem X d)
local notation "ε" => GeneratorProjection.extract X Coefficient α
local notation "J" => factors (certified_three X)
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "b" => bernoulliOne X
local notation "Tr" =>
  GiventalNovikovJet.cubicTranslation X.effective (seriesLoop X) (quadraticSeries X) (cubicSeries X)

/-- Row sum of the pure Taylor coefficient before the classical inverse loop. -/
def row (i : Index X) (n : ℕ) : Coefficient := ∑ j, offDiagonal X α n i j

/-- The zero and primitive coefficients of the flat-unit translation.
The classical factor acts on the output index for each Taylor row. -/
def jet : ℕ → Index X → DualNumber Coefficient
  | 2, i => ⟨b i, row X d i 1⟩
  | 3, i => ⟨-(b i ^ 2 / 2), row X d i 2 - b i * row X d i 1⟩
  | 4, i => ⟨b i ^ 3 / 6 + cubicLog X i,
      row X d i 3 - b i * row X d i 2 + b i ^ 2 / 2 * row X d i 1⟩
  | _, _ => 0

/-- Infinitesimal coefficient including ordered markings, their factorial
and every merge contributing to the prescribed kappa monomial. -/
def variation (i : Index X) (κ : ℕ+ →₀ ℕ) : Coefficient :=
  (GiventalGraphAction.translation (jet X d) i κ).snd

private theorem two_zero (i : Index X) :
    GiventalNovikovJet.linearTranslation X.effective (seriesLoop X) 2 i 0 = b i := by
  rw [translation_two]
  simp only [seriesLoop, representative_zero, linear_constant, diagonal_apply,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem two_curve (i : Index X) :
    GiventalNovikovJet.linearTranslation X.effective (seriesLoop X) 2 i (curve X d) =
      row X d i 1 := by
  rw [translation_two]
  simp only [seriesLoop, representative_curve, linear_coefficient, Pi.zero_apply,
    linear_eq_offDiagonal, row]

private theorem three_zero (i : Index X) : Tr 3 i 0 = -(b i ^ 2 / 2) := by
  simp only [GiventalNovikovJet.cubicTranslation]
  rw [translation_three, X.effective.splittings_zero]
  simp only [Finset.sum_singleton, two_zero, quadratic_zero, seriesLoop, representative_zero,
    linear_constant, diagonal_apply, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

private theorem three_curve (i : Index X) : Tr 3 i (curve X d) =
    row X d i 2 - b i * row X d i 1 := by
  have hs : X.effective.splittings (curve X d) = {(0, curve X d), (curve X d, 0)} := by
    rw [← X.splittings_eq]
    exact OrdinarySmallQuantumGenerators.ordered_splittings X α
  have hn : (0, curve X d) ≠ (curve X d, 0) :=
    fun h ↦ curve_ne_zero X d (congrArg Prod.snd h)
  simp only [GiventalNovikovJet.cubicTranslation]
  rw [translation_three, hs, Finset.sum_congr rfl
    (g := fun j ↦ offDiagonal X α 2 i j - diagonal b i j * row X d j 1)]
  · simp only [Finset.sum_sub_distrib, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, row]
  · intro j _
    rw [Finset.sum_pair hn, quadratic_curve, two_zero, two_curve]
    simp only [seriesLoop, representative_zero, representative_curve, linear_constant,
      linear_coefficient, Pi.zero_apply]
    ring

/-- Project the actual quartic unit translation in the full curve class. -/
theorem extract_jet (n : ℕ) (hn : n ≤ 4) (i : Index X) :
    ε (Tr n i) = jet X d n i := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega with
    rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact TrivSqZeroExt.ext (two_zero X i) (two_curve X d i)
  · exact TrivSqZeroExt.ext (three_zero X i) (three_curve X d i)
  · refine TrivSqZeroExt.ext (translation_four_zero X i) ?_
    change Tr 4 i (curve X d) = _
    rw [translation_four_curve]
    simp only [jet, TrivSqZeroExt.snd_mk, row, linear_eq_offDiagonal, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum]

private theorem metric_power (x y : DualNumber Coefficient) (m : Coefficient)
    (hx : x.snd = -m * x.fst) (hy : y.snd = m * y.fst) (g : ℕ) :
    (x * y ^ g).snd = m * ((g : Coefficient) - 1) * (x * y ^ g).fst := by
  induction g with
  | zero =>
    rw [pow_zero, mul_one, hx, Nat.cast_zero, zero_sub, mul_neg, mul_one]
  | succ g ih =>
    rw [pow_succ, ← mul_assoc, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
      op_smul_eq_smul, smul_eq_mul, smul_eq_mul, ih, hy, Nat.cast_succ]
    ring

private theorem vertex_metric (i : Index X) (g : ℕ) :
    (ε (seriesNorm X i) * ε (seriesInverseNorm X i) ^ g).snd =
      2 * moving X α (Pi.single i 1) i * ((g : Coefficient) - 1) *
        (ε (seriesNorm X i) * ε (seriesInverseNorm X i) ^ g).fst := by
  apply metric_power
  · change seriesNorm X i (curve X d) = _ * seriesNorm X i 0
    rw [seriesNorm, representative_curve, representative_zero, FirstOrderFixedPoints.norm,
      TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk, SemisimpleCalibration.request_eq, moving]
    ring
  · change seriesInverseNorm X i (curve X d) = _ * seriesInverseNorm X i 0
    rw [seriesInverseNorm, representative_curve, representative_zero,
      FirstOrderFixedPoints.inverseNorm, TrivSqZeroExt.snd_mk, TrivSqZeroExt.fst_mk,
      SemisimpleCalibration.request_eq, moving]
    ring

private theorem classical_metric (i : Index X) (g : ℕ) :
    (ε (seriesNorm X i) * ε (seriesInverseNorm X i) ^ g).fst = (e i)⁻¹ * e i ^ g := by
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, GeneratorProjection.fst_extract,
    GeneratorProjection.fst_extract, seriesNorm, representative_zero, FirstOrderFixedPoints.norm,
    TrivSqZeroExt.fst_mk, SemisimpleCalibration.request_eq, congrFun (euler_classical X) i]

private theorem project_vertex (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ)
    (hκ : kappaDegree κ ≤ 3) :
    π ((J).vertex i g κ) = ε (seriesNorm X i) * ε (seriesInverseNorm X i) ^ g *
      GiventalGraphAction.translation (jet X d) i κ := by
  have ht := GiventalGraphAction.translation_congr (T := fun n j ↦ ε (Tr n j))
    (U := jet X d) i κ (fun n hn ↦ funext (extract_jet X d n (by omega)))
  rw [← ht]
  simp only [factors, GiventalGraphAction.translation, map_mul, map_pow, map_sum, map_prod,
    map_natCast, GeneratorProjection.project_rational, GeneratorProjection.project_mk]

/-- Exactly one factor varies. The reciprocal Euler factor supplies the negative
part of the genus weight, including at a rational vertex. The translation term
uses the unvaried metric and all forgotten-mark multiplicities. -/
theorem vertex_curve (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ) (hκ : kappaDegree κ ≤ 3) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).vertex i g κ) =
      2 * moving X α (Pi.single i 1) i * ((g : Coefficient) - 1) *
        zeroCoeff X.effective (bound X) ((J).vertex i g κ) +
          (e i)⁻¹ * e i ^ g * variation X d i κ := by
  have hc := GeneratorProjection.snd_project X Coefficient α (curve_mem X d)
    ((J).vertex i g κ)
  have hz : (π ((J).vertex i g κ)).fst = zeroCoeff X.effective (bound X) ((J).vertex i g κ) :=
    (GeneratorProjection.fst_project X Coefficient α (curve_mem X d) _).trans
      (GiventalNovikovClassical.zeroCoeff_eq_coeffAt (GeneratorProjection.zero_mem_window X) _).symm
  refine hc.symm.trans ?_
  rw [← hz, project_vertex X d i g κ hκ, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul,
    op_smul_eq_smul, smul_eq_mul, smul_eq_mul, vertex_metric, classical_metric, variation]
  ring

end AxiomaticGW.GKM.PrimitiveCubicVertexVariation
