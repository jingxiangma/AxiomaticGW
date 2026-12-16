/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNovikovLinear
public import AxiomaticGW.GKM.Fixtures.OrdinarySmallQuantumGenerators
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticReplay
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticWeights
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Primitive projector calibration in the first positive energy window

The plane line has energy three, the exceptional class on the first blowup
has energy one, and the second blowup has three distinct energy-one curves.
Convolution at these classes is square-zero multiplication in independently
indexed directions. Transport of the fixed-point data consequently preserves
its metric, self-adjoint linear loop and quadratic flat-unit translation. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients FirstOrderFixedPoints SemisimpleCalibration Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)

/-- First positive anticanonical energy. -/
def bound : SurfaceTarget → ℕ
  | .plane => 3
  | .hirzebruchOne | .blowupTwo => 1

/-- Number of full curve generators at that energy, in native generator order. -/
def count : SurfaceTarget → ℕ
  | .plane | .hirzebruchOne => 1
  | .blowupTwo => 3

def direction : (X : SurfaceTarget) → Fin (count X) → Direction X
  | .plane, d => d
  | .hirzebruchOne, _ => 0
  | .blowupTwo, d => d

def curve (X : SurfaceTarget) (d : Fin (count X)) : X.Curve := generator X (direction X d)

theorem curve_ne_zero (X : SurfaceTarget) : ∀ d, curve X d ≠ 0 := by
  cases X <;> decide +kernel

theorem curve_injective (X : SurfaceTarget) : Function.Injective (curve X) := by
  cases X <;> decide +kernel

theorem bounded_frame (X : SurfaceTarget) :
    X.effective.bounded (bound X) = insert 0 (Finset.univ.image (curve X)) := by
  rw [← X.bounded_eq]
  cases X <;> decide +kernel

variable (X : SurfaceTarget) (K : Type*) [CommRing K]

abbrev Window :=
  NovikovSeries X.effective K ⧸ GiventalNovikovJet.energyIdeal (K := K) X.effective (bound X)

def coordinates (f : NovikovSeries X.effective K) : Scalars K (Fin (count X)) :=
  ⟨f 0, fun d ↦ f (curve X d)⟩

/-- Actual Novikov-series multiplication restricts to the simultaneous infinitesimal directions. -/
def extract : NovikovSeries X.effective K →+* Scalars K (Fin (count X)) where
  toFun := coordinates X K
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact NovikovSeries.coeff_monomial_same X.effective 0 1
    · funext d
      exact NovikovSeries.coeff_monomial_ne X.effective (curve_ne_zero X d) 1
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · change NovikovSeries.coeff X.effective 0 (f*g) = f 0 * g 0
      rw [NovikovSeries.coeff_mul, X.effective.splittings_zero, Finset.sum_singleton]
      rfl
    · funext d
      change NovikovSeries.coeff X.effective (curve X d) (f*g) = _
      rw [NovikovSeries.coeff_mul, ← X.splittings_eq,
        show X.splittings (curve X d) = {(0,curve X d),(curve X d,0)} from
          OrdinarySmallQuantumGenerators.ordered_splittings X (direction X d)]
      rw [Finset.sum_insert (by
        simpa only [Finset.mem_singleton, Prod.mk.injEq] using
          show ¬ (0 = curve X d ∧ curve X d = 0) from fun h ↦ curve_ne_zero X d h.2),
        Finset.sum_singleton]
      simp only [NovikovSeries.coeff_apply, coordinates, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_mk, TrivSqZeroExt.snd_mk, Pi.add_apply, op_smul_eq_smul,
        Pi.smul_apply, smul_eq_mul]
      ring

def extend (a : Scalars K (Fin (count X))) : NovikovSeries X.effective K :=
  fun b ↦ if b = 0 then a.fst else ∑ d, if curve X d = b then a.snd d else 0

theorem extract_extend : Function.RightInverse (extend X K) (extract X K) := by
  intro a
  apply TrivSqZeroExt.ext
  · change (if (0 : X.Curve) = 0 then a.fst else _) = _
    rw [if_pos rfl]
  · funext d
    change (if curve X d = 0 then a.fst else ∑ j, if curve X j = curve X d then a.snd j else 0) = _
    simp only [if_neg (curve_ne_zero X d), (curve_injective X).eq_iff, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

theorem kernel :
    RingHom.ker (extract X K) = GiventalNovikovJet.energyIdeal (K := K) X.effective (bound X) := by
  ext f
  change coordinates X K f = 0 ↔ ∀ b ∈ X.effective.bounded (bound X), f b = 0
  rw [bounded_frame]
  constructor
  · intro h b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact congrArg TrivSqZeroExt.fst h
    · obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hb
      exact congrFun (congrArg TrivSqZeroExt.snd h) d
  · intro h
    apply TrivSqZeroExt.ext
    · exact h 0 (Finset.mem_insert_self ..)
    · funext d
      exact h (curve X d) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d)))

/-- The first energy quotient is the square-zero ring on its individual curve generators. -/
def equiv : Window X K ≃+* Scalars K (Fin (count X)) :=
  (Ideal.quotEquivOfEq (kernel X K).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (extract_extend X K))

theorem equiv_mk (f : NovikovSeries X.effective K) :
    equiv X K (Ideal.Quotient.mk _ f) = coordinates X K f := rfl

/-- Forget exactly the primitive directions above the bounded energy, preserving products. -/
def restrictDirections : Scalars K (Direction X) →+* Scalars K (Fin (count X)) where
  toFun a := ⟨a.fst, a.snd ∘ direction X⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Realize the fixed-point coefficients in the bounded Novikov ring. -/
def exportHom : Scalars K (Direction X) →+* Window X K :=
  (equiv X K).symm.toRingHom.comp (restrictDirections X K)

theorem export_coordinates (a : Scalars K (Direction X)) :
    equiv X K (exportHom X K a) = ⟨a.fst, a.snd ∘ direction X⟩ :=
  (equiv X K).apply_symm_apply _

/-- Export the metric and its two-flag inverse from the primitive projector presentation. -/
theorem metric_inverse :
    (exportHom X Coefficient).mapMatrix (presentation X).gram *
        (exportHom X Coefficient).mapMatrix (presentation X).inverseGram = 1 := by
  rw [← RingHom.map_mul, (presentation X).gram_mul_inverse, RingHom.map_one]

/-- The measured genus-one primary on each retained native generator and ordered basis element. -/
def nativePrimary : (X : SurfaceTarget) → Fin (count X) → Index X → Coefficient
  | .plane, _ => PrimitiveEllipticReplay.Plane.Generator0.equivariant 0
  | .hirzebruchOne, _ => PrimitiveEllipticReplay.OneBlowup.Generator0.equivariant 0
  | .blowupTwo, d => ![PrimitiveEllipticReplay.TwoBlowups.Generator0.equivariant 0,
      PrimitiveEllipticReplay.TwoBlowups.Generator1.equivariant 0,
      PrimitiveEllipticReplay.TwoBlowups.Generator2.equivariant 0] d

/-- In the elliptic graph formula, independent native primaries specify a unique diagonal
at every positive class of the full window. -/
theorem native_diagonal (d : Fin (count X)) (c : Index X → Coefficient) :
    (∀ j, PrimitiveElliptic.primary X (direction X d) c
      ((EquivariantCalibrationReplay.request X).restrictions.col j) = nativePrimary X d j) ↔
      c = 0 := by
  cases X <;> fin_cases d
  · exact PrimitiveEllipticReplay.Plane.Generator0.diagonal_iff c
  · exact PrimitiveEllipticReplay.OneBlowup.Generator0.diagonal_iff c
  · exact PrimitiveEllipticReplay.TwoBlowups.Generator0.diagonal_iff c
  · exact PrimitiveEllipticReplay.TwoBlowups.Generator1.diagonal_iff c
  · exact PrimitiveEllipticReplay.TwoBlowups.Generator2.diagonal_iff c

/-- Export the genus-one-normalized linear loop in precisely these full curve classes. -/
def loop : Matrix (Index X) (Index X) (Window X Coefficient) :=
  (exportHom X Coefficient).mapMatrix (PrimitiveElliptic.linearMatrix X 0)

theorem loop_selfAdjoint :
    (exportHom X Coefficient).mapMatrix (presentation X).gram * loop X =
      (loop X).transpose * (exportHom X Coefficient).mapMatrix (presentation X).gram := by
  have h := congrArg ((exportHom X Coefficient).mapMatrix (m := Index X))
    (PrimitiveElliptic.linear_selfAdjoint X 0)
  simpa only [loop, RingHom.map_mul, RingHom.mapMatrix_apply, Matrix.transpose_map] using h

theorem loop_primitive (i j : Index X) (d : Fin (count X)) :
    (equiv X Coefficient (loop X i j)).snd d =
      PrimitiveElliptic.linear X (direction X d) 0 i j := by
  change (equiv X Coefficient (exportHom X Coefficient _)).snd d = _
  rw [export_coordinates]
  exact PrimitiveElliptic.linear_coefficient X 0 _ i j

/-- The z² translation is the row sum in the same moving frame and quotient. -/
def translation : Index X → Window X Coefficient := loop X *ᵥ 1

theorem translation_primitive (i : Index X) (d : Fin (count X)) :
    (equiv X Coefficient (translation X i)).snd d =
      (PrimitiveElliptic.linear X (direction X d) 0 *ᵥ 1) i := by
  simp only [translation, mulVec, dotProduct, Pi.one_apply, mul_one, map_sum,
    TrivSqZeroExt.snd_sum, Finset.sum_apply, loop_primitive]

/-- The zero-padded representative of a square-zero scalar through the first positive energy. -/
def representative (a : Scalars K (Direction X)) : NovikovSeries X.effective K :=
  extend X K (restrictDirections X K a)

theorem mk_representative (a : Scalars K (Direction X)) :
    Ideal.Quotient.mk _ (representative X K a) = exportHom X K a := by
  apply (equiv X K).injective
  rw [equiv_mk, export_coordinates]
  exact extract_extend X K (restrictDirections X K a)

abbrev seriesNorm (i : Index X) :=
  representative X Coefficient
    (norm (presentation X).request.euler (presentation X).pairs (presentation X).weights i)

abbrev seriesInverseNorm (i : Index X) :=
  representative X Coefficient
    (inverseNorm (presentation X).request.euler (presentation X).pairs (presentation X).weights i)

abbrev seriesLoop (i j : Index X) :=
  representative X Coefficient (PrimitiveElliptic.linearMatrix X 0 i j)

/-- The standard exchange certificate of the native primitive loop and flat-unit series,
with every effective class through the first positive energy present. -/
theorem certified :
    GiventalNovikovJet.Certified X.effective (bound X) 1 (seriesNorm X) (seriesInverseNorm X)
      (GiventalNovikovJet.linearLoop X.effective (seriesLoop X))
      (GiventalNovikovJet.linearTranslation X.effective (seriesLoop X)) := by
  apply GiventalNovikovJet.certified_linear
  · intro i
    rw [map_mul, seriesNorm, seriesInverseNorm, mk_representative, mk_representative,
      ← map_mul, norm_mul_inverseNorm _ _ _ (presentation X).euler_ne, map_one]
  · intro i j
    let S := presentation X
    have hg : S.gram = diagonal (norm S.request.euler S.pairs S.weights) := by
      funext i j
      exact S.projector_metric i j
    have h := congrArg (fun m : Matrix (Index X) (Index X) _ ↦ m i j)
      (PrimitiveElliptic.linear_selfAdjoint X 0)
    change (S.gram * PrimitiveElliptic.linearMatrix X 0) i j =
      ((PrimitiveElliptic.linearMatrix X 0).transpose * S.gram) i j at h
    rw [hg, diagonal_mul, mul_diagonal] at h
    simp only [seriesNorm, seriesLoop, map_mul, mk_representative]
    simpa only [map_mul, transpose_apply] using congrArg (exportHom X Coefficient) h

end AxiomaticGW.GKM.PrimitiveNovikovWindow
