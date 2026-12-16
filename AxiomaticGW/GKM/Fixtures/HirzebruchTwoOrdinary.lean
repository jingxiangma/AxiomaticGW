/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HigherCalibrationReplay
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTails
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticSpecialization

/-! # Ordinary limit of the completed two-point operator at twice the exceptional curve

Specialize the complete equivariant coefficient after raising the node.
At order three two entries vanish only at the origin of the character space.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients
open CalibrationSewingData.OneBlowup (doubleRaised)
open SmallQuantumGeneratorComparison (state generator)

local notation "X" => SurfaceTarget.hirzebruchOne

/-- Evaluating the raised polynomials at zero gives the independently
reconstructed operator in the accepted basis order. -/
theorem double_ordinary (k : Fin 3) (i j : Fin 4) :
    doubleRaised (0 : ℚ) 0 k i j = SurfaceDescendant.reconstructedCalibrationMatrix
      X (k.val+1) ![2, 0] (state X i) (state X j) := by
  have same :
      doubleRaised (0 : ℚ) 0 = ![FirstCalibrationReplay.OneBlowup.entries 3,
        HigherCalibrationReplay.OneBlowup.entries 6,
        HigherCalibrationReplay.OneBlowup.entries 7] := by
    decide +kernel
  rw [same]
  fin_cases k
  · exact FirstCalibrationReplay.OneBlowup.reconstructed 3 i j
  · exact HigherCalibrationReplay.OneBlowup.accepted 6 i j
  · exact HigherCalibrationReplay.OneBlowup.accepted 7 i j

/-- All 48 ordered entries are regular and specialize to the ordinary
recursion, including both character-dependent entries of order three. -/
theorem double_specializes (k : Fin 3) (i j : Fin 4) :
    Specializes (calibration (k.val+1) ![2, 0] (Pi.single j 1) i)
      (SurfaceDescendant.reconstructedCalibrationMatrix
        X (k.val+1) ![2, 0] (state X i) (state X j)) := by
  rw [calibration_double, ← double_ordinary]
  have rational (s : ℚ) : Specializes (s : Coefficient) s := by
    simpa only [embed_C, atZero, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using
      specializes_of_eq_polynomial (MvPolynomial.C s) rfl
  have hx : Specializes x 0 := by
    simpa only [embed_X_zero, atZero, MvPolynomial.eval₂Hom_X', Pi.zero_apply] using
      specializes_of_eq_polynomial (MvPolynomial.X 0) rfl
  have hy : Specializes y 0 := by
    simpa only [embed_X_one, atZero, MvPolynomial.eval₂Hom_X', Pi.zero_apply] using
      specializes_of_eq_polynomial (MvPolynomial.X 1) rfl
  have z := rational 0
  have h := rational (1/2)
  have q := rational (1/4)
  have t := rational (3/4)
  norm_num at z h q t
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first | exact z | exact h | exact q | exact t | exact (q.mul hx).mul hy | exact q.mul hy

/-- All three orders on every retained positive curve agree with the
ordinary reconstruction, including both curves of energy two. -/
theorem calibration_specializes (k : ℕ) (hk : 0 < k) (hm : k ≤ 3)
    (b : (X).Curve) (hb : b ∈ (X).effective.bounded 2) (hn : b ≠ 0) (i j : Fin 4) :
    Specializes (calibration k b (Pi.single j 1) i)
      (SurfaceDescendant.reconstructedCalibrationMatrix X k b (state X i) (state X j)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have support : (X).effective.bounded 2 =
      {0, generator X 0, generator X 1, ![2, 0]} := by
    rw [← (X).bounded_eq]
    decide +kernel
  rw [support, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb
  have gen (d : Fin 2) :
      Specializes (calibration (p+1) (generator X d) (Pi.single j 1) i)
        (SurfaceDescendant.reconstructedCalibrationMatrix X (p+1) (generator X d)
          (state X i) (state X j)) := by
    rw [calibration_generator, GeneratorProjection.calibration_column]
    exact PrimitiveEllipticAllPowers.column_specializes X d p j i
  rcases hb.resolve_left hn with rfl | rfl | rfl
  · exact gen 0
  · exact gen 1
  · exact double_specializes ⟨p, hm⟩ i j

end AxiomaticGW.GKM.HirzebruchTwoWindow
