/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.Fixtures.AdmcyclesGenusTwo
public import AxiomaticGW.Tautological.StrataRealization

/-! # Unmarked genus two in codimension two

Eliminate the six nodal columns in the raw admcycles monomial-κ frame.
The witnesses only certify formal membership in the specified row span.
A geometric realization must separately kill the relations.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoBoundary

open RelationCertificate AdmcyclesGenusTwo

/-- Coefficients of κ₂ in the eight raw columns, in admcycles order. -/
def kappaTwo : Coordinates 8 := ![1, 0, 4, 4, -56, 20, 96, -1824]

/-- Coefficients of κ₁² in the same columns. -/
def kappaSquare : Coordinates 8 := ![0, 1, -1, -1, 24, 0, -24, 576]

/-- Difference from the two smooth generators in the monomial basis. -/
def difference (i : Fin 8) : Coordinates 8 :=
  Pi.single i 1 - kappaTwo i • Pi.single 0 1 - kappaSquare i • Pi.single 1 1

/-- Rational row witnesses from the pinned admcycles 1.4 relation search. -/
def witness (i : Fin 8) : Certificate 7 :=
  ⟨![0, 0,
    ![1/72, -1/41472, 1/20736, 0, 0, 0, 0],
    ![1/72, -1/41472, 1/20736, -1/72, 1/72, 0, 0],
    ![-1/36, 7/20736, -7/10368, 0, 0, 0, 0],
    ![1/60, 1/41472, -29/103680, 7/360, -1/72, 1/360, 0],
    ![1/3, -1/1728, 1/864, -7/36, -5/36, 0, 0],
    ![-29/18, 7/864, -5/432, 0, 5/9, -7/18, 0]] i⟩

theorem accepted (i : Fin 8) : check rows (difference i) (witness i) = true := by
  fin_cases i <;> decide +kernel

/-- Each reduction is a consequence of the actual reviewed raw relations. -/
theorem in_span (i : Fin 8) : interpret columns (difference i) ∈ relationSpan columns rows :=
  check_sound columns rows (difference i) (witness i) (accepted i)

private theorem interpret_single (i : Fin 8) :
    interpret columns (Pi.single i 1) = StrataModule.basis (columns i) := by
  simp only [interpret_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Ordered handle moments in units of 1/24, before graph symmetry factors. -/
def handleMass : Coordinates 8 := ![1, 3, 1, 1, 16, 20, 24, -96]

/-- Ordered separating moments in units of 1/576, before graph symmetry factors. -/
def separatingMass : Coordinates 8 := ![0, 2, -2, -2, 48, 0, -48, 1152]

theorem handleMass_eq (i : Fin 8) : handleMass i = kappaTwo i + 3 * kappaSquare i := by
  fin_cases i <;> decide +kernel

theorem separatingMass_eq (i : Fin 8) : separatingMass i = 2 * kappaSquare i := by
  fin_cases i <;> decide +kernel

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

/-- Geometric validity of the submitted relations, separate from the row search. -/
def Relations (Z : StrataRealization C 2 (Fin 0)) : Prop :=
  ∀ i, Z.map (interpret columns (rows i)) = 0

attribute [local instance] strataRealizationModule

/-- Reduction before either boundary pullback and before integration. -/
theorem column_eq (Z : StrataRealization C 2 (Fin 0)) (hz : Relations Z) (i : Fin 8) :
    Z.map (StrataModule.basis (columns i)) =
      algebraMap ℚ K (kappaTwo i) • Z.map (StrataModule.basis (columns 0)) +
      algebraMap ℚ K (kappaSquare i) • Z.map (StrataModule.basis (columns 1)) := by
  have h := evaluation_eq_zero columns rows _ _ (accepted i) Z.map hz
  simp only [difference, map_sub, map_add, map_smul, interpret_single, sub_sub] at h
  exact sub_eq_zero.mp h

end AxiomaticGW.GKM.GiventalGenusTwoBoundary
