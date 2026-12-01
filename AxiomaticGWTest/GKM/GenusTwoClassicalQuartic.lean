/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuartic

/-! # Regressions for the nonzero raw terms in the vanishing top Hodge component -/

@[expose] public section
namespace AxiomaticGWTest.GKM.GenusTwoClassicalQuartic
open AxiomaticGW GKM EquivariantCoefficients TensorProduct
open GenusTwoClassicalQuartic GenusTwoClassicalQuarticRows
open EquivariantCalibrationReplay (request)

/-- The κ₁κ₃ corolla sees only the mixed logarithms, the κ₁⁴ corolla only the
four linear factors, and the ψ⁴ corolla sees both. The κ₄ corolla cancels. -/
example : fourth 0 = 0 ∧ mixed 0 = 0 ∧ fourth 1 = 0 ∧ mixed 1 = 1 ∧
    fourth 4 = 1/24 ∧ mixed 4 = 0 ∧ fourth 11 = 1/24 ∧ mixed 11 = 1 := by decide +kernel

/-- The mixed cubic flag at the plane origin retains both characters, the negative
sign and the unnormalized fixed-point Euler factor. -/
example : PowerSeries.coeff 2 (PowerSeries.coeff 1 (ClassicalBernoulliLoop.bivector .plane 0)) =
    -((x+y)^4 / (165888 * (x*y)^3)) := by
  rw [(cubic_flags .plane 0).2.2.1]
  change -(x*y * (-((x+y)/(x*y))/12)^4 / 8) = _
  field_simp [x_ne_zero, y_ne_zero]
  ring

/-- Both exceptional inputs replay in the actual quotient by the original top-degree rows. -/
example :
    let π := StrataModule.quotientMk (RelationCertificate.relationSpan columns rows)
    graph .blowupTwo 1 π ((request .blowupTwo).restrictions.col 2) =
        archive .blowupTwo 1 π ((request .blowupTwo).restrictions.col 2) ∧
    graph .blowupTwo 1 π ((request .blowupTwo).restrictions.col 3) =
        archive .blowupTwo 1 π ((request .blowupTwo).restrictions.col 3) :=
  ⟨quotient _ _ _, quotient _ _ _⟩

end AxiomaticGWTest.GKM.GenusTwoClassicalQuartic
