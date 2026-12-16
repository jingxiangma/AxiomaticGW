/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticWindow

/-! # Projecting the first two loop coefficients into the finite-energy algebra -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceQuadratic

open EquivariantCoefficients GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget) (E : ℕ)
    (R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient))

/-- The first loop coefficient in the retained energy quotient. -/
def projectedLoop : Matrix (Index X) (Index X) (Coefficients X.effective Coefficient E) :=
  Matrix.map (R 1) (project X.effective E)

/-- The negative second inverse coefficient. The matrix square includes
all ordered curve splittings in this energy window. -/
def projectedCorrection : Matrix (Index X) (Index X) (Coefficients X.effective Coefficient E) :=
  Matrix.map (R 2) (project X.effective E) - projectedLoop X E R * projectedLoop X E R

end AxiomaticGW.GKM.SurfaceQuadratic

namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients GiventalNovikovEdge
open BlowupQuantumIdempotents (Index)

variable (X : SurfaceTarget)

/-- Linear loop in the retained quotient, prior to any curve extraction. -/
def projectedLoop : Matrix (Index X) (Index X) (Window X Coefficient) :=
  Matrix.map (seriesLoop X) (project X.effective (bound X))

/-- The cubic translation uses the row sums of this signed correction. -/
def projectedCorrection : Matrix (Index X) (Index X) (Window X Coefficient) :=
  Matrix.map (quadraticSeries X) (project X.effective (bound X)) - projectedLoop X * projectedLoop X

end AxiomaticGW.GKM.PrimitiveNovikovWindow
