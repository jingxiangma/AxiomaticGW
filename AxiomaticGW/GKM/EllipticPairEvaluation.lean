/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticPairStabilization
public import AxiomaticGW.GKM.EllipticPairCover

/-! # Linear evaluation of the submitted two-marked elliptic expansion -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairCover

open EquivariantCoefficients EllipticPairStabilization
open EllipticCoverContribution (Term)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Push each term by the morphism selected by the labelled placement. -/
def rowClass (r : Factors × List Term) : C.H 1 (Fin 2) :=
  evaluate (monomial U F N P r.1.retained r.1.first r.1.second) r.2

/-- The scalar functional on the submitted list. Its values are defined
before choosing any realization of stable-curve cohomology. -/
def rowIntegral (r : Factors × List Term) : Coefficient :=
  evaluate (fun h k ↦ (multiplicity r.1.retained r.1.first r.1.second h k : Coefficient) / 24) r.2

variable (L : EllipticPairVolumes.Geometry U F N P)

include L in
/-- Pushforward and integration commute on every submitted Hodge and smoothing term. -/
theorem integrate_row (r : Factors × List Term) :
    I.integrate 1 (Fin 2) stable (rowClass U F N P r) = rowIntegral r := by
  rw [rowClass, map_evaluate, rowIntegral]
  simp only [integrate_monomial U F N P L]

include L in
/-- Integrate the actual stabilized inventory, with its original labelled multiplicities. -/
theorem integrate_rows (rows : List (Factors × List Term)) :
    I.integrate 1 (Fin 2) stable (rows.map (rowClass U F N P)).sum =
      (rows.map rowIntegral).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil, map_zero]
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, map_add,
      integrate_row U F N P L, ih]

end AxiomaticGW.GKM.EllipticPairCover
