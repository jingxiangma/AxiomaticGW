/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
import AxiomaticGW.GKM.Fixtures.F1EnergyFourMarkedBenchmark
import AxiomaticGW.GKM.Fixtures.BlowupRulingPointBenchmark

/-! # Export the two numerical few-marking frames in their actual basis order

Query export is bookkeeping. The checked theorems below are the source of
coverage and of the existence of an ordinary certificate for every counted row.
-/

open AxiomaticGW AxiomaticGW.GKM

private def emit {X : SurfaceTarget} (tag : String) (s : Finset (SurfaceQuery X)) : IO Unit := do
  let rows := s.val.map fun q ↦
    let b := (List.ofFn q.beta).map toString
    let labels := q.insertions.map fun i ↦
      let name := match i.label with
        | .unit => "unit"
        | .hyperplane => "H"
        | .point => "pt"
        | .exceptional k => "E" ++ toString (k.val + 1)
      name ++ " " ++ toString i.psi
    String.intercalate " " ([tag, toString q.genus] ++ b ++ labels)
  for row in rows.sort (· ≤ ·) do IO.println row

#print axioms F1EnergyFourMarkedBenchmark.covered_checked
#print axioms F1EnergyFourMarkedBenchmark.card_covered
#print axioms F1EnergyFourMarkedBenchmark.card_remaining
#print axioms BlowupRulingPointBenchmark.covered_checked
#print axioms BlowupRulingPointBenchmark.card_covered
#print axioms BlowupRulingPointBenchmark.card_remaining

#eval emit "X1" F1EnergyFourMarkedBenchmark.covered
#eval emit "X2" BlowupRulingPointBenchmark.covered
