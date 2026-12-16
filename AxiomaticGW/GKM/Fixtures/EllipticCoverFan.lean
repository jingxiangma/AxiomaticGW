/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.EllipticCoverContribution
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticAllPowers

/-! # The marked elliptic cover sum in the native surface fan

A primitive wall has two choices of elliptic endpoint and two choices for
the original marking. The full list is independent of the inserted state
and its power. A change of order in the producer is immaterial once the
labelled entries have been checked against these choices.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticCoverFan

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open EllipticCoverContribution EllipticCoverStabilization PrimitiveCalibrationEdges
open PrimitiveCalibrationPowers PrimitiveEllipticAllPowers
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X) (j : Index X)

/-- Wall index, elliptic endpoint at the target, and marking retained on that component. -/
abbrev Address := Fin 3 × Bool × Bool

/-- All choices for an individual wall, or the empty list at a different curve. -/
def onWall (t : Fin 3) : List Address :=
  if Active X d t then
    [(t, false, false), (t, false, true), (t, true, false), (t, true, true)]
  else []

/-- Each active wall contributes all four labelled maps, including zero restrictions. -/
def addresses : List Address := onWall X d 0 ++ onWall X d 1 ++ onWall X d 2

/-- Toric data with the flag directed out of the elliptic vertex.
Only the orientation of the flag depends on the choice of genus placement. -/
def factors (n : ℕ) (s : Address) : Factors :=
  let (t, rev, keep) := s
  let v := (presentation X).pairs t
  let p := if rev then v.right else v.left
  let q := if rev then v.left else v.right
  let w := tangent X t
  ⟨keep, n, if rev then -w else w, (request X).euler p, (request X).tangentSum p,
    (presentation X).weights d t * w, (request X).restrictions (if keep then p else q) j⟩

/-- The signed flag, Euler and first Chern characters, insertion and native deformation
factor determine the contribution in the ordered pair presentation. -/
theorem factors_eq (n : ℕ) (t : Fin 3) (rev keep : Bool) (f : Factors)
    (ha : Active X d t) (hr : f.retained = keep) (hn : f.power = n)
    (hw : (if rev then -tangent X t else tangent X t) = f.weight)
    (he : let e := (fan X).edges (wall X t)
          (request X).euler (if rev then e.target else e.source) = f.euler)
    (ht : let e := (fan X).edges (wall X t)
          (request X).tangentSum (if rev then e.target else e.source) = f.tangentSum)
    (hb : let e := (fan X).edges (wall X t)
          (request X).restrictions (if keep then (if rev then e.target else e.source)
            else (if rev then e.source else e.target)) j = f.insertion)
    (hm : SurfaceLocalizationEdge.atEdge? (fan X) (wall X t) 1 = some f.edge) :
    factors X d j n (t, rev, keep) = f := by
  obtain ⟨hl, hq, _⟩ := wall_endpoints X t
  rw [deformation X d t ha, Option.some.injEq] at hm
  simp only [hl, hq] at he ht hb
  simp only [factors, hw, he, ht, hm, hb]
  rw [← hr, ← hn]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)

/-- The complete unintegrated fixed-locus sum at the requested descendant power. -/
def classValue (n : ℕ) : C.H 1 (Fin 1) :=
  ((addresses X d).map (fun s ↦ contribution U P (factors X d j n s))).sum

/-- The submitted sum agrees in cohomology before using any elliptic relation.
The permutation concerns labelled maps, so coincident numerical entries remain distinct. -/
theorem of_inventory (n : ℕ) (rows : List (Factors × List Term)) (order : List Address)
    (hp : order.Perm (addresses X d))
    (hf : order.map (factors X d j n) = rows.map Prod.fst) :
    (rows.map fun row ↦ contribution U P row.1).sum = classValue X d j U P n := by
  have h := (hp.map (factors X d j n)).map (contribution U P)
  rw [hf] at h
  simpa only [classValue, List.map_map, Function.comp_def] using h.sum_eq

end AxiomaticGW.GKM.EllipticCoverFan
