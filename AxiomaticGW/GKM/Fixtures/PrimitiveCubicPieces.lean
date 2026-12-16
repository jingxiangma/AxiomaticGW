/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassComparison

/-! # Stabilized summands in the order of the native archive

The native index records the end carrying the marking. At genus zero
that end is the rational tip, so its opposite end contributes the
genus-two vertex and its outgoing character acquires a minus sign.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicPieces

open EquivariantCoefficients EquivariantCalibrationReplay
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable separatingTransport)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCalibrationEdges (Active tangent_gap)
open PrimitiveCubicAction (vertex)
open PrimitiveCubicCovers (loci)
open PrimitiveCubicClassComparison (stabilized outgoing deformationFactor)
open PrimitiveCubicWall (point)
open StableBridgeLocalization (flag bridge)

variable (X : SurfaceTarget) (d : Direction X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)

local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "V" => vertex X F
local notation "s₁" => stable 1

/-- Source class for genus `g` at the marked end `i`, before multiplying
by the moving edge and the restriction of the state at `i`. -/
def source (i j : Index X) (u : Coefficientˣ) (g : Fin 3) : C.H 2 (Fin 1) :=
  ![e j • (V j s₁ * flag P s₁ 0 (-u)),
    (e i * e j) • separatingTransport C
      (bridge P S markedStable unmarkedStable u (V i markedStable) (V j unmarkedStable)),
    e i • UnstableTailLocalization.unmarked P U s₁ u (V i (stable 1).option)] g

/-- Unit tangent character pointing away from the marked vertex. -/
def signed (t : Fin 3) (b : Bool) : Coefficientˣ :=
  if b then -outgoing X t else outgoing X t

/-- Both signed tangent characters occur in the submitted Euler classes. -/
theorem characters (t : Fin 3) (h : Active X d t) (b : Bool) :
    let i := point X t b
    let j := point X t (!b)
    let u : Coefficient := signed X t b
    e i = u * ((request X).tangentSum i - u) ∧
    e j = -u * ((request X).tangentSum j - -u) := by
  have hw := PrimitiveCubicBackground.wall_characters X d t h
  dsimp only at hw
  rw [← tangent_gap X d t h] at hw
  cases b
  · exact hw
  · simp only [signed, if_true, Units.val_neg, neg_neg]
    exact hw.symm

/-- One complete fixed locus in native order, with the original edge factor. -/
def term (t : Fin 3) (h : Active X d t) (b : Bool) (g : Fin 3) : C.H 2 (Fin 1) :=
  deformationFactor X d t h •
    source X F P I U S (point X t b) (point X t (!b)) (signed X t b) g

/-- Reindex the entire class, including its top component, before integration. -/
theorem decomposition (a : Index X → Coefficient) :
    stabilized X d F P I U S a =
      ∑ t, if h : Active X d t then
        ∑ b, ∑ g, a (point X t b) • term X d F P I U S t h b g
      else 0 := by
  unfold stabilized
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : Active X d t
  · simp only [dif_pos h, Fintype.sum_bool, Fin.sum_univ_three, term, source, point, signed,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, neg_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, loci, smul_add, smul_smul, mul_assoc, mul_left_comm, mul_comm]
    abel
  rw [dif_neg h, dif_neg h]

end AxiomaticGW.GKM.PrimitiveCubicPieces
