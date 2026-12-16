/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassClosure

/-! # The one-marked genus-two coefficient over all native fan walls

The input to virtual localization is a sum over the actual fan filtered by
the full effective curve. Compare it to the three slots of the quantum
presentation before integrating or dropping any codimension. Each wall
contributes both orientations, each with the three genus distributions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicFan

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open CurveConventionCertificate (character)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveCalibrationEdges
  (fan wall wall_frame wall_endpoints Active deformation tangent_ne_zero)
open PrimitiveCubicCovers (loci)
open PrimitiveCubicClassComparison (stabilized)

variable (X : SurfaceTarget) (d : Direction X)

/-- Both the tangent denominator and the producer's moving factor exist on
every wall in the requested primitive curve class. -/
theorem defined_at (j : Index X) (h : ((fan X).edges j).curve = generator X d) :
    character ((fan X).edges j).weight ≠ 0 ∧
      (SurfaceLocalizationEdge.atEdge? (fan X) j 1).isSome = true := by
  obtain ⟨t, ⟨rfl, ht⟩, _⟩ := (wall_frame X d j).mp h
  exact ⟨tangent_ne_zero X t, by rw [deformation X d t ht]; rfl⟩

variable {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (a : Index X → Coefficient)

/-- Sum over every entry of the fan, in the native endpoint order.
The vector `a` contains the marking's fixed-point restrictions. -/
def fixedLoci : C.H 2 (Fin 1) :=
  ∑ j : Index X, if h : ((fan X).edges j).curve = generator X d then
    let edge := (fan X).edges j
    let u := Units.mk0 (character edge.weight) (defined_at X d j h).1
    (SurfaceLocalizationEdge.atEdge? (fan X) j 1).get (defined_at X d j h).2 •
      (loci X F P I U S a edge.source edge.target u +
       loci X F P I U S a edge.target edge.source (-u))
  else 0

/-- The three presentation slots omit no contributing wall and repeat none.
The equality here preserves even the top-degree part of localization. -/
theorem stabilized_eq :
    stabilized X d F P I U S a = fixedLoci X d F P I U S a := by
  have inj : Function.Injective (wall X) := by
    cases X <;> unfold Function.Injective <;> decide +kernel
  unfold stabilized fixedLoci
  apply Fintype.sum_of_injective (wall X) inj
  · intro j hj
    apply dif_neg
    intro h
    obtain ⟨t, ⟨ht, _⟩, _⟩ := (wall_frame X d j).mp h
    exact hj ⟨t, ht⟩
  · intro t
    by_cases h : Active X d t
    · rw [dif_pos h, dif_pos (show ((fan X).edges (wall X t)).curve = generator X d from h)]
      obtain ⟨hs, ht, _⟩ := wall_endpoints X t
      simp only [hs, ht]
      rfl
    · rw [dif_neg h, dif_neg (show ((fan X).edges (wall X t)).curve ≠ generator X d from h)]

variable (G : PrimitiveCubicRealization.Geometry X F P I)

/-- Rewrite the independent virtual-localization hypothesis of a submitted
packet in terms of the full native fan and the flat input state `a`. -/
theorem localized_eq :
    G.localized d a = fixedLoci X d F P I G.elliptic.forget G.elliptic.sep
      ((request X).restrictions *ᵥ a) :=
  stabilized_eq X d F P I G.elliptic.forget G.elliptic.sep _

open PrimitiveNovikovWindow

/-- In the retained primitive window, compare the graph packet with the
native fan modulo degree four. The equality needs no identification of
a positive-curve virtual class with either side. -/
theorem packet (r : Fin (count X)) (j : Index X)
    (A : ∀ g S, [Fintype S] → StrataRealization C g S)
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2,
      I.integrate 1 _ GiventalEllipticTwoFrame.stable z = 0 → z = 0)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1))) :
    ((C.H 2 (Fin 1)).degree 4).mkQ
        ((frame X).surfaceClass (certified_three X) (curve X r) (curve_mem X r) 2
          (A 2 (Fin 1)) (fun _ ↦ Pi.single j 1)) =
      ((C.H 2 (Fin 1)).degree 4).mkQ
        (fixedLoci X (direction X r) F P I G.elliptic.forget G.elliptic.sep
          ((request X).restrictions *ᵥ Pi.single j 1)) := by
  rw [← localized_eq X (direction X r) F P I (Pi.single j 1) G]
  exact PrimitiveCubicClassClosure.truncated_of_strata X r j F P I G A L detect hA

end AxiomaticGW.GKM.PrimitiveCubicFan
