/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticOrbits
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticWeight
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappaComparison

/-! # The separating pushforward of the primitive graph

Cutting the orbit sum and gluing the ordered sources gives an equality
before integration. The node coefficient still has its classical leg
factors, and the two sources together retain only orders up to two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticPush

open EquivariantCoefficients
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalEllipticPair (Pair)
open GiventalEllipticReglue (glue)
open PrimitiveCubicEllipticOrbits (Incidence cut glue_cut sources reindex)
open PrimitiveCubicEllipticWeight (weight ordered weight_eq)
open PrimitiveCubicMarkedReduction (elliptic)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush)
open StrataModule (basis)
open scoped TensorProduct

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)
    {C : StableCurveCohomology Coefficient}

local notation "T" => Fin 1 ⊕ Fin 0
local notation "a" => (finSumFinEquiv : T ≃ Fin 1)

/-- Regroup the actual packet sum by the two decorated elliptic components.
The component with the old mark comes first, even if it was the second flag. -/
theorem cut_sum (Z : StrataRealization C 2 (Fin 1)) :
    elliptic X d j Z =
      ∑ p ∈ sources 2, ordered X d j p • Z.map (basis (glue p)) := by
  classical
  let f := fun t : Incidence ↦
    weight X d j (Quotient.out t.1).1 t.2.val.out t.2.property • Z.map (basis t.1)
  refine Eq.trans ?_ (reindex 2 f (fun p ↦ ordered X d j p • Z.map (basis (glue p))) ?_)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PrimitiveCubicMarkedReduction.cuts, Finset.sum_smul]
    rfl
  · intro t ht
    have hx : (Quotient.out t.1).1.codimension ≤ 3 :=
      (congrArg TautologicalStratum.codimension (Quotient.out_eq t.1)).trans_le ht
    rw [glue_cut]
    exact congrArg (· • Z.map (basis t.1))
      (weight_eq X d j _ (Quotient.out t.1).2 t.2.val.out t.2.property hx)

variable (M : StrataRealization C 1 (Option (Fin 1)))
    (B : StrataRealization C 1 (Option (Fin 0)))

/-- The tensor on the ordered elliptic normalization, before pushforward. -/
def source : C.H 1 (Option (Fin 1)) ⊗[Coefficient] C.H 1 (Option (Fin 0)) :=
  ∑ p ∈ sources 2, ordered X d j p • (M.map (basis p.1) ⊗ₜ[Coefficient] B.map (basis p.2))

/-- It suffices to realize the separating gluing and the final label transport
to express the entire color-change term as a single geometric pushforward. -/
theorem push {I : StableCurveIntegration C} (S : SeparatingPushforward C I)
    (Y : StrataRealization C 2 T) (Z : StrataRealization C 2 (Fin 1))
    (hs : M.SeparatingCompatible B Y S markedStable unmarkedStable)
    (hr : Y.RelabelCompatible Z (markedStable.separating unmarkedStable)
      (GenusTwoLocalizationClass.stable 1) a) :
    elliptic X d j Z = separatingPush S (source X d j M B) := by
  rw [cut_sum, source, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, glue, hr, hs]
  rfl

end AxiomaticGW.GKM.PrimitiveCubicEllipticPush
