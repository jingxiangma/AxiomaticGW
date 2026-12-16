/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCovers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicOriented

/-! # Primitive genus-two localization and the infinitesimal class action

A degree-one moving edge has two ordered ends. Stabilize the rational
tips and the elliptic bridge before comparing classes. The full smoothing
series recover the cubic action modulo the top subspace on the one-marked
space. Identifying the fixed-locus sum with a virtual pushforward remains
a geometric input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicClassComparison

open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration
open GenusTwoLocalizationClass (stable)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCalibrationEdges (fan wall Active tangent tangent_ne_zero deformation weight_inactive)
open PrimitiveCubicAction (action vertex insertion)
open PrimitiveCubicCovers (loci through_three)
open PrimitiveCubicOriented (side contraction)
open PrimitiveCubicLoop (cubic)

variable (X : SurfaceTarget) (d : Direction X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (a : Index X → Coefficient)

local notation "B" => presentation X
local notation "s₁" => stable 1
local notation "V" => vertex X F
local notation "top" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4

/-- The outgoing flag is a unit in the exact character field. -/
def outgoing (t : Fin 3) : Coefficientˣ := Units.mk0 (tangent X t) (tangent_ne_zero X t)

/-- Read the producer's degree-one moving factor. The proof of successful
evaluation prevents a missing factor from being interpreted as zero. -/
def deformationFactor (t : Fin 3) (h : Active X d t) : Coefficient :=
  (SurfaceLocalizationEdge.atEdge? (fan X) (wall X t) 1).get (by
    rw [deformation X d t h]
    rfl)

theorem deformationFactor_eq (t : Fin 3) (h : Active X d t) :
    deformationFactor X d t h = (B).weights d t * tangent X t := by
  unfold deformationFactor
  simp only [deformation X d t h, Option.get_some]

/-- The stabilized fixed-locus class. The full curve selects walls, each
with both choices of distinguished end and three genus allocations. The
edge has covering degree one and distinct images, so no symmetry factor
is required. The input is the vector of fixed-point restrictions. -/
def stabilized : C.H 2 (Fin 1) :=
  ∑ t, if h : Active X d t then
    let pair := (B).pairs t
    deformationFactor X d t h •
      (loci X F P I U S a pair.left pair.right (outgoing X t) +
       loci X F P I U S a pair.right pair.left (-outgoing X t))
  else 0

variable (hp : ∀ i, vertex X F i (stable 1).option =
      C.forget 2 (Fin 1) (stable 1) (vertex X F i (stable 1)))
    (hk : P.kappa U 2 (Fin 1) s₁ 0 = 3)
    {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (Z : StrataRealization CQ 2 (Fin 1))
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)

include hp hk in
/-- Both orientations of the same wall carry the same moving factor.
The contraction changes sign at the reverse end because the flag does. -/
theorem wall_comparison (t : Fin 3) (ht : Active X d t) :
    let pair := (B).pairs t
    let endClass := side X a (fun i ↦ V i s₁) (insertion X F P I U S a)
    deformationFactor X d t ht •
      (loci X F P I U S a pair.left pair.right (outgoing X t) +
       loci X F P I U S a pair.right pair.left (-outgoing X t)) -
      (B).weights d t • (endClass pair.left pair.right (tangent X t) -
        endClass pair.right pair.left (-tangent X t)) ∈ top := by
  let q := (B).pairs t
  have hl := through_three X F P I U S a q.left q.right (outgoing X t) (hp q.left) hk
  have hr := through_three X F P I U S a q.right q.left (-outgoing X t) (hp q.right) hk
  dsimp only
  rw [deformationFactor_eq, mul_smul, ← smul_sub]
  apply Submodule.smul_mem
  rw [smul_add]
  convert (top).sub_mem hl hr using 1
  rw [Units.val_neg, neg_smul]
  dsimp only [side, outgoing, Units.val_mk0, q]
  abel

include hp hk in
/-- Comparison in the ambient cohomology modulo the top subspace, before
any integration or use of source moment values. The normalized pure
cubic coefficient has zero diagonal, so the separate cubic row drops out. -/
theorem through_three :
    stabilized X d F P I U S a -
      action X d F P I U S Z L (cubic X) a ∈ top := by
  simp only [action, PrimitiveCubicExpansion.pure_diagonal,
    PrimitiveCubicConnection.cubic_variation,
    PrimitiveCubicTransport.cubic_diagonal, mul_zero, zero_smul, add_zero]
  rw [contraction X d a (fun i ↦ V i s₁) (insertion X F P I U S a),
    stabilized, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro t _
  by_cases ht : Active X d t
  · rw [dif_pos ht]
    exact wall_comparison X d F P I U S a hp hk t ht
  rw [dif_neg ht, weight_inactive X d t ht, zero_smul, sub_zero]
  exact Submodule.zero_mem _

include hp hk in
/-- Every homogeneous positive-degree test gives the same pairing, even
for mixed coefficient classes with no grading on the surface state space. -/
theorem test {n : ℕ} (hn : 0 < n) (z : C.H 2 (Fin 1)) (hz : z ∈ (C.H 2 (Fin 1)).degree n) :
    I.integrate 2 _ s₁ (stabilized X d F P I U S a * z) =
      I.integrate 2 _ s₁ (action X d F P I U S Z L (cubic X) a * z) := by
  have hr := through_three X d F P I U S a hp hk Z L
  rw [← sub_eq_zero, ← map_sub, ← sub_mul,
    C.eq_zero_of_dimension_lt _ _ s₁ _ _ (SetLike.mul_mem_graded hr hz) (by
      change 4 < 4 + n
      omega), map_zero]

end AxiomaticGW.GKM.PrimitiveCubicClassComparison
