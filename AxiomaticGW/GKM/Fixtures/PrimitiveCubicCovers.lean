/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicStabilization
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNodeSeries
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction

/-! # Stabilized classes from the three primitive genus distributions

Use the full cotangent inverses at each flag. The rational tips are
treated by proper stabilization and the marked elliptic side is ordered.
The vertex classes come from curve zero in the given curve-class theory.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicCovers

open EquivariantCoefficients EquivariantCalibrationReplay
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable separatingTransport)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCubicAction (vertex insertion)
open PrimitiveCubicStabilization (carried forgotten)
open PrimitiveCubicNodeSeries (series_sub bridge_eq)
open StableBridgeLocalization (flag bridge)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (a : Index X → Coefficient) (i j : Index X) (u : Coefficientˣ)

local notation "s₁" => stable 1
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "V" => vertex X F
local notation "D" => EvenGradedAlgebra.degree (C.H 2 (Fin 1)) 4

/-- One orientation of a degree-one cover. The genus-two or marked
elliptic component lies at `i`. In the first summand the insertion is
at the far rational tip and its attaching flag becomes the old marking.
In the second the tip is empty and the flag is forgotten. In the last,
the two stable components retain the branches of the separating node.
The edge deformation factor is applied once, outside this expression. -/
def loci : C.H 2 (Fin 1) :=
  e i • (a j • (V i s₁ * flag P s₁ 0 u) +
    a i • UnstableTailLocalization.unmarked P U s₁ u (V i (stable 1).option) +
    (a i * e j) • separatingTransport C
      (bridge P S markedStable unmarkedStable u (V i markedStable) (V j unmarkedStable)))

private theorem split :
    (u : Coefficient) • separatingTransport C
      (bridge P S markedStable unmarkedStable u (V i markedStable) (V j unmarkedStable)) +
      ∑ m : Fin 3, ((u : Coefficient) ^ (m.val+1))⁻¹ • PrimitiveCubicNode.node P S
        (V i markedStable) (V j unmarkedStable) m ∈ D := by
  have ht := (D).smul_mem (u : Coefficient)
    (series_sub P S (V i markedStable) (V j unmarkedStable) _ u.ne_zero)
  have hc (m : Fin 3) : (u : Coefficient) * (-((u : Coefficient) ^ (m.val+2))⁻¹) =
      -((u : Coefficient) ^ (m.val+1))⁻¹ := by
    rw [mul_neg, ← inv_pow, pow_succ' _ (m.val+1), mul_inv_cancel_left₀ u.ne_zero, inv_pow]
  rw [bridge_eq]
  rw [smul_sub, Finset.smul_sum] at ht
  simp only [smul_smul, hc] at ht
  simpa only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add] using ht

/-- The three stabilized contributions give the motion, translation,
inverse leg and node at this endpoint, modulo the last curve degree. -/
theorem through_three
    (hp : V i (stable 1).option = C.forget 2 (Fin 1) s₁ (V i s₁))
    (hk : P.kappa U 2 (Fin 1) s₁ 0 = 3) :
    (u : Coefficient) • loci X F P I U S a i j u -
      e i • ((a j - 3 * a i) • V i s₁ -
        ∑ m : Fin 3, ((u : Coefficient) ^ (m.val + 1))⁻¹ • insertion X F P I U S a i j m)
      ∈ D := by
  have hc := (D).smul_mem (a j) (carried P (V i s₁) u)
  have hf := (D).smul_mem (a i) (forgotten P U (V i s₁) (V i (stable 1).option) u hp hk)
  have hn := (D).smul_mem (a i * e j) (split X F P I S i j u)
  rw [loci, smul_comm (u : Coefficient) (e i), ← smul_sub]
  apply Submodule.smul_mem
  convert (D).add_mem ((D).add_mem hc hf) hn using 1
  simp only [insertion, smul_add, smul_sub, Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, smul_comm (a i) ((_ ^ _)⁻¹ : Coefficient),
    smul_comm (a j) ((_ ^ _)⁻¹ : Coefficient), smul_comm (a i * e j) ((_ ^ _)⁻¹ : Coefficient)]
  rw [sub_smul, mul_smul (3 : Coefficient) (a i), smul_comm (3 : Coefficient) (a i),
    smul_comm (u : Coefficient) (a j), smul_comm (u : Coefficient) (a i),
    smul_comm (u : Coefficient) (a i * e j)]
  abel

end AxiomaticGW.GKM.PrimitiveCubicCovers
