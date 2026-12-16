/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicGeometry
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicForget
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicNode

/-! # Pairing the primitive infinitesimal graph action with a cotangent class

The degree-zero vertices are taken from the same curve-class theory as the
positive coefficient. The class formula retains the marked leg, translation,
ordered elliptic gluing, motion of the frame and diagonal cubic row. A comparison
through codimension three suffices because the test consumes the last degree.
Identifying the positive geometric class with this action is a separate input.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicAction

open EquivariantCoefficients EquivariantCalibrationReplay Matrix RelationCertificate
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable)
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveCubicExpansion (motion pureEntry)
open PrimitiveCubicMoment (predicted)
open GenusTwoClassicalCubicRows (columns cubic)
open PrimitiveCubicForget (translation)
open PrimitiveQuadraticLoop (Mat)
open SmallQuantumGeneratorComparison (generator)
open GenusTwoCubicMoment (evaluate)
open scoped TensorProduct

variable (X : SurfaceTarget) (d : Direction X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (Z : StrataRealization CQ 2 (Fin 1))
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)

local notation "p" => P.psi 2 (Fin 1) (stable 1) 0

/-- The inverse column supplies the fixed projector in the submitted basis. -/
theorem restrictions_projector (i : Index X) :
    (request X).restrictions *ᵥ (tables X).inverse.col i = Pi.single i 1 := by
  have hi := (accepted X).restrictions_inverse
  rw [(accepted X).restrictions_eq] at hi
  rw [← mulVec_single_one, mulVec_mulVec, hi, one_mulVec]

/-- All flags on a classical vertex carry the same projector. -/
def vertex (i : Index X) {g : ℕ} {A : Type} [Fintype A] (s : StableArity g A) : C.H g A :=
  F.omega g A s 0 (fun _ ↦ (tables X).inverse.col i)

/-- The only source integrals needed for the mixed terms are at curve zero.
Each range is bounded by the order of the infinitesimal loop. -/
structure Moments : Prop where
  /-- The original marking, including the powers contributed by the inverse leg. -/
  single : ∀ (i : Index X) (k : Fin 4), I.integrate 2 _ (stable 1)
    (p ^ (k.val + 1) * vertex X F i (stable 1)) = PrimitiveCubicSmooth.single X i (k.val + 1)
  /-- The old marking followed by the extra translation marking. -/
  extra : ∀ (i : Index X) (m : Fin 3), I.integrate 2 _ (stable 1).option
    (P.psi 2 _ (stable 1).option (some 0) *
      (P.psi 2 _ (stable 1).option none ^ (m.val + 2) * vertex X F i (stable 1).option)) =
        PrimitiveCubicSmooth.pair X i (m.val + 2)
  /-- The elliptic component with the original marking and the left node. -/
  left : ∀ (i : Index X) (k : ℕ), k ≤ 2 → I.integrate 1 _ markedStable
    (P.psi 1 _ markedStable (some 0) *
      (P.psi 1 _ markedStable none ^ k * vertex X F i markedStable)) =
        PrimitiveCubicSplit.pair X i k
  /-- The elliptic component with only the right node. -/
  right : ∀ (j : Index X) (k : ℕ), k ≤ 2 → I.integrate 1 _ unmarkedStable
    (P.psi 1 _ unmarkedStable none ^ k * vertex X F j unmarkedStable) =
      PrimitiveCubicSplit.single X j k

/-- A single colour change with the coefficient of the loop factored out.
The ordered split has no exchange symmetry since only the left side is marked. -/
def insertion (a : Index X → Coefficient) (i j : Index X) (m : Fin 3) : C.H 2 (Fin 1) :=
  a i • translation P U (vertex X F i (stable 1).option) m -
    a j • (p ^ (m.val + 1) * vertex X F i (stable 1)) +
    (a i * (request X).euler j) • PrimitiveCubicNode.node P S (vertex X F i markedStable)
      (vertex X F j unmarkedStable) m

/-- First variation of the class in one primitive direction, tested through
codimension three. The input vector consists of fixed-point restrictions. -/
def action (Y : Mat X) (a : Index X → Coefficient) : C.H 2 (Fin 1) :=
  ∑ i, ((motion X d a i • vertex X F i (stable 1) +
      ∑ j, if i = j then 0 else ∑ m, pureEntry X d Y m i j • insertion X F P I U S a i j m) +
    (a i * ((request X).euler i * pureEntry X d Y 2 i i)) •
      L.lift ((1 : Coefficient) ⊗ₜ[ℚ] Z.map (interpret columns cubic)))

variable (H : Moments X F P I) (N : NonseparatingPushforward C I) (K : PsiForgetFormula P)
    (hK : PsiBoundaryExpansion.TailCompatible K S N)

include H in
/-- Evaluate a single ordered genus-one splitting using the two curve-zero vertices. -/
theorem node_eq (i j : Index X) (m : Fin 3) :
    I.integrate 2 _ (stable 1) (p * PrimitiveCubicNode.node P S (vertex X F i markedStable)
      (vertex X F j unmarkedStable) m) = PrimitiveCubicSplit.value X i j m := by
  rw [PrimitiveCubicNode.integrate_node, PrimitiveCubicSplit.value]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.mp hl
  rw [H.left i _ (by omega), H.right j _ (by omega)]

include H hK in
private theorem insertion_eq (a : Index X → Coefficient) (i j : Index X) (m : Fin 3) :
    I.integrate 2 _ (stable 1) (p * insertion X F P I U S a i j m) =
      PrimitiveCubicMoment.insertion X a i j m := by
  have hs := H.single i ⟨m.val + 1, by omega⟩
  dsimp only at hs
  simp only [insertion, mul_add, mul_sub, mul_smul_comm, map_add, map_sub, map_smul, smul_eq_mul]
  rw [PrimitiveCubicForget.integrate_translation P U S N K hK, H.extra,
    ← mul_assoc p (p ^ _), ← pow_succ', hs, node_eq X F P I S H,
    PrimitiveCubicMoment.insertion]

private theorem diagonal_eq :
    I.integrate 2 _ (stable 1)
      (p * L.lift ((1 : Coefficient) ⊗ₜ[ℚ] Z.map (interpret columns cubic))) =
        (evaluate PQ IQ Z (interpret columns cubic) : Coefficient) := by
  letI : Algebra ℚ Coefficient := OreLocalization.instAlgebra
  rw [mul_comm, ← L.psi, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, L.trace]
  rfl

include H hK in
/-- Pair the class formula term by term. The inputs are degree-zero vertex moments,
the proper pushforwards, and the cotangent correction for a forgotten point. -/
theorem integrate_action (Y : Mat X) (a : Index X → Coefficient) :
    I.integrate 2 _ (stable 1) (p * action X d F P I U S Z L Y a) =
      predicted X d (evaluate PQ IQ Z) Y a := by
  rw [action, predicted, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := H.single i 0
  change I.integrate 2 _ (stable 1) (p ^ 1 * vertex X F i (stable 1)) =
    PrimitiveCubicSmooth.single X i 1 at hs
  rw [pow_one] at hs
  simp only [mul_add, map_add, mul_smul_comm, map_smul, smul_eq_mul, hs,
    diagonal_eq P I Z L, PrimitiveCubicResponse.pairing_sub, Finset.mul_sum, map_sum]
  rw [mul_assoc (a i) ((request X).euler i * pureEntry X d Y 2 i i)]
  refine congrArg (· + _) (congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  by_cases hij : i = j
  · rw [PrimitiveCubicMoment.mixed, if_pos hij, if_pos hij, mul_zero, map_zero]
  simp only [PrimitiveCubicMoment.mixed, if_neg hij, Finset.mul_sum, map_sum, mul_smul_comm,
    map_smul, smul_eq_mul, insertion_eq X F P I U S H N K hK]

include H hK in
/-- A geometric identification through order three suffices. Any difference
of codimension four pairs to zero with the old cotangent. -/
theorem ancestor (Y : Mat X) (a : Index X → Coefficient)
    (hclass : F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) -
      action X d F P I U S Z L Y ((request X).restrictions *ᵥ a) ∈ (C.H 2 (Fin 1)).degree 4) :
    I.integrate 2 _ (stable 1)
      (F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) * p) =
        predicted X d (evaluate PQ IQ Z) Y ((request X).restrictions *ᵥ a) := by
  rw [← integrate_action X d F P I U S Z L H N K hK, mul_comm _ p, ← sub_eq_zero, ← map_sub,
    ← mul_sub]
  exact I.integrate_of_degree_ne 2 _ (stable 1) _ _
    (SetLike.mul_mem_graded (P.psi_degree 2 _ (stable 1) 0) hclass) (by decide)

include H hK in
/-- The primitive descendant specializes to zero for the normalized cubic action.
No numerical positive-degree ancestor equality is assumed. -/
theorem specializes (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (a : Index X → Coefficient) (hZ : GenusTwoClassicalComparison.PacketRelations Z.map)
    (hzero : F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ cal 1 (generator X d) a) =
      L.lift (GenusTwoClassicalComparison.graph Z.map X
        ((request X).restrictions *ᵥ cal 1 (generator X d) a)))
    (hclass : F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) -
      action X d F P I U S Z L (PrimitiveCubicLoop.cubic X) ((request X).restrictions *ᵥ a) ∈
        (C.H 2 (Fin 1)).degree 4) :
    Specializes (PrimitiveCubicGeometry.descendant X d F P I cal a) 0 := by
  rw [PrimitiveCubicGeometry.descendant_eq X d F P I cal Z hZ L (PrimitiveCubicLoop.cubic X)
    a hzero (ancestor X d F P I U S Z L H N K hK _ a hclass)]
  exact PrimitiveCubicMoment.specializes X d _ _

end AxiomaticGW.GKM.PrimitiveCubicAction
