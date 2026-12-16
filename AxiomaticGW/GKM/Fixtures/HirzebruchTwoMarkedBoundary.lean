/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedFlags
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.Tautological.RationalTailPullback

/-! # Elliptic boundary terms of the one-marked exceptional double

The six elliptic splits and two parallel covers use the classical projector
classes of the supplied theory. The moving amplitude includes the constant
flag denominators and all graph orders. Each remaining smoothing series is
normalized to have constant term one. The identification of the projector
classes with geometric Hodge classes is independent of the vanishing of
the scalar part proved here.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedBoundary

open EquivariantCoefficients (Coefficient)
open GenusTwoLocalizationClass (stable)
open HirzebruchTwoMarkedFlags (pole)
open HirzebruchTwoWindow (wallWeight)
open LoopSeparatingGysin
open PrimitiveCubicAction (vertex)
open PsiBoundaryExpansion (tailPush)
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)
    (D : ConnectedDegreeZero C)

/-- The two outgoing flags of an elliptic center have equal characters.
The outer `none` belongs to the leaf which is contracted after forgetting the map. -/
def forgetLeaf {A : Type} [Fintype A] (s : StableArity 1 (Option A))
    (q : Fin 4) (w : Coefficientˣ) : C.H 1 (Option A) :=
  U.push 1 _ s (vertex X F q s.option *
    pole P s.option (some none) w * pole P s.option none w)

/-- Slots 7–14 of the one-marked inventory, in order. The marked elliptic
side goes on the left in a separating gluing. An empty rational leaf requires
a proper forgetful push in slots 8 and 9. In slot 10 the attaching flag
survives as the marking. A marked rational center remains trivalent in slots
11 and 14, so attach it before the final gluing. An unmarked bivalent center
in slots 12 and 13 contracts directly to the node. -/
def glue
    (v : ∀ {A : Type} [Fintype A], Fin 4 → StableArity 1 A → C.H 1 A)
    (leaf : ∀ {A : Type} [Fintype A], StableArity 1 (Option A) →
      Fin 4 → Coefficientˣ → C.H 1 (Option A))
    (r : Bool) : Fin 8 → C.H 2 (Fin 1) :=
  let p : Fin 4 := if r then 3 else 1
  let q : Fin 4 := if r then 1 else 3
  let w := wallWeight r
  let z := Units.mk0 ((w : Coefficient) / 2) (div_ne_zero w.ne_zero two_ne_zero)
  let left (i : Fin 4) (t : Coefficientˣ) :=
    v i markedStable * pole P markedStable none t
  let right (i : Fin 4) (t : Coefficientˣ) :=
    v i unmarkedStable * pole P unmarkedStable none t
  let split (a : C.H 1 (Option (Fin 1))) (b : C.H 1 (Option (Fin 0))) :=
    separatingPush S (a ⊗ₜ[Coefficient] b)
  let s := GenusOnePsi.stableArity
  ![split (left p z) (right q (-z)),
    split (left p w) (leaf unmarkedStable q (-w)),
    split (leaf markedStable q (-w)) (right p w),
    split (left q (-w) * pole P markedStable (some 0) (-w)) (right p w),
    split (tailPush S s 0 (v q s * pole P s 0 (-w))) (right q (-w)),
    split (left q (-w)) (right q (-w)),
    loopPush N (v p loopStable * pole P loopStable none w *
      pole P loopStable (some none) w),
    loopPush N (tailPush S markedStable (some 0)
      (left p w * pole P markedStable (some 0) w))]

/-- Apply the same ordered gluing operations to the curve-zero projectors
and the elliptic leaf pushforwards of the supplied theory. -/
def stabilized (r : Bool) : Fin 8 → C.H 2 (Fin 1) :=
  glue P S N (fun {_} _ i s ↦ vertex X F i s) (fun {_} _ ↦ forgetLeaf U P F) r

local notation "sc" => D.scalar 2 (Fin 1) (stable 1)

/-- Every raw separating push of two elliptic factors has positive
codimension, even for inhomogeneous decorations. -/
theorem scalar_separatingPush (a : C.H 1 (Option (Fin 1))) (b : C.H 1 (Option (Fin 0))) :
    sc (separatingPush S (a ⊗ₜ[Coefficient] b)) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 1))).degree with
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add a c ha hc => rw [TensorProduct.add_tmul, map_add, map_add, ha, hc, add_zero]
  | @homogeneous k a =>
    induction b using DirectSum.Decomposition.inductionOn (C.H 1 (Option (Fin 0))).degree with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add b c hb hc => rw [TensorProduct.tmul_add, map_add, map_add, hb, hc, add_zero]
    | @homogeneous l b =>
      apply D.scalar_eq_zero_of_mem_degree (stable 1) (Nat.succ_ne_zero (k + l))
      simp only [separatingPush, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        separatingTransport]
      apply C.rename_degree
      exact S.push_degree 1 1 _ _ markedStable unmarkedStable _ _
        (tmul_mem_tensorDegree _ _ a.property b.property)

/-- The raw handle push also raises each homogeneous degree by one. -/
theorem scalar_loopPush (a : C.H 1 LoopLabels) : sc (loopPush N a) = 0 := by
  induction a using DirectSum.Decomposition.inductionOn (C.H 1 LoopLabels).degree with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | @homogeneous k a =>
    exact D.scalar_eq_zero_of_mem_degree (stable 1) (Nat.succ_ne_zero k)
      (N.push_degree 1 _ (stable 1) k _ a.property)

/-- No elliptic split or cycle contributes to the fundamental coefficient. -/
theorem scalar_stabilized (r : Bool) (i : Fin 8) :
    sc (stabilized U P S N F r i) = 0 := by
  fin_cases i <;> first
    | exact scalar_separatingPush S D _ _
    | exact scalar_loopPush N D _

end AxiomaticGW.GKM.HirzebruchTwoMarkedBoundary
