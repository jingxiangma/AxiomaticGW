/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedBoundary
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticSources

/-! # Elliptic projectors on the marked exceptional double

The one- and two-point classes follow from the primitive geometry by relabelling.
In slots 9 and 13 the elliptic vertex has three labels. Coincidence of the
evaluations on a constant map kills mixed fixed projectors there. Expanding the
flat unit then reduces the repeated projector to the two-point class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedElliptic

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (accepted request tables)
open LoopSeparatingGysin (markedStable loopStable LoopLabels)
open PrimitiveCubicAction (vertex restrictions_projector)
open EllipticPairVolumes (ellipticBoundary)
open Matrix

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "V" => Fin 4 → Coefficient
local notation "e" => Matrix.col (StateSpaceCertificate.Tables.inverse (tables X))

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C} {F : CurveClassCohFT Coefficient V (X).Curve (X).effective C}
    (G : PrimitiveCubicEllipticSources.Geometry X F P I)
    (hu : F.unit = Pi.single (request X).unitIndex 1)

/-- At curve zero the first evaluation cannot land at a different fixed
point from the other two. This input specifies no repeated-projector value. -/
def Disjoint (F : CurveClassCohFT Coefficient V (X).Curve (X).effective C) (i : Fin 4) : Prop :=
  ∀ j : Fin 4, j ≠ i → F.omega 1 LoopLabels loopStable 0
    (Option.elim' (e j) (fun _ ↦ e i)) = 0

/-- If all three evaluations use a common fixed point, the mixed terms
vanish for any choice of the local classes, before integration. -/
theorem disjoint_of_coincident (z : Fin 4 → C.H 1 LoopLabels)
    (hc : ∀ a : LoopLabels → V, F.omega 1 LoopLabels loopStable 0 a =
      ∑ p, (∏ m, ((request X).restrictions *ᵥ a m) p) • z p) (i : Fin 4) : Disjoint F i := by
  intro j hj
  rw [hc]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : p = i
  · subst p
    rw [Finset.prod_eq_zero (Finset.mem_univ none) (by
      change ((request X).restrictions *ᵥ e j) i = 0
      rw [restrictions_projector, Pi.single_eq_of_ne hj.symm]), zero_smul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ (some none)) (by
      change ((request X).restrictions *ᵥ e i) p = 0
      rw [restrictions_projector, Pi.single_eq_of_ne hp]), zero_smul]

include hu in
private theorem unit_sum : F.unit = ∑ j : Fin 4, e j := by
  have h : (tables X).inverse *ᵥ 1 = ∑ j : Fin 4, e j := mulVec_one _
  rw [hu, ← h, ← (accepted X).unit_eq, ← mulVec_single_one, mulVec_mulVec,
    (accepted X).inverse_restrictions, one_mulVec]

include hu in
/-- The repeated projector at three labels is pulled back across the
outer flag, using only the unit and vanishing of mixed projectors. -/
theorem pullback_three (i : Fin 4) (h : Disjoint F i) :
    vertex X F i loopStable = C.forget 1 _ markedStable (vertex X F i markedStable) := by
  let a : LoopLabels → V := fun _ ↦ e i
  have upd (x : V) : Function.update a none x = Option.elim' x (fun _ ↦ e i) := by
    funext s
    cases s <;> rfl
  rw [vertex, vertex, ← F.unit_insert]
  trans F.omega 1 LoopLabels loopStable 0 (Function.update a none F.unit)
  swap
  · apply congrArg (F.omega 1 LoopLabels loopStable 0)
    funext x
    cases x <;> rfl
  rw [unit_sum hu, MultilinearMap.map_update_sum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [show e i = a none from rfl, Function.update_eq_self]
  · intro j _ hj
    rw [upd, h j hj]

private theorem relabel {A B : Type} [Fintype A] [Fintype B]
    (i : Fin 4) {s : StableArity 1 A} (t : StableArity 1 B) (h : Fintype.card A = Fintype.card B)
    (hs : vertex X F i s =
      (SurfaceHodgeCohFT.theory X G.chern).omega 1 A s (fun _ ↦ Pi.single i 1)) :
    vertex X F i t =
      (SurfaceHodgeCohFT.theory X G.chern).omega 1 B t (fun _ ↦ Pi.single i 1) := by
  let f := Fintype.equivOfCardEq h
  have hF : C.rename 1 _ _ s t f (vertex X F i s) = vertex X F i t :=
    congrArg (fun m ↦ m (fun _ ↦ e i)) (F.relabel 1 A B s t f 0)
  rw [← hF, hs]
  exact congrArg (fun m ↦ m (fun _ ↦ Pi.single i 1))
    ((SurfaceHodgeCohFT.theory X G.chern).relabel 1 A B s t f)

variable {A : Type} [Fintype A]

/-- In particular the two labels of slot 8 can be written as two nested
options over the empty type. No three-point input is needed. -/
theorem vertex_eq_of_le_two (i : Fin 4) (s : StableArity 1 A) (hc : Fintype.card A ≤ 2) :
    vertex X F i s =
      (SurfaceHodgeCohFT.theory X G.chern).omega 1 A s (fun _ ↦ Pi.single i 1) := by
  have ha : 1 ≤ Fintype.card A := by unfold StableArity at s; omega
  rcases (show Fintype.card A = 1 ∨ Fintype.card A = 2 by omega) with h | h
  · exact relabel G i s (by rw [h]; decide) (G.unmarked i)
  · exact relabel G i s (by rw [h]; decide) (G.marked i)

include hu in
/-- All elliptic labels in the marked 2E support carry the same Hodge twist. -/
theorem vertex_eq (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 A)
    (hc : Fintype.card A ≤ 3) :
    vertex X F i s =
      (SurfaceHodgeCohFT.theory X G.chern).omega 1 A s (fun _ ↦ Pi.single i 1) := by
  by_cases h₂ : Fintype.card A ≤ 2
  · exact vertex_eq_of_le_two G i s h₂
  have h₃ : Fintype.card A = 3 := by omega
  refine relabel G i (s := loopStable) s (by rw [h₃]; decide) ?_
  rw [pullback_three hu i h, G.marked, EllipticCoverHodge.projector,
    EllipticCoverHodge.projector]
  exact (HodgeCohFT.tangentTwist G.chern (SurfaceHodgeCohFT.tangentUnit X i)).forget
    1 _ markedStable

include hu in
/-- With the Euler factor restored, the two tangent roots contribute
the signed linear Hodge numerator on every elliptic source. -/
theorem numerator (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 A)
    (hc : Fintype.card A ≤ 3) :
    (request X).euler i • vertex X F i s =
      (request X).euler i • (1 : C.H 1 A) -
        (request X).tangentSum i • ellipticBoundary G.irr s := by
  haveI : Nonempty A := Fintype.card_pos_iff.mp (by unfold StableArity at s; omega)
  rw [vertex_eq G hu i h s hc, EllipticPairProjector.numerator X G.curves G.chern G.hodge]

include hu in
/-- The constant monomial of the elliptic vertex is one. Its correction
uses the negative sum of the inverse tangent weights. -/
theorem projector (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 A)
    (hc : Fintype.card A ≤ 3) :
    vertex X F i s =
      1 - ((request X).tangentSum i / (request X).euler i) • ellipticBoundary G.irr s := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  apply smul_right_injective _ he
  dsimp only
  rw [numerator G hu i h s hc, smul_sub, smul_smul, mul_div_cancel₀ _ he]

include G hu in
/-- Forgetting the outer flag on either elliptic center preserves the
Hodge projector, including its positive-codimension part. -/
theorem pullback (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 A)
    (hc : Fintype.card A ≤ 2) :
    vertex X F i s.option = C.forget 1 _ s (vertex X F i s) := by
  rw [projector G hu i h s.option (by rw [Fintype.card_option]; omega),
    projector G hu i h s (by omega), map_sub, map_one, map_smul,
    EllipticPairVolumes.forget G.sep G.irr G.curves.G]

include hu in
/-- In slots 8 and 9 only the two smoothing poles need to be pushed
forward. The Hodge twist is already on the target of the forgetting map. -/
theorem forgetLeaf_eq (i : Fin 4) (h : Disjoint F i) (s : StableArity 1 (Option A))
    (hc : Fintype.card A ≤ 1) (w : Coefficientˣ) :
    HirzebruchTwoMarkedBoundary.forgetLeaf G.forget P F s i w =
      (1 - ((request X).tangentSum i / (request X).euler i) • ellipticBoundary G.irr s) *
        G.forget.push 1 _ s (HirzebruchTwoMarkedFlags.pole P s.option (some none) w *
          HirzebruchTwoMarkedFlags.pole P s.option none w) := by
  have ha : Fintype.card (Option A) ≤ 2 := by rw [Fintype.card_option]; omega
  rw [HirzebruchTwoMarkedBoundary.forgetLeaf, pullback G hu i h s ha, mul_assoc,
    G.forget.projection_formula, projector G hu i h s (by omega)]

end AxiomaticGW.GKM.HirzebruchTwoMarkedElliptic
