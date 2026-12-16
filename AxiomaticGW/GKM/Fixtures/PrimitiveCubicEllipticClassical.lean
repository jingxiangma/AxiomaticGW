/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalEquality
public import AxiomaticGW.GKM.Fixtures.LoopSeparatingGysin
public import AxiomaticGW.GKM.GiventalKappaRealization
import AxiomaticGW.GKM.Fixtures.EllipticCoverHodge
import AxiomaticGW.GKM.Fixtures.EllipticPacketClassical
import AxiomaticGW.GKM.GiventalGraphNaturality

/-! # The classical graph classes on both sides of the elliptic bridge

The same global realization supplies all local operations on the two-point
elliptic space and its normalizations. The component with only the node
uses the one-point divisor identities. Relabeling returns both comparisons
to the original option labels with the node at `none`.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticClassical

open EquivariantCoefficients
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)
open GiventalGraphAction (graphClass factors graphClass_independent)
open ClassicalBernoulliLoop (certifiedJet)
open GiventalEllipticTwoFrame (stable handleStable labels)
open LoopSeparatingGysin (markedStable unmarkedStable)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : GiventalKappaRealization.Laws A U F N P)

local notation "four" => WDVV.stableArity
local notation "three" => StableArity.zero_option_fin_two

/-- Restrict the realization to the finite diagrams used by the divisor comparison. -/
private def geometry :
    GiventalEllipticTwoGeometricSewing.Geometry (A 1 (Fin 2)) (A 0 (Fin 4)) where
  integration := I
  forget := U
  sep := F
  irr := N
  psi := P
  psiForget := L.psiForget
  square := L.square
  baseChange := L.baseChange
  tail := L.tail
  sectionLaw := L.sectionLaw
  ellipticNew := A 1 _
  rationalNew := A 0 _
  ellipticComponent := A 1 _
  rationalComponent := A 0 _
  ellipticSplit := A 1 _
  rationalSplit := A 0 _
  normalization := A 0 _
  elliptic_one := L.one 1 _ stable
  rational_one := L.one 0 _ four
  elliptic_kappa := (L.corolla 1 _ stable).kappaGenerator 1
  rational_kappa := (L.corolla 0 _ four).kappaGenerator 1
  elliptic_psi := L.leg 1 _ stable
  rational_psi := L.leg 0 _ four
  elliptic_new_psi := L.leg 1 _ stable.option
  rational_new_psi := L.leg 0 _ (four).option
  elliptic_new_one := L.one 1 _ stable.option
  rational_new_one := L.one 0 _ (four).option
  elliptic_component_one := L.one 1 _ handleStable
  rational_component_one := L.one 0 _ three
  normalization_one := L.one 0 _ (StableArity.double_option_iff.mpr stable)
  elliptic_sep := L.separating 1 0 _ _ handleStable three
  rational_sep := L.separating 0 0 _ _ three three
  elliptic_relabel := L.relabel 1 _ _ (handleStable.separating three) stable finSumFinEquiv
  rational_relabel := fun j ↦ L.relabel 0 _ _ ((three).separating three) four (WDVV.labels j)
  elliptic_irr := L.nonseparating 0 _ stable

/-- The second auxiliary marking and the handle use the same forgetful laws. -/
private def operations : EllipticPairTopVolumes.Operations (geometry L) where
  second := A 1 _
  handleNew := A 1 _
  corolla := L.corolla 1 _ stable
  second_kappa := (L.corolla 1 _ stable.option).kappaGenerator 1
  second_psi := L.leg 1 _ stable.option.option
  second_one := L.one 1 _ stable.option.option
  handle_kappa := (L.corolla 1 _ handleStable).kappaGenerator 1
  handle_psi := L.leg 1 _ handleStable
  handle_new_psi := L.leg 1 _ handleStable.option
  handle_new_one := L.one 1 _ handleStable.option
  normalization := L.relabel 0 _ _ four (StableArity.double_option_iff.mpr stable) labels

variable (curves : EllipticPairVolumes.Geometry U F N P)
    (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)

include L in
private theorem relabel {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity 1 S) (t : StableArity 1 T) (e : S ≃ T) (i : Index X)
    (h : graphClass (certifiedJet X 3) 1 (A 1 S) (fun _ ↦ Pi.single i 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 S s (fun _ ↦ Pi.single i 1)) :
    graphClass (certifiedJet X 3) 1 (A 1 T) (fun _ ↦ Pi.single i 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 T t (fun _ ↦ Pi.single i 1) := by
  refine ((factors (certifiedJet X 3)).graphClass_relabel id (A 1 S) (A 1 T) s t e
    (L.relabel 1 S T s t e) (fun _ ↦ Pi.single i 1)).symm.trans ?_
  refine (congrArg (C.rename 1 S T s t e) h).trans ?_
  exact congrArg (fun f ↦ f (fun _ ↦ Pi.single i 1))
    ((SurfaceHodgeCohFT.theory X H).relabel 1 S T s t e)

include L curves hL

/-- On the component carrying the old mark, order two already determines the
class. Detection is needed only for the top degree of the two-marked curve. -/
theorem marked
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, I.integrate 1 _ stable z = 0 → z = 0)
    (i : Index X) :
    graphClass (certifiedJet X 3) 1 (A 1 (Option (Fin 1))) (fun _ ↦ Pi.single i 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ markedStable (fun _ ↦ Pi.single i 1) := by
  apply relabel X L H stable markedStable (finSuccEquiv 1) i
  refine (graphClass_independent (certifiedJet X 3) (certifiedJet X 2) stable
    (by decide) (by decide) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) _ _).trans ?_
  exact EllipticPairClassicalComparison.equality X (geometry L) curves H hL (operations L) detect _

open EllipticClassicalDiagonal (tangent tangent_ne_zero)

/-- On the component carrying only the node, the one-point divisor equations
are part of the curve laws. No top-degree detection is needed. -/
theorem unmarked (i : Index X) :
    graphClass (certifiedJet X 3) 1 (A 1 (Option (Fin 0))) (fun _ ↦ Pi.single i 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ unmarkedStable (fun _ ↦ Pi.single i 1) := by
  apply relabel X L H stableArity unmarkedStable (finSuccEquiv 0) i
  have loop : GenusOnePsi.loopExpression.Compatible A F N :=
    ⟨L.one 0 _ (StableArity.double_option_iff.mpr stableArity), L.nonseparating 0 _ stableArity⟩
  rw [EllipticPacketClassical.graphClass_eq_classValue_of_operations X 3 _ U N P
    (by decide) A F (L.leg 1 _ stableArity) (L.one 1 _ stableArity)
    (L.leg 1 _ stableArity.option) (L.one 1 _ stableArity.option)
    ((L.corolla 1 _ stableArity).kappaGenerator 1) loop,
    EllipticClassicalDiagonal.classValue_eq_tangent_factors X U N P _ curves.laws.kappa curves.hp,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Pi.single_eq_same, one_smul, EllipticCoverHodge.projector,
      EllipticCoverStabilization.tangent_twist P H hL,
      EllipticClassicalDiagonal.hodge_factors _ _ (tangent_ne_zero X i 0) (tangent_ne_zero X i 1)
        _ (P.psi_degree _ _ _ _)]
    have h : (tangent X i 0 + tangent X i 1) / (tangent X i 0 * tangent X i 1) =
        (tangent X i 0)⁻¹ + (tangent X i 1)⁻¹ := by
      field_simp [tangent_ne_zero]
      exact add_comm _ _
    rw [h]
    rfl
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]

end AxiomaticGW.GKM.PrimitiveCubicEllipticClassical
