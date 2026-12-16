/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketMetricSewing
public import AxiomaticGW.GKM.GiventalEllipticHandleTestSewing

/-! # Surface-basis contractions at a fixed effective curve class

For each splitting of the curve class, the first summand supplies the inverse
surface metric and the second supplies the lower-genus packet with its two
ordered surface basis insertions. The basis change applies to an arbitrary
graph jet, and the first-order elliptic sewing law realizes the contraction
as pullback on the connected normalization.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovGraphAction GiventalNovikovJet GiventalNovikovEdge GiventalGraphNode
open GiventalEllipticDivisorShapes GiventalEllipticSelfPullback GiventalGraphAction
open GiventalEllipticHandleContraction
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {S : Type} [Fintype S] {C : StableCurveCohomology K} {I : StableCurveIntegration C}
local instance surfaceContractionRatAlgebra : Algebra ℚ (Coefficients D K E) :=
  rationalAlgebra D K E

/-- In any genus and jet order, contract the two open flags in the submitted
surface basis. Each curve splitting assigns the metric its first component
and the rational or higher-genus graph class its second component. -/
theorem surface_node_contraction (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T) (β : B) (hb : β ∈ D.bounded E)
    (l : ℕ) (Z : StrataRealization C l (Option (Option S))) (a : S → ι → NovikovSeries D K) :
    (∑ i, (factors c).graphClass
      (fun w ↦ coeffAt ⟨β,hb⟩ (project D E (h i) * w)) l Z (inputs i (fun s ↦ P *ᵥ a s))) =
      ∑ j, ∑ k, ∑ b : ↥(D.splittings β),
        coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩
          (frame.surfaceInverseMetric c j k) •
          frame.surfaceClass c b.val.2 (split_bounded hb b.val b.property).2 l Z
            (nodeInputs a (Pi.single j 1) (Pi.single k 1)) := by
  classical
  let w (i : ι) (x : TautologicalStratum l (Option (Option S))) :=
    project D E (h i) * (factors c).stratumCoefficient x (inputs i (fun s ↦ P *ᵥ a s))
  let states (j k : ι) (s : Option (Option S)) :=
    P *ᵥ nodeInputs a (Pi.single j 1) (Pi.single k 1) s
  let v (j k : ι) (x : TautologicalStratum l (Option (Option S))) :=
    frame.surfaceInverseMetric c j k * (factors c).stratumCoefficient x (states j k)
  let eval (x : TautologicalStratum l (Option (Option S))) (t : Coefficients D K E) :=
    coeffAtLinear ⟨β,hb⟩ t • Z.map (StrataModule.basis x)
  have graph (x : TautologicalStratum l (Option (Option S))) :
      (∑ i, eval x (w i x)) = ∑ j, ∑ k, eval x (v j k x) := by
    have eq : ∑ i, w i x = ∑ j, ∑ k, v j k x := frame.node_basis_weight c x a
    simpa only [eval, map_sum, Finset.sum_smul] using congrArg (eval x) eq
  let orbits := @TautologicalStratum.boundedStrata (Option (Option S)) _ (Classical.decEq _) l n
  let weighted (j k : ι) := (factors c).graphClass
    (fun t ↦ coeffAt ⟨β,hb⟩ (frame.surfaceInverseMetric c j k * t)) l Z (states j k)
  calc
    _ = ∑ j, ∑ k, weighted j k := by
      change (∑ i, ∑ x ∈ orbits, eval x (w i x)) = ∑ j, ∑ k, ∑ x ∈ orbits, eval x (v j k x)
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ ↦ graph x), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact graphClass_weighted c β hb (frame.surfaceInverseMetric c j k) Z (states j k)

/-- First-order elliptic pullback as sewing two submitted surface basis states,
with the full Novikov convolution of the inverse metric and the rational packet. -/
theorem surface_elliptic_handle_surface_basis [DecidableEq S] (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E 1 g h R T) (β : B) (hb : β ∈ D.bounded E)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s n e)
    (a : S → ι → NovikovSeries D K) :
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) =
      ∑ j, ∑ k, ∑ b : ↥(D.splittings β),
        coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩
          (frame.surfaceInverseMetric c j k) •
          frame.surfaceClass c b.val.2 (split_bounded hb b.val b.property).2 0
            (Z 0 (Option (Option S))) (nodeInputs a (Pi.single j 1) (Pi.single k 1)) :=
  (frame.surface_elliptic_handle_sewing c β hb U F N ψ Z s geom n e cutGeom a).trans
    (frame.surface_node_contraction c β hb 0 (Z 0 _) a)

/-- At any positive jet order the original submitted packet satisfies the tested
sewing law when the homogeneous test leaves at most one codimension on the
rational normalization. The effective splitting multiplies the tested lower
packet by the corresponding coefficient of the inverse surface metric. -/
theorem surface_elliptic_handle_surface_basis_test [DecidableEq S] (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T) (hn : 1 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (j : ℕ) (e : Old j ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s j e)
    (a : S → ι → NovikovSeries D K) (q : ℕ) (z : C.H 0 (Option (Option S)))
    (hz : z ∈ (C.H 0 (Option (Option S))).degree q)
    (hd : StableArity.dimension 0 (Option (Option S)) ≤ q + 1) :
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) * z =
      ∑ j, ∑ k, ∑ b : ↥(D.splittings β),
        coeffAt ⟨b.val.1, (split_bounded hb b.val b.property).1⟩
          (frame.surfaceInverseMetric c j k) •
          (frame.surfaceClass c b.val.2 (split_bounded hb b.val b.property).2 0
            (Z 0 (Option (Option S))) (nodeInputs a (Pi.single j 1) (Pi.single k 1)) * z) := by
  have tested := GiventalEllipticHandleSewing.sewing_test c hn
    (coeffAtLinear (K := K) (D := D) (E := E) ⟨β,hb⟩).toAddMonoidHom U F N ψ Z s
    geom j e cutGeom (fun v ↦ P *ᵥ a v) q z hz hd
  apply tested.trans
  rw [← Finset.sum_mul]
  change (∑ i, (factors c).graphClass (fun w ↦ coeffAt ⟨β,hb⟩ (project D E (h i) * w))
    0 (Z 0 _) (inputs i (fun v ↦ P *ᵥ a v))) * z = _
  rw [frame.surface_node_contraction c β hb 0 (Z 0 _) a]
  simp only [Finset.sum_mul, smul_mul_assoc]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
