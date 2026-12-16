/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.SurfaceFlatMetric

/-! # Nonseparating sewing of the flat class-valued packet

Matching the surface metric with the constant Gram matrix identifies the
two normalized flag insertions with the Casimir of the state pairing.
The elliptic handle identity then has precisely the contraction and
pullback targets of the nonseparating curve-class CohFT axiom.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix EquivariantCoefficients GiventalGraphNode
open GiventalNovikovGraphAction GiventalNovikovJet GiventalNovikovEdge
open GiventalEllipticDivisorShapes GiventalEllipticSelfPullback GiventalEllipticHandleContraction

variable {B ι S : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] [Fintype S] {D : EffectiveCurveMonoid B} {E m : ℕ}
    {g h u : ι → NovikovSeries D Coefficient}
    {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (frame : Certified D E g P Q η u)

/-- Rational graph weights act as constant series on the handle packet. -/
local instance surfaceFlatHandleRat : Algebra ℚ (Coefficients D Coefficient E) :=
  rationalAlgebra D Coefficient E

omit [DecidableEq B] [Fintype ι] [Fintype S] in
private theorem lift_node (D : EffectiveCurveMonoid B) (a : S → ι → Coefficient) (j k : ι) :
    (fun s i ↦ NovikovSeries.C D (nodeInputs a (Pi.single j 1) (Pi.single k 1) s i)) =
      nodeInputs (fun t i ↦ NovikovSeries.C D (a t i)) (Pi.single j 1) (Pi.single k 1) := by
  funext s i
  rcases s with _ | (_ | s) <;>
    simp only [nodeInputs, Pi.single_apply, apply_ite (NovikovSeries.C D), map_one, map_zero]

/-- At any genus and jet order the actual Casimir contraction of the flat
tensor is the sum in moving idempotent coordinates, with each inverse
norm multiplied before extracting the specified curve coefficient. -/
theorem flatTensor_selfContract (J : GiventalNovikovJet.Certified D E m g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D)) (β : B) (hb : β ∈ D.bounded E)
    (l : ℕ) (Z : StrataRealization C l (Option (Option S))) (a : S → ι → Coefficient) :
    π.selfContractTarget ((frame.flatTensor J β hb l Z).domDomCongr (doubleOptionEquiv S)) a =
      ∑ i, (factors J).graphClass (fun w ↦ coeffAt ⟨β, hb⟩ (project D E (h i) * w)) l Z
        (inputs i (fun s ↦ P *ᵥ fun k ↦ NovikovSeries.C D (a s k))) := by
  rw [π.selfContractTarget_nodeInputs _ _ (π.gram_mul_inv (Pi.basisFun Coefficient ι)),
    frame.surface_node_contraction_flat J _ hη β hb l Z
      (fun s i ↦ NovikovSeries.C D (a s i))]
  simp only [Pi.basisFun_apply, flatTensor_apply, lift_node]

section
variable [DecidableEq S] (J : GiventalNovikovJet.Certified D E 1 g h R T)
    (J' : GiventalNovikovJet.Certified D E m g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D)) (β : B) (hb : β ∈ D.bounded E)
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (s : StableArity 1 S) (geom : HandleDivisorRealization U F N ψ Z s)
    (n : ℕ) (e : Old n ≃ S) (cutGeom : GiventalEllipticHandleLower.Geometry U F N ψ Z s n e)

include hη geom cutGeom

/-- The first-order elliptic packet satisfies the nonseparating gluing
identity as an equality of multilinear cohomology-valued tensors. -/
theorem flatTensor_nonseparating :
    π.selfContractTarget ((frame.flatTensor J β hb 0 (Z 0 (Option (Option S)))).domDomCongr
      (doubleOptionEquiv S)) =
      (C.nonseparating 0 S s).toLinearMap.compMultilinearMap
        (frame.flatTensor J β hb 1 (Z 1 S)) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_selfContract J π hη, LinearMap.compMultilinearMap_apply,
    flatTensor_apply]
  exact (frame.surface_elliptic_handle_sewing J β hb U F N ψ Z s geom n e cutGeom
    (fun t i ↦ NovikovSeries.C D (a t i))).symm

/-- For any positive jet order, the original tensor obeys the same identity
after multiplication by a homogeneous test leaving at most one codimension
on the normalization. -/
theorem flatTensor_nonseparating_test (hm : 1 ≤ m)
    (a : S → ι → Coefficient) (q : ℕ) (z : C.H 0 (Option (Option S)))
    (hz : z ∈ (C.H 0 (Option (Option S))).degree q)
    (hd : StableArity.dimension 0 (Option (Option S)) ≤ q + 1) :
    π.selfContractTarget ((frame.flatTensor J' β hb 0 (Z 0 (Option (Option S)))).domDomCongr
      (doubleOptionEquiv S)) a * z =
      C.nonseparating 0 S s (frame.flatTensor J' β hb 1 (Z 1 S) a) * z := by
  rw [frame.flatTensor_selfContract J' π hη, Finset.sum_mul, flatTensor_apply]
  exact (GiventalEllipticHandleSewing.sewing_test J' hm
    (coeffAtLinear (K := Coefficient) (D := D) (E := E) ⟨β, hb⟩).toAddMonoidHom
    U F N ψ Z s geom n e cutGeom (fun t ↦ P *ᵥ fun i ↦ NovikovSeries.C D (a t i))
    q z hz hd).symm

/-- With at most two old markings the rational normalization has dimension
at most one. The unit test thus gives the full class identity at every
positive jet order, including the order-two elliptic packet. -/
theorem flatTensor_nonseparating_of_card_le_two (hm : 1 ≤ m) (hs : Fintype.card S ≤ 2) :
    π.selfContractTarget ((frame.flatTensor J' β hb 0 (Z 0 (Option (Option S)))).domDomCongr
      (doubleOptionEquiv S)) =
      (C.nonseparating 0 S s).toLinearMap.compMultilinearMap
        (frame.flatTensor J' β hb 1 (Z 1 S)) := by
  apply MultilinearMap.ext
  intro a
  have hd : StableArity.dimension 0 (Option (Option S)) ≤ 0 + 1 := by
    simp only [StableArity.dimension, Fintype.card_option]
    omega
  have h := frame.flatTensor_nonseparating_test J' π hη β hb U F N ψ Z s geom n e cutGeom
    hm a 0 1 SetLike.GradedOne.one_mem hd
  rw [mul_one, mul_one] at h
  exact h

end

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
