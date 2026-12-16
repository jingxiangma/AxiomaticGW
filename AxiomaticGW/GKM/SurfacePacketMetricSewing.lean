/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeBasisTransport
public import AxiomaticGW.GKM.GiventalNovikovNodeTensor
public import AxiomaticGW.GKM.GiventalNovikovMetricConvolution
public import AxiomaticGW.GKM.GiventalSurfaceInverseMetric
public import AxiomaticGW.GKM.SurfacePacketEllipticHandleSewing

/-! # Handle sewing in the submitted surface basis

The inverse surface metric contracts the two ordinary basis insertions on the
normalization. Extracting one curve coefficient gives a sum over the effective
splittings between the metric and the lower-genus packet. This implements the
original surface-coordinate sewing operation even for a moving frame.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovGraphAction GiventalNovikovJet GiventalNovikovEdge GiventalGraphNode
open GiventalEllipticDivisorShapes GiventalEllipticSelfPullback GiventalGraphAction
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {S : Type} [Fintype S] {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    {l : ℕ}
local instance surfaceNodeRatAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

omit [DecidableEq B] [Algebra ℚ K] [Fintype ι] in
private theorem mapSingle (j : ι) :
    (fun k ↦ project D E ((Pi.single j 1 : ι → NovikovSeries D K) k)) = Pi.single j 1 := by
  funext k
  by_cases eq : k = j <;> simp only [Pi.single_apply, eq, ↓reduceIte, map_zero, map_one]

omit [DecidableEq B] [Algebra ℚ K] in
private theorem mapColumn (j : ι) :
    ((P.map (project D E)) *ᵥ Pi.single j 1) =
      fun k ↦ project D E ((P *ᵥ Pi.single j 1) k) := by
  funext k
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.map_apply]

omit [DecidableEq B] [Algebra ℚ K] [Fintype S] in
private theorem mapNodes (a : S → ι → NovikovSeries D K) (j k : ι) :
    nodeInputs (fun s ↦ P *ᵥ a s) (P *ᵥ Pi.single j 1) (P *ᵥ Pi.single k 1) =
      (fun s ↦ P *ᵥ nodeInputs a (Pi.single j 1) (Pi.single k 1) s) := by
  funext v
  rcases v with _ | (_ | v) <;> rfl

/-- For each graph orbit, the diagonal contraction equals the two ordered
surface-basis insertions weighted by the full inverse surface metric. -/
theorem node_basis_weight (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (x : TautologicalStratum l (Option (Option S))) (a : S → ι → NovikovSeries D K) :
    (∑ i, project D E (h i) * (factors c).stratumCoefficient x
      (GiventalEllipticHandleContraction.inputs i (fun s ↦ P *ᵥ a s))) =
      ∑ j, ∑ k, frame.surfaceInverseMetric c j k *
        (factors c).stratumCoefficient x (fun s ↦
          P *ᵥ nodeInputs a (Pi.single j 1) (Pi.single k 1) s) := by
  let old := fun s ↦ P *ᵥ a s
  let tensor := GiventalNovikovNodeTensor.nodeTensor c x old
  have singles (i : ι) : tensor (Pi.single i 1) (Pi.single i 1) =
      (factors c).stratumCoefficient x (GiventalEllipticHandleContraction.inputs i old) := by
    simpa only [mapSingle] using GiventalNovikovNodeTensor.nodeTensor_project c x old
      (Pi.single i 1) (Pi.single i 1)
  have columns (j k : ι) : tensor (P.map (project D E) *ᵥ Pi.single j 1)
      (P.map (project D E) *ᵥ Pi.single k 1) = (factors c).stratumCoefficient x
        (fun s ↦ P *ᵥ nodeInputs a (Pi.single j 1) (Pi.single k 1) s) := by
    rw [mapColumn, mapColumn, GiventalNovikovNodeTensor.nodeTensor_project, mapNodes]
  simpa only [singles, columns, surfaceInverseMetric] using
    GiventalNodeBasisTransport.contract (P.map (project D E))
    (Q.map (project D E)) (inverse_of_coeffs frame.forwardInverse)
      (fun i ↦ project D E (h i)) tensor

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
