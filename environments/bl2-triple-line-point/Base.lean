import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleExceptionalSingletons
import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineOneMarking
import AxiomaticGW.Surfaces.Fixtures.BlowupTwoHigherMarked
import AxiomaticGW.Surfaces.Fixtures.BlowupTwoMixedExceptionalOneMarkingAncestors
import AxiomaticGW.Surfaces.Fixtures.BlowupTwoRulingOneMarking
import AxiomaticGW.Surfaces.Fixtures.CertifiedComponentLayers
import AxiomaticGW.Surfaces.GenusTwoPairTerms

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

abbrev X := SurfaceTarget.blowupTwo
abbrev base := SurfaceGenusTwoBlowupLowPsi.ancestorValueWith terminals

/-- Entries 0–49 have energy at most two. Each block is ordered 1, H, E₁, E₂, pt. -/
def key (i : Fin 175) : SurfaceAncestorKey X :=
  (#[oneMarkingKey (X := X) ![0, 0, 0] (.unit) 2,
    oneMarkingKey (X := X) ![0, 0, 0] (.hyperplane) 1,
    oneMarkingKey (X := X) ![0, 0, 0] (.exceptional 0) 1,
    oneMarkingKey (X := X) ![0, 0, 0] (.exceptional 1) 1,
    oneMarkingKey (X := X) ![0, 0, 0] (.point) 0,
    oneMarkingKey (X := X) ![0, 0, 1] (.unit) 3,
    oneMarkingKey (X := X) ![0, 0, 1] (.hyperplane) 2,
    oneMarkingKey (X := X) ![0, 0, 1] (.exceptional 0) 2,
    oneMarkingKey (X := X) ![0, 0, 1] (.exceptional 1) 2,
    oneMarkingKey (X := X) ![0, 0, 1] (.point) 1,
    oneMarkingKey (X := X) ![0, 1, 0] (.unit) 3,
    oneMarkingKey (X := X) ![0, 1, 0] (.hyperplane) 2,
    oneMarkingKey (X := X) ![0, 1, 0] (.exceptional 0) 2,
    oneMarkingKey (X := X) ![0, 1, 0] (.exceptional 1) 2,
    oneMarkingKey (X := X) ![0, 1, 0] (.point) 1,
    oneMarkingKey (X := X) ![1, 0, 0] (.unit) 3,
    oneMarkingKey (X := X) ![1, 0, 0] (.hyperplane) 2,
    oneMarkingKey (X := X) ![1, 0, 0] (.exceptional 0) 2,
    oneMarkingKey (X := X) ![1, 0, 0] (.exceptional 1) 2,
    oneMarkingKey (X := X) ![1, 0, 0] (.point) 1,
    oneMarkingKey (X := X) ![0, 0, 2] (.unit) 4,
    oneMarkingKey (X := X) ![0, 0, 2] (.hyperplane) 3,
    oneMarkingKey (X := X) ![0, 0, 2] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![0, 0, 2] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![0, 0, 2] (.point) 2,
    oneMarkingKey (X := X) ![0, 1, 1] (.unit) 4,
    oneMarkingKey (X := X) ![0, 1, 1] (.hyperplane) 3,
    oneMarkingKey (X := X) ![0, 1, 1] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![0, 1, 1] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![0, 1, 1] (.point) 2,
    oneMarkingKey (X := X) ![0, 2, 0] (.unit) 4,
    oneMarkingKey (X := X) ![0, 2, 0] (.hyperplane) 3,
    oneMarkingKey (X := X) ![0, 2, 0] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![0, 2, 0] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![0, 2, 0] (.point) 2,
    oneMarkingKey (X := X) ![1, 0, 1] (.unit) 4,
    oneMarkingKey (X := X) ![1, 0, 1] (.hyperplane) 3,
    oneMarkingKey (X := X) ![1, 0, 1] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![1, 0, 1] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![1, 0, 1] (.point) 2,
    oneMarkingKey (X := X) ![1, 1, 0] (.unit) 4,
    oneMarkingKey (X := X) ![1, 1, 0] (.hyperplane) 3,
    oneMarkingKey (X := X) ![1, 1, 0] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![1, 1, 0] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![1, 1, 0] (.point) 2,
    oneMarkingKey (X := X) ![2, 0, 0] (.unit) 4,
    oneMarkingKey (X := X) ![2, 0, 0] (.hyperplane) 3,
    oneMarkingKey (X := X) ![2, 0, 0] (.exceptional 0) 3,
    oneMarkingKey (X := X) ![2, 0, 0] (.exceptional 1) 3,
    oneMarkingKey (X := X) ![2, 0, 0] (.point) 2,
    oneMarkingKey (X := X) ![0, 0, 3] (.unit) 5,
    oneMarkingKey (X := X) ![0, 0, 3] (.hyperplane) 4,
    oneMarkingKey (X := X) ![0, 0, 3] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![0, 0, 3] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![0, 0, 3] (.point) 3,
    oneMarkingKey (X := X) ![0, 1, 2] (.unit) 5,
    oneMarkingKey (X := X) ![0, 1, 2] (.hyperplane) 4,
    oneMarkingKey (X := X) ![0, 1, 2] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![0, 1, 2] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![0, 1, 2] (.point) 3,
    oneMarkingKey (X := X) ![0, 2, 1] (.unit) 5,
    oneMarkingKey (X := X) ![0, 2, 1] (.hyperplane) 4,
    oneMarkingKey (X := X) ![0, 2, 1] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![0, 2, 1] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![0, 2, 1] (.point) 3,
    oneMarkingKey (X := X) ![0, 3, 0] (.unit) 5,
    oneMarkingKey (X := X) ![0, 3, 0] (.hyperplane) 4,
    oneMarkingKey (X := X) ![0, 3, 0] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![0, 3, 0] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![0, 3, 0] (.point) 3,
    oneMarkingKey (X := X) ![1, 0, 2] (.unit) 5,
    oneMarkingKey (X := X) ![1, 0, 2] (.hyperplane) 4,
    oneMarkingKey (X := X) ![1, 0, 2] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![1, 0, 2] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![1, 0, 2] (.point) 3,
    oneMarkingKey (X := X) ![1, 1, 1] (.unit) 5,
    oneMarkingKey (X := X) ![1, 1, 1] (.hyperplane) 4,
    oneMarkingKey (X := X) ![1, 1, 1] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![1, 1, 1] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![1, 1, 1] (.point) 3,
    oneMarkingKey (X := X) ![1, 2, 0] (.unit) 5,
    oneMarkingKey (X := X) ![1, 2, 0] (.hyperplane) 4,
    oneMarkingKey (X := X) ![1, 2, 0] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![1, 2, 0] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![1, 2, 0] (.point) 3,
    oneMarkingKey (X := X) ![2, 0, 1] (.unit) 5,
    oneMarkingKey (X := X) ![2, 0, 1] (.hyperplane) 4,
    oneMarkingKey (X := X) ![2, 0, 1] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![2, 0, 1] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![2, 0, 1] (.point) 3,
    oneMarkingKey (X := X) ![2, 1, 0] (.unit) 5,
    oneMarkingKey (X := X) ![2, 1, 0] (.hyperplane) 4,
    oneMarkingKey (X := X) ![2, 1, 0] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![2, 1, 0] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![2, 1, 0] (.point) 3,
    oneMarkingKey (X := X) ![3, 0, 0] (.unit) 5,
    oneMarkingKey (X := X) ![3, 0, 0] (.hyperplane) 4,
    oneMarkingKey (X := X) ![3, 0, 0] (.exceptional 0) 4,
    oneMarkingKey (X := X) ![3, 0, 0] (.exceptional 1) 4,
    oneMarkingKey (X := X) ![3, 0, 0] (.point) 3,
    oneMarkingKey (X := X) ![0, 0, 4] (.unit) 6,
    oneMarkingKey (X := X) ![0, 0, 4] (.hyperplane) 5,
    oneMarkingKey (X := X) ![0, 0, 4] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![0, 0, 4] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![0, 0, 4] (.point) 4,
    oneMarkingKey (X := X) ![0, 1, 3] (.unit) 6,
    oneMarkingKey (X := X) ![0, 1, 3] (.hyperplane) 5,
    oneMarkingKey (X := X) ![0, 1, 3] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![0, 1, 3] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![0, 1, 3] (.point) 4,
    oneMarkingKey (X := X) ![0, 2, 2] (.unit) 6,
    oneMarkingKey (X := X) ![0, 2, 2] (.hyperplane) 5,
    oneMarkingKey (X := X) ![0, 2, 2] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![0, 2, 2] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![0, 2, 2] (.point) 4,
    oneMarkingKey (X := X) ![0, 3, 1] (.unit) 6,
    oneMarkingKey (X := X) ![0, 3, 1] (.hyperplane) 5,
    oneMarkingKey (X := X) ![0, 3, 1] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![0, 3, 1] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![0, 3, 1] (.point) 4,
    oneMarkingKey (X := X) ![0, 4, 0] (.unit) 6,
    oneMarkingKey (X := X) ![0, 4, 0] (.hyperplane) 5,
    oneMarkingKey (X := X) ![0, 4, 0] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![0, 4, 0] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![0, 4, 0] (.point) 4,
    oneMarkingKey (X := X) ![1, 0, 3] (.unit) 6,
    oneMarkingKey (X := X) ![1, 0, 3] (.hyperplane) 5,
    oneMarkingKey (X := X) ![1, 0, 3] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![1, 0, 3] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![1, 0, 3] (.point) 4,
    oneMarkingKey (X := X) ![1, 1, 2] (.unit) 6,
    oneMarkingKey (X := X) ![1, 1, 2] (.hyperplane) 5,
    oneMarkingKey (X := X) ![1, 1, 2] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![1, 1, 2] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![1, 1, 2] (.point) 4,
    oneMarkingKey (X := X) ![1, 2, 1] (.unit) 6,
    oneMarkingKey (X := X) ![1, 2, 1] (.hyperplane) 5,
    oneMarkingKey (X := X) ![1, 2, 1] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![1, 2, 1] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![1, 2, 1] (.point) 4,
    oneMarkingKey (X := X) ![1, 3, 0] (.unit) 6,
    oneMarkingKey (X := X) ![1, 3, 0] (.hyperplane) 5,
    oneMarkingKey (X := X) ![1, 3, 0] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![1, 3, 0] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![1, 3, 0] (.point) 4,
    oneMarkingKey (X := X) ![2, 0, 2] (.unit) 6,
    oneMarkingKey (X := X) ![2, 0, 2] (.hyperplane) 5,
    oneMarkingKey (X := X) ![2, 0, 2] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![2, 0, 2] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![2, 0, 2] (.point) 4,
    oneMarkingKey (X := X) ![2, 1, 1] (.unit) 6,
    oneMarkingKey (X := X) ![2, 1, 1] (.hyperplane) 5,
    oneMarkingKey (X := X) ![2, 1, 1] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![2, 1, 1] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![2, 1, 1] (.point) 4,
    oneMarkingKey (X := X) ![2, 2, 0] (.unit) 6,
    oneMarkingKey (X := X) ![2, 2, 0] (.hyperplane) 5,
    oneMarkingKey (X := X) ![2, 2, 0] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![2, 2, 0] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![2, 2, 0] (.point) 4,
    oneMarkingKey (X := X) ![3, 0, 1] (.unit) 6,
    oneMarkingKey (X := X) ![3, 0, 1] (.hyperplane) 5,
    oneMarkingKey (X := X) ![3, 0, 1] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![3, 0, 1] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![3, 0, 1] (.point) 4,
    oneMarkingKey (X := X) ![3, 1, 0] (.unit) 6,
    oneMarkingKey (X := X) ![3, 1, 0] (.hyperplane) 5,
    oneMarkingKey (X := X) ![3, 1, 0] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![3, 1, 0] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![3, 1, 0] (.point) 4,
    oneMarkingKey (X := X) ![4, 0, 0] (.unit) 6,
    oneMarkingKey (X := X) ![4, 0, 0] (.hyperplane) 5,
    oneMarkingKey (X := X) ![4, 0, 0] (.exceptional 0) 5,
    oneMarkingKey (X := X) ![4, 0, 0] (.exceptional 1) 5,
    oneMarkingKey (X := X) ![4, 0, 0] (.point) 4] : Array (SurfaceAncestorKey X))[i.val]'i.isLt

def window : Finset X.Curve := {![0, 0, 1],
    ![0, 0, 2],
    ![0, 0, 3]}

/-- Graph terms before multiplication by their raw pushforward weights. -/
def graph (b : X.Curve) (a : SurfaceBasisLabel X) (k : ℕ) (j : Fin 10) : ℚ :=
  (boundaryTerm j).1.surfaceDecoratedEval X
    ((CertifiedComponents.bounded X).vertex (fun _ ↦ 0))
    (boundaryTerm j).2 b (fun _ ↦ k) (fun _ ↦ a)

structure Block where
  beta : X.Curve
  size : ℕ
  request : Fin size → SurfaceQuery X
  answer : Fin size → ℚ
  fixed : ∀ j, (request j).beta = beta
  inj : Function.Injective request
  fresh : ∀ j, request j ∈ SingletonTransfer.additional X
  accepted : ∀ j, CheckedDescendant 0 (request j) (answer j)

theorem leading (b : X.Curve) (a : SurfaceBasisLabel X) (k : ℕ) :
    ancestorValueWith terminals (oneMarkingKey b a (k + 2)) =
      ∑ j, boundary (boundaryIndex j) * graph b a k j := by
  have hv : (CertifiedComponents.bounded X).vertex (fun _ ↦ 0) = constantVertex X := by
    rw [CertifiedComponents.vertex_eq, component_eq, SurfaceGenusTwoPositiveDivisorPairs.vertex_eq]
    funext g S inst h gamma e l
    exact eval_zero_vertexTerms X g S h gamma e l
  rw [ancestorValueWith, ancestorValue_oneMarking_square, oneMarkingSquareValue, ← hv]
  rfl

end AxiomaticGW.BlowupTwoHigherNumbers
