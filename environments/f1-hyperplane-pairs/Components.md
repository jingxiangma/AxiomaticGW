# Lower-genus inputs for the hyperplane pairs on the first blowup

This archive contains the exact Lean modules in dependency order for the
seven ordered requests on 3E and 4E. Run `python3 -BS scripts/replay_blowup_phase2.py hyperplane`
with the project imports built. The replay compiles each block separately.

There are 315 distinct components. A batch proves its values by the scalar
recurrence against earlier cotangent degrees. Each layer checks the curve,
total cotangent degree and lookup bucket. A lookup compares the entire key.
Queries outside the layer use the earlier certified evaluator. The final
evaluator is used in each of the four signed squares.

## components.X1K33eaebf39b58Base

```lean
import AxiomaticGW.Surfaces.Fixtures.ComponentVirtualDimension

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

abbrev X := SurfaceTarget.hirzebruchOne

def vertexKey (g : ℕ) (b : X.Curve) (marks : List (SurfaceInsertion X))
    (hs : 3 ≤ 2 * g + marks.length := by decide) : SurfaceAncestorKey X :=
  ⟨g, b, marks, by simpa only [Multiset.coe_card] using hs⟩

def initial : CertifiedComponents X :=
  (CertifiedComponents.bounded X).withVirtualDimension


end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D1C0B0

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 1, 0, 1, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B0
```

## components.X1K33eaebf39b58D1C0B1

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, -1, 0, 0, 0, -1/8, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B1
```

## components.X1K33eaebf39b58D1C0B2

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 3) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 1⟩],
    vertexKey 1 ![0, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 3) : ℚ :=
  (#[-1/24, 1/6, -1/8] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 3) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 3) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C0B2
```

## components.X1K33eaebf39b58Layer1C0

```lean
import components.X1K33eaebf39b58D1C0B0
import components.X1K33eaebf39b58D1C0B1
import components.X1K33eaebf39b58D1C0B2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item1C0 (j : Fin 19) : Entry X :=
  (#[D1C0B0.row 0,
    D1C0B0.row 1,
    D1C0B0.row 2,
    D1C0B0.row 3,
    D1C0B0.row 4,
    D1C0B0.row 5,
    D1C0B0.row 6,
    D1C0B0.row 7,
    D1C0B1.row 0,
    D1C0B1.row 1,
    D1C0B1.row 2,
    D1C0B1.row 3,
    D1C0B1.row 4,
    D1C0B1.row 5,
    D1C0B1.row 6,
    D1C0B1.row 7,
    D1C0B2.row 0,
    D1C0B2.row 1,
    D1C0B2.row 2] : Array (Entry X))[j.val]'j.isLt

def positions1C0 (s : ℕ) : List (Fin 19) :=
  let groups : Array (List (Fin 19)) := #[[],
    [8, 12],
    [],
    [14],
    [10],
    [4],
    [],
    [],
    [],
    [],
    [1],
    [],
    [],
    [],
    [],
    [],
    [3],
    [15],
    [],
    [6],
    [],
    [7],
    [2],
    [13],
    [],
    [17],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [0],
    [11],
    [9],
    [18],
    [16],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [5]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed1C0 : ∀ j : Fin 19,
    (item1C0 j).key.beta = (![0, 0] : X.Curve) ∧ (item1C0 j).key.totalPsi = 1 ∧ j ∈ positions1C0 (slot (item1C0 j).key) := by
  decide +kernel

def stage1C0 : CertifiedComponents X :=
  (initial.layer 1 fun s ↦ (positions1C0 s).map item1C0).withVirtualDimension

theorem correct1C0 (q : SurfaceAncestorKey X) :
    stage1C0.value q = pointCoordinateComponent X q := stage1C0.sound q

#print axioms indexed1C0
#print axioms correct1C0

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D1C1B0

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B0
```

## components.X1K33eaebf39b58D1C1B1

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B1
```

## components.X1K33eaebf39b58D1C1B2

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, -1, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B2
```

## components.X1K33eaebf39b58D1C1B3

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B3
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B3
```

## components.X1K33eaebf39b58D1C1B4

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B4
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 6) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![1, 0] [⟨.hyperplane, 1⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![1, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![1, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 6) : ℚ :=
  (#[0, 0, 0, 1/12, -1/12, 1/24] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 6) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 6) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C1B4
```

## components.X1K33eaebf39b58Layer1C1

```lean
import components.X1K33eaebf39b58D1C1B0
import components.X1K33eaebf39b58D1C1B1
import components.X1K33eaebf39b58D1C1B2
import components.X1K33eaebf39b58D1C1B3
import components.X1K33eaebf39b58D1C1B4

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item1C1 (j : Fin 38) : Entry X :=
  (#[D1C1B0.row 0,
    D1C1B0.row 1,
    D1C1B0.row 2,
    D1C1B0.row 3,
    D1C1B0.row 4,
    D1C1B0.row 5,
    D1C1B0.row 6,
    D1C1B0.row 7,
    D1C1B1.row 0,
    D1C1B1.row 1,
    D1C1B1.row 2,
    D1C1B1.row 3,
    D1C1B1.row 4,
    D1C1B1.row 5,
    D1C1B1.row 6,
    D1C1B1.row 7,
    D1C1B2.row 0,
    D1C1B2.row 1,
    D1C1B2.row 2,
    D1C1B2.row 3,
    D1C1B2.row 4,
    D1C1B2.row 5,
    D1C1B2.row 6,
    D1C1B2.row 7,
    D1C1B3.row 0,
    D1C1B3.row 1,
    D1C1B3.row 2,
    D1C1B3.row 3,
    D1C1B3.row 4,
    D1C1B3.row 5,
    D1C1B3.row 6,
    D1C1B3.row 7,
    D1C1B4.row 0,
    D1C1B4.row 1,
    D1C1B4.row 2,
    D1C1B4.row 3,
    D1C1B4.row 4,
    D1C1B4.row 5] : Array (Entry X))[j.val]'j.isLt

def positions1C1 (s : ℕ) : List (Fin 38) :=
  let groups : Array (List (Fin 38)) := #[[25],
    [15],
    [2],
    [28],
    [4],
    [],
    [6, 37],
    [],
    [23],
    [],
    [10],
    [],
    [12],
    [0, 35],
    [26],
    [18],
    [],
    [19, 31],
    [7],
    [33],
    [24],
    [],
    [],
    [],
    [],
    [],
    [5, 13],
    [],
    [16, 27],
    [3],
    [29],
    [21, 22],
    [11],
    [36],
    [],
    [],
    [],
    [1],
    [],
    [32],
    [8],
    [],
    [17],
    [9],
    [20, 30],
    [],
    [14, 34]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed1C1 : ∀ j : Fin 38,
    (item1C1 j).key.beta = (![1, 0] : X.Curve) ∧ (item1C1 j).key.totalPsi = 1 ∧ j ∈ positions1C1 (slot (item1C1 j).key) := by
  decide +kernel

def stage1C1 : CertifiedComponents X :=
  (initial.layer 1 fun s ↦ (positions1C1 s).map item1C1).withVirtualDimension

theorem correct1C1 (q : SurfaceAncestorKey X) :
    stage1C1.value q = pointCoordinateComponent X q := stage1C1.sound q

#print axioms indexed1C1
#print axioms correct1C1

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D1C2B0

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B0
```

## components.X1K33eaebf39b58D1C2B1

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B1
```

## components.X1K33eaebf39b58D1C2B2

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B2
```

## components.X1K33eaebf39b58D1C2B3

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B3
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B3
```

## components.X1K33eaebf39b58D1C2B4

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B4
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, -1, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B4
```

## components.X1K33eaebf39b58D1C2B5

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B5
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 7) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 1 ![2, 0] [⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![2, 0] [⟨.exceptional 0, 1⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 7) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 7) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 7) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C2B5
```

## components.X1K33eaebf39b58Layer1C2

```lean
import components.X1K33eaebf39b58D1C2B0
import components.X1K33eaebf39b58D1C2B1
import components.X1K33eaebf39b58D1C2B2
import components.X1K33eaebf39b58D1C2B3
import components.X1K33eaebf39b58D1C2B4
import components.X1K33eaebf39b58D1C2B5

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item1C2 (j : Fin 47) : Entry X :=
  (#[D1C2B0.row 0,
    D1C2B0.row 1,
    D1C2B0.row 2,
    D1C2B0.row 3,
    D1C2B0.row 4,
    D1C2B0.row 5,
    D1C2B0.row 6,
    D1C2B0.row 7,
    D1C2B1.row 0,
    D1C2B1.row 1,
    D1C2B1.row 2,
    D1C2B1.row 3,
    D1C2B1.row 4,
    D1C2B1.row 5,
    D1C2B1.row 6,
    D1C2B1.row 7,
    D1C2B2.row 0,
    D1C2B2.row 1,
    D1C2B2.row 2,
    D1C2B2.row 3,
    D1C2B2.row 4,
    D1C2B2.row 5,
    D1C2B2.row 6,
    D1C2B2.row 7,
    D1C2B3.row 0,
    D1C2B3.row 1,
    D1C2B3.row 2,
    D1C2B3.row 3,
    D1C2B3.row 4,
    D1C2B3.row 5,
    D1C2B3.row 6,
    D1C2B3.row 7,
    D1C2B4.row 0,
    D1C2B4.row 1,
    D1C2B4.row 2,
    D1C2B4.row 3,
    D1C2B4.row 4,
    D1C2B4.row 5,
    D1C2B4.row 6,
    D1C2B4.row 7,
    D1C2B5.row 0,
    D1C2B5.row 1,
    D1C2B5.row 2,
    D1C2B5.row 3,
    D1C2B5.row 4,
    D1C2B5.row 5,
    D1C2B5.row 6] : Array (Entry X))[j.val]'j.isLt

def positions1C2 (s : ℕ) : List (Fin 47) :=
  let groups : Array (List (Fin 47)) := #[[12, 38],
    [],
    [15, 40],
    [],
    [42],
    [35],
    [8, 22],
    [],
    [25],
    [6],
    [],
    [1, 31, 36],
    [20],
    [32],
    [16],
    [],
    [44],
    [4],
    [45],
    [],
    [13],
    [],
    [14, 26],
    [2, 18],
    [29, 41],
    [11],
    [23],
    [34, 39],
    [24],
    [5],
    [],
    [7],
    [],
    [9],
    [0],
    [37],
    [17, 43],
    [19],
    [30, 46],
    [21],
    [3, 33],
    [],
    [27],
    [],
    [28],
    [10],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed1C2 : ∀ j : Fin 47,
    (item1C2 j).key.beta = (![2, 0] : X.Curve) ∧ (item1C2 j).key.totalPsi = 1 ∧ j ∈ positions1C2 (slot (item1C2 j).key) := by
  decide +kernel

def stage1C2 : CertifiedComponents X :=
  (initial.layer 1 fun s ↦ (positions1C2 s).map item1C2).withVirtualDimension

theorem correct1C2 (q : SurfaceAncestorKey X) :
    stage1C2.value q = pointCoordinateComponent X q := stage1C2.sound q

#print axioms indexed1C2
#print axioms correct1C2

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D1C3B0

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B0
```

## components.X1K33eaebf39b58D1C3B1

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B1
```

## components.X1K33eaebf39b58D1C3B2

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B2
```

## components.X1K33eaebf39b58D1C3B3

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B3
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B3
```

## components.X1K33eaebf39b58D1C3B4

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B4
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 1) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![3, 0] [⟨.point, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 1) : ℚ :=
  (#[0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 1) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j
  decide +kernel

def row (j : Fin 1) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C3B4
```

## components.X1K33eaebf39b58Layer1C3

```lean
import components.X1K33eaebf39b58D1C3B0
import components.X1K33eaebf39b58D1C3B1
import components.X1K33eaebf39b58D1C3B2
import components.X1K33eaebf39b58D1C3B3
import components.X1K33eaebf39b58D1C3B4

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item1C3 (j : Fin 33) : Entry X :=
  (#[D1C3B0.row 0,
    D1C3B0.row 1,
    D1C3B0.row 2,
    D1C3B0.row 3,
    D1C3B0.row 4,
    D1C3B0.row 5,
    D1C3B0.row 6,
    D1C3B0.row 7,
    D1C3B1.row 0,
    D1C3B1.row 1,
    D1C3B1.row 2,
    D1C3B1.row 3,
    D1C3B1.row 4,
    D1C3B1.row 5,
    D1C3B1.row 6,
    D1C3B1.row 7,
    D1C3B2.row 0,
    D1C3B2.row 1,
    D1C3B2.row 2,
    D1C3B2.row 3,
    D1C3B2.row 4,
    D1C3B2.row 5,
    D1C3B2.row 6,
    D1C3B2.row 7,
    D1C3B3.row 0,
    D1C3B3.row 1,
    D1C3B3.row 2,
    D1C3B3.row 3,
    D1C3B3.row 4,
    D1C3B3.row 5,
    D1C3B3.row 6,
    D1C3B3.row 7,
    D1C3B4.row 0] : Array (Entry X))[j.val]'j.isLt

def positions1C3 (s : ℕ) : List (Fin 33) :=
  let groups : Array (List (Fin 33)) := #[[19],
    [],
    [20],
    [2],
    [],
    [4, 17],
    [],
    [6],
    [],
    [11, 31],
    [28],
    [13],
    [],
    [15],
    [0],
    [],
    [25],
    [],
    [26],
    [7],
    [9],
    [23, 32],
    [],
    [],
    [],
    [16],
    [],
    [5, 18],
    [],
    [21],
    [3],
    [],
    [29, 30],
    [14],
    [],
    [],
    [12],
    [],
    [1],
    [],
    [],
    [8, 22],
    [],
    [24],
    [10],
    [27],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed1C3 : ∀ j : Fin 33,
    (item1C3 j).key.beta = (![3, 0] : X.Curve) ∧ (item1C3 j).key.totalPsi = 1 ∧ j ∈ positions1C3 (slot (item1C3 j).key) := by
  decide +kernel

def stage1C3 : CertifiedComponents X :=
  (initial.layer 1 fun s ↦ (positions1C3 s).map item1C3).withVirtualDimension

theorem correct1C3 (q : SurfaceAncestorKey X) :
    stage1C3.value q = pointCoordinateComponent X q := stage1C3.sound q

#print axioms indexed1C3
#print axioms correct1C3

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D1C4B0

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C4B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C4B0
```

## components.X1K33eaebf39b58D1C4B1

```lean
import components.X1K33eaebf39b58Base

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C4B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 3) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 3) : ℚ :=
  (#[0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 3) :
    numbers j = stagedValue initial.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 3) : Entry X :=
  initial.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D1C4B1
```

## components.X1K33eaebf39b58Layer1C4

```lean
import components.X1K33eaebf39b58D1C4B0
import components.X1K33eaebf39b58D1C4B1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item1C4 (j : Fin 11) : Entry X :=
  (#[D1C4B0.row 0,
    D1C4B0.row 1,
    D1C4B0.row 2,
    D1C4B0.row 3,
    D1C4B0.row 4,
    D1C4B0.row 5,
    D1C4B0.row 6,
    D1C4B0.row 7,
    D1C4B1.row 0,
    D1C4B1.row 1,
    D1C4B1.row 2] : Array (Entry X))[j.val]'j.isLt

def positions1C4 (s : ℕ) : List (Fin 11) :=
  let groups : Array (List (Fin 11)) := #[[],
    [],
    [],
    [9],
    [],
    [],
    [],
    [5],
    [],
    [],
    [],
    [],
    [1],
    [],
    [],
    [10],
    [],
    [],
    [3],
    [],
    [],
    [7],
    [],
    [8],
    [],
    [],
    [],
    [],
    [],
    [],
    [4],
    [],
    [],
    [],
    [],
    [0],
    [],
    [],
    [],
    [],
    [],
    [2],
    [],
    [],
    [],
    [],
    [6]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed1C4 : ∀ j : Fin 11,
    (item1C4 j).key.beta = (![4, 0] : X.Curve) ∧ (item1C4 j).key.totalPsi = 1 ∧ j ∈ positions1C4 (slot (item1C4 j).key) := by
  decide +kernel

def stage1C4 : CertifiedComponents X :=
  (initial.layer 1 fun s ↦ (positions1C4 s).map item1C4).withVirtualDimension

theorem correct1C4 (q : SurfaceAncestorKey X) :
    stage1C4.value q = pointCoordinateComponent X q := stage1C4.sound q

#print axioms indexed1C4
#print axioms correct1C4

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58Degree1

```lean
import components.X1K33eaebf39b58Layer1C0
import components.X1K33eaebf39b58Layer1C1
import components.X1K33eaebf39b58Layer1C2
import components.X1K33eaebf39b58Layer1C3
import components.X1K33eaebf39b58Layer1C4

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def route1 (b : X.Curve) : CertifiedComponents X :=
  match b 0, b 1 with
  | 0, 0 => stage1C0
  | 1, 0 => stage1C1
  | 2, 0 => stage1C2
  | 3, 0 => stage1C3
  | 4, 0 => stage1C4
  | _, _ => initial

def stage1 : CertifiedComponents X where
  value q := (route1 q.beta).value q
  sound q := (route1 q.beta).sound q

theorem correct1 (q : SurfaceAncestorKey X) :
    stage1.value q = pointCoordinateComponent X q := stage1.sound q

#print axioms correct1

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D2C0B0

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C0B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 1) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![0, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 2⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 1) : ℚ :=
  (#[-1/8] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 1) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j
  decide +kernel

def row (j : Fin 1) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C0B0
```

## components.X1K33eaebf39b58Layer2C0

```lean
import components.X1K33eaebf39b58D2C0B0

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item2C0 (j : Fin 1) : Entry X :=
  (#[D2C0B0.row 0] : Array (Entry X))[j.val]'j.isLt

def positions2C0 (s : ℕ) : List (Fin 1) :=
  let groups : Array (List (Fin 1)) := #[[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [0],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed2C0 : ∀ j : Fin 1,
    (item2C0 j).key.beta = (![0, 0] : X.Curve) ∧ (item2C0 j).key.totalPsi = 2 ∧ j ∈ positions2C0 (slot (item2C0 j).key) := by
  decide +kernel

def stage2C0 : CertifiedComponents X :=
  (stage1.layer 2 fun s ↦ (positions2C0 s).map item2C0).withVirtualDimension

theorem correct2C0 (q : SurfaceAncestorKey X) :
    stage2C0.value q = pointCoordinateComponent X q := stage2C0.sound q

#print axioms indexed2C0
#print axioms correct2C0

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D2C1B0

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C1B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 0 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C1B0
```

## components.X1K33eaebf39b58D2C1B1

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C1B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 1) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![1, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 1) : ℚ :=
  (#[0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 1) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j
  decide +kernel

def row (j : Fin 1) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C1B1
```

## components.X1K33eaebf39b58Layer2C1

```lean
import components.X1K33eaebf39b58D2C1B0
import components.X1K33eaebf39b58D2C1B1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item2C1 (j : Fin 9) : Entry X :=
  (#[D2C1B0.row 0,
    D2C1B0.row 1,
    D2C1B0.row 2,
    D2C1B0.row 3,
    D2C1B0.row 4,
    D2C1B0.row 5,
    D2C1B0.row 6,
    D2C1B0.row 7,
    D2C1B1.row 0] : Array (Entry X))[j.val]'j.isLt

def positions2C1 (s : ℕ) : List (Fin 9) :=
  let groups : Array (List (Fin 9)) := #[[],
    [],
    [],
    [],
    [],
    [3],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [2],
    [],
    [7],
    [],
    [],
    [],
    [],
    [],
    [],
    [0],
    [],
    [],
    [],
    [4],
    [],
    [1, 8],
    [],
    [],
    [],
    [],
    [],
    [],
    [6],
    [],
    [],
    [],
    [],
    [5]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed2C1 : ∀ j : Fin 9,
    (item2C1 j).key.beta = (![1, 0] : X.Curve) ∧ (item2C1 j).key.totalPsi = 2 ∧ j ∈ positions2C1 (slot (item2C1 j).key) := by
  decide +kernel

def stage2C1 : CertifiedComponents X :=
  (stage1.layer 2 fun s ↦ (positions2C1 s).map item2C1).withVirtualDimension

theorem correct2C1 (q : SurfaceAncestorKey X) :
    stage2C1.value q = pointCoordinateComponent X q := stage2C1.sound q

#print axioms indexed2C1
#print axioms correct2C1

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D2C2B0

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B0
```

## components.X1K33eaebf39b58D2C2B1

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B1
```

## components.X1K33eaebf39b58D2C2B2

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B2
```

## components.X1K33eaebf39b58D2C2B3

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B3
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 3) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![2, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![2, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 3) : ℚ :=
  (#[0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 3) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 3) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C2B3
```

## components.X1K33eaebf39b58Layer2C2

```lean
import components.X1K33eaebf39b58D2C2B0
import components.X1K33eaebf39b58D2C2B1
import components.X1K33eaebf39b58D2C2B2
import components.X1K33eaebf39b58D2C2B3

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item2C2 (j : Fin 27) : Entry X :=
  (#[D2C2B0.row 0,
    D2C2B0.row 1,
    D2C2B0.row 2,
    D2C2B0.row 3,
    D2C2B0.row 4,
    D2C2B0.row 5,
    D2C2B0.row 6,
    D2C2B0.row 7,
    D2C2B1.row 0,
    D2C2B1.row 1,
    D2C2B1.row 2,
    D2C2B1.row 3,
    D2C2B1.row 4,
    D2C2B1.row 5,
    D2C2B1.row 6,
    D2C2B1.row 7,
    D2C2B2.row 0,
    D2C2B2.row 1,
    D2C2B2.row 2,
    D2C2B2.row 3,
    D2C2B2.row 4,
    D2C2B2.row 5,
    D2C2B2.row 6,
    D2C2B2.row 7,
    D2C2B3.row 0,
    D2C2B3.row 1,
    D2C2B3.row 2] : Array (Entry X))[j.val]'j.isLt

def positions2C2 (s : ℕ) : List (Fin 27) :=
  let groups : Array (List (Fin 27)) := #[[],
    [20, 21],
    [3],
    [],
    [],
    [],
    [],
    [],
    [1, 7],
    [],
    [],
    [0],
    [17],
    [],
    [5],
    [13, 24],
    [],
    [26],
    [],
    [],
    [],
    [19],
    [],
    [],
    [4, 9],
    [],
    [11, 15, 18],
    [],
    [22],
    [14],
    [8],
    [],
    [16],
    [],
    [],
    [2],
    [],
    [25],
    [],
    [],
    [12],
    [6],
    [23],
    [],
    [],
    [],
    [10]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed2C2 : ∀ j : Fin 27,
    (item2C2 j).key.beta = (![2, 0] : X.Curve) ∧ (item2C2 j).key.totalPsi = 2 ∧ j ∈ positions2C2 (slot (item2C2 j).key) := by
  decide +kernel

def stage2C2 : CertifiedComponents X :=
  (stage1.layer 2 fun s ↦ (positions2C2 s).map item2C2).withVirtualDimension

theorem correct2C2 (q : SurfaceAncestorKey X) :
    stage2C2.value q = pointCoordinateComponent X q := stage2C2.sound q

#print axioms indexed2C2
#print axioms correct2C2

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D2C3B0

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B0
```

## components.X1K33eaebf39b58D2C3B1

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B1
```

## components.X1K33eaebf39b58D2C3B2

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B2
```

## components.X1K33eaebf39b58D2C3B3

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B3
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B3
```

## components.X1K33eaebf39b58D2C3B4

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B4
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B4
```

## components.X1K33eaebf39b58D2C3B5

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B5
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![3, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B5
```

## components.X1K33eaebf39b58D2C3B6

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B6
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 3) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 3) : ℚ :=
  (#[0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 3) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 3) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C3B6
```

## components.X1K33eaebf39b58Layer2C3

```lean
import components.X1K33eaebf39b58D2C3B0
import components.X1K33eaebf39b58D2C3B1
import components.X1K33eaebf39b58D2C3B2
import components.X1K33eaebf39b58D2C3B3
import components.X1K33eaebf39b58D2C3B4
import components.X1K33eaebf39b58D2C3B5
import components.X1K33eaebf39b58D2C3B6

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item2C3 (j : Fin 51) : Entry X :=
  (#[D2C3B0.row 0,
    D2C3B0.row 1,
    D2C3B0.row 2,
    D2C3B0.row 3,
    D2C3B0.row 4,
    D2C3B0.row 5,
    D2C3B0.row 6,
    D2C3B0.row 7,
    D2C3B1.row 0,
    D2C3B1.row 1,
    D2C3B1.row 2,
    D2C3B1.row 3,
    D2C3B1.row 4,
    D2C3B1.row 5,
    D2C3B1.row 6,
    D2C3B1.row 7,
    D2C3B2.row 0,
    D2C3B2.row 1,
    D2C3B2.row 2,
    D2C3B2.row 3,
    D2C3B2.row 4,
    D2C3B2.row 5,
    D2C3B2.row 6,
    D2C3B2.row 7,
    D2C3B3.row 0,
    D2C3B3.row 1,
    D2C3B3.row 2,
    D2C3B3.row 3,
    D2C3B3.row 4,
    D2C3B3.row 5,
    D2C3B3.row 6,
    D2C3B3.row 7,
    D2C3B4.row 0,
    D2C3B4.row 1,
    D2C3B4.row 2,
    D2C3B4.row 3,
    D2C3B4.row 4,
    D2C3B4.row 5,
    D2C3B4.row 6,
    D2C3B4.row 7,
    D2C3B5.row 0,
    D2C3B5.row 1,
    D2C3B5.row 2,
    D2C3B5.row 3,
    D2C3B5.row 4,
    D2C3B5.row 5,
    D2C3B5.row 6,
    D2C3B5.row 7,
    D2C3B6.row 0,
    D2C3B6.row 1,
    D2C3B6.row 2] : Array (Entry X))[j.val]'j.isLt

def positions2C3 (s : ℕ) : List (Fin 51) :=
  let groups : Array (List (Fin 51)) := #[[35, 48],
    [],
    [5, 40],
    [],
    [15, 32],
    [22],
    [34, 44],
    [11],
    [],
    [13, 43],
    [28],
    [18, 42],
    [],
    [],
    [],
    [10, 26],
    [],
    [31],
    [],
    [],
    [2, 21, 36],
    [25],
    [38, 39, 50],
    [19],
    [],
    [47],
    [7, 33],
    [],
    [],
    [4, 14],
    [],
    [16, 17],
    [3, 23],
    [45],
    [12],
    [9, 27],
    [41],
    [29, 30],
    [8],
    [],
    [1],
    [24],
    [37, 49],
    [0],
    [],
    [20, 46],
    [6]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed2C3 : ∀ j : Fin 51,
    (item2C3 j).key.beta = (![3, 0] : X.Curve) ∧ (item2C3 j).key.totalPsi = 2 ∧ j ∈ positions2C3 (slot (item2C3 j).key) := by
  decide +kernel

def stage2C3 : CertifiedComponents X :=
  (stage1.layer 2 fun s ↦ (positions2C3 s).map item2C3).withVirtualDimension

theorem correct2C3 (q : SurfaceAncestorKey X) :
    stage2C3.value q = pointCoordinateComponent X q := stage2C3.sound q

#print axioms indexed2C3
#print axioms correct2C3

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D2C4B0

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B0
```

## components.X1K33eaebf39b58D2C4B1

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B1
```

## components.X1K33eaebf39b58D2C4B2

```lean
import components.X1K33eaebf39b58Degree1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 1) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![4, 0] [⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 1) : ℚ :=
  (#[0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 1) :
    numbers j = stagedValue stage1.value (vertices j) := by
  fin_cases j
  decide +kernel

def row (j : Fin 1) : Entry X :=
  stage1.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D2C4B2
```

## components.X1K33eaebf39b58Layer2C4

```lean
import components.X1K33eaebf39b58D2C4B0
import components.X1K33eaebf39b58D2C4B1
import components.X1K33eaebf39b58D2C4B2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item2C4 (j : Fin 17) : Entry X :=
  (#[D2C4B0.row 0,
    D2C4B0.row 1,
    D2C4B0.row 2,
    D2C4B0.row 3,
    D2C4B0.row 4,
    D2C4B0.row 5,
    D2C4B0.row 6,
    D2C4B0.row 7,
    D2C4B1.row 0,
    D2C4B1.row 1,
    D2C4B1.row 2,
    D2C4B1.row 3,
    D2C4B1.row 4,
    D2C4B1.row 5,
    D2C4B1.row 6,
    D2C4B1.row 7,
    D2C4B2.row 0] : Array (Entry X))[j.val]'j.isLt

def positions2C4 (s : ℕ) : List (Fin 17) :=
  let groups : Array (List (Fin 17)) := #[[12],
    [],
    [],
    [3, 10],
    [],
    [],
    [],
    [],
    [],
    [1, 8],
    [],
    [],
    [0],
    [],
    [],
    [6],
    [15],
    [],
    [5],
    [13],
    [],
    [],
    [],
    [],
    [],
    [4, 11],
    [],
    [16],
    [2],
    [],
    [],
    [9],
    [],
    [],
    [7],
    [],
    [],
    [],
    [],
    [],
    [],
    [14],
    [],
    [],
    [],
    [],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed2C4 : ∀ j : Fin 17,
    (item2C4 j).key.beta = (![4, 0] : X.Curve) ∧ (item2C4 j).key.totalPsi = 2 ∧ j ∈ positions2C4 (slot (item2C4 j).key) := by
  decide +kernel

def stage2C4 : CertifiedComponents X :=
  (stage1.layer 2 fun s ↦ (positions2C4 s).map item2C4).withVirtualDimension

theorem correct2C4 (q : SurfaceAncestorKey X) :
    stage2C4.value q = pointCoordinateComponent X q := stage2C4.sound q

#print axioms indexed2C4
#print axioms correct2C4

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58Degree2

```lean
import components.X1K33eaebf39b58Layer2C0
import components.X1K33eaebf39b58Layer2C1
import components.X1K33eaebf39b58Layer2C2
import components.X1K33eaebf39b58Layer2C3
import components.X1K33eaebf39b58Layer2C4

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def route2 (b : X.Curve) : CertifiedComponents X :=
  match b 0, b 1 with
  | 0, 0 => stage2C0
  | 1, 0 => stage2C1
  | 2, 0 => stage2C2
  | 3, 0 => stage2C3
  | 4, 0 => stage2C4
  | _, _ => stage1

def stage2 : CertifiedComponents X where
  value q := (route2 q.beta).value q
  sound q := (route2 q.beta).sound q

theorem correct2 (q : SurfaceAncestorKey X) :
    stage2.value q = pointCoordinateComponent X q := stage2.sound q

#print axioms correct2

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D3C0B0

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C0B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 1) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![1, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 3⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 1) : ℚ :=
  (#[0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 1) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j
  decide +kernel

def row (j : Fin 1) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C0B0
```

## components.X1K33eaebf39b58Layer3C0

```lean
import components.X1K33eaebf39b58D3C0B0

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item3C0 (j : Fin 1) : Entry X :=
  (#[D3C0B0.row 0] : Array (Entry X))[j.val]'j.isLt

def positions3C0 (s : ℕ) : List (Fin 1) :=
  let groups : Array (List (Fin 1)) := #[[],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [0],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed3C0 : ∀ j : Fin 1,
    (item3C0 j).key.beta = (![1, 0] : X.Curve) ∧ (item3C0 j).key.totalPsi = 3 ∧ j ∈ positions3C0 (slot (item3C0 j).key) := by
  decide +kernel

def stage3C0 : CertifiedComponents X :=
  (stage2.layer 3 fun s ↦ (positions3C0 s).map item3C0).withVirtualDimension

theorem correct3C0 (q : SurfaceAncestorKey X) :
    stage3C0.value q = pointCoordinateComponent X q := stage3C0.sound q

#print axioms indexed3C0
#print axioms correct3C0

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D3C1B0

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C1B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 6) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![2, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 6) : ℚ :=
  (#[0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 6) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 6) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C1B0
```

## components.X1K33eaebf39b58Layer3C1

```lean
import components.X1K33eaebf39b58D3C1B0

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item3C1 (j : Fin 6) : Entry X :=
  (#[D3C1B0.row 0,
    D3C1B0.row 1,
    D3C1B0.row 2,
    D3C1B0.row 3,
    D3C1B0.row 4,
    D3C1B0.row 5] : Array (Entry X))[j.val]'j.isLt

def positions3C1 (s : ℕ) : List (Fin 6) :=
  let groups : Array (List (Fin 6)) := #[[],
    [],
    [],
    [1],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [4],
    [0, 2],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [3],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [5],
    [],
    [],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed3C1 : ∀ j : Fin 6,
    (item3C1 j).key.beta = (![2, 0] : X.Curve) ∧ (item3C1 j).key.totalPsi = 3 ∧ j ∈ positions3C1 (slot (item3C1 j).key) := by
  decide +kernel

def stage3C1 : CertifiedComponents X :=
  (stage2.layer 3 fun s ↦ (positions3C1 s).map item3C1).withVirtualDimension

theorem correct3C1 (q : SurfaceAncestorKey X) :
    stage3C1.value q = pointCoordinateComponent X q := stage3C1.sound q

#print axioms indexed3C1
#print axioms correct3C1

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D3C2B0

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 1⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B0
```

## components.X1K33eaebf39b58D3C2B1

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B1
```

## components.X1K33eaebf39b58D3C2B2

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 5) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![3, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![3, 0] [⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 5) : ℚ :=
  (#[0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 5) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 5) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C2B2
```

## components.X1K33eaebf39b58Layer3C2

```lean
import components.X1K33eaebf39b58D3C2B0
import components.X1K33eaebf39b58D3C2B1
import components.X1K33eaebf39b58D3C2B2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item3C2 (j : Fin 21) : Entry X :=
  (#[D3C2B0.row 0,
    D3C2B0.row 1,
    D3C2B0.row 2,
    D3C2B0.row 3,
    D3C2B0.row 4,
    D3C2B0.row 5,
    D3C2B0.row 6,
    D3C2B0.row 7,
    D3C2B1.row 0,
    D3C2B1.row 1,
    D3C2B1.row 2,
    D3C2B1.row 3,
    D3C2B1.row 4,
    D3C2B1.row 5,
    D3C2B1.row 6,
    D3C2B1.row 7,
    D3C2B2.row 0,
    D3C2B2.row 1,
    D3C2B2.row 2,
    D3C2B2.row 3,
    D3C2B2.row 4] : Array (Entry X))[j.val]'j.isLt

def positions3C2 (s : ℕ) : List (Fin 21) :=
  let groups : Array (List (Fin 21)) := #[[3],
    [5],
    [],
    [],
    [15],
    [],
    [],
    [],
    [],
    [],
    [14],
    [0],
    [],
    [13, 19],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [9],
    [],
    [],
    [11, 16],
    [],
    [18],
    [],
    [6],
    [20],
    [10],
    [],
    [],
    [],
    [],
    [2],
    [],
    [],
    [1, 4],
    [],
    [],
    [7],
    [],
    [],
    [8, 12],
    [],
    [17]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed3C2 : ∀ j : Fin 21,
    (item3C2 j).key.beta = (![3, 0] : X.Curve) ∧ (item3C2 j).key.totalPsi = 3 ∧ j ∈ positions3C2 (slot (item3C2 j).key) := by
  decide +kernel

def stage3C2 : CertifiedComponents X :=
  (stage2.layer 3 fun s ↦ (positions3C2 s).map item3C2).withVirtualDimension

theorem correct3C2 (q : SurfaceAncestorKey X) :
    stage3C2.value q = pointCoordinateComponent X q := stage3C2.sound q

#print axioms indexed3C2
#print axioms correct3C2

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D3C3B0

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B0
```

## components.X1K33eaebf39b58D3C3B1

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B1
```

## components.X1K33eaebf39b58D3C3B2

```lean
import components.X1K33eaebf39b58Degree2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B2
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 0 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩],
    vertexKey 0 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 2⟩, ⟨.point, 1⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.point, 1⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 2⟩, ⟨.exceptional 0, 1⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage2.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage2.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D3C3B2
```

## components.X1K33eaebf39b58Layer3C3

```lean
import components.X1K33eaebf39b58D3C3B0
import components.X1K33eaebf39b58D3C3B1
import components.X1K33eaebf39b58D3C3B2

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item3C3 (j : Fin 24) : Entry X :=
  (#[D3C3B0.row 0,
    D3C3B0.row 1,
    D3C3B0.row 2,
    D3C3B0.row 3,
    D3C3B0.row 4,
    D3C3B0.row 5,
    D3C3B0.row 6,
    D3C3B0.row 7,
    D3C3B1.row 0,
    D3C3B1.row 1,
    D3C3B1.row 2,
    D3C3B1.row 3,
    D3C3B1.row 4,
    D3C3B1.row 5,
    D3C3B1.row 6,
    D3C3B1.row 7,
    D3C3B2.row 0,
    D3C3B2.row 1,
    D3C3B2.row 2,
    D3C3B2.row 3,
    D3C3B2.row 4,
    D3C3B2.row 5,
    D3C3B2.row 6,
    D3C3B2.row 7] : Array (Entry X))[j.val]'j.isLt

def positions3C3 (s : ℕ) : List (Fin 24) :=
  let groups : Array (List (Fin 24)) := #[[],
    [],
    [13],
    [11],
    [20],
    [1, 6],
    [],
    [],
    [],
    [],
    [],
    [4],
    [],
    [],
    [0],
    [],
    [],
    [10],
    [15, 19, 22],
    [],
    [3, 17],
    [],
    [],
    [],
    [],
    [],
    [],
    [7, 18],
    [],
    [9],
    [],
    [],
    [],
    [12],
    [16, 23],
    [14],
    [],
    [],
    [2],
    [],
    [],
    [],
    [],
    [8, 21],
    [5],
    [],
    []]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed3C3 : ∀ j : Fin 24,
    (item3C3 j).key.beta = (![4, 0] : X.Curve) ∧ (item3C3 j).key.totalPsi = 3 ∧ j ∈ positions3C3 (slot (item3C3 j).key) := by
  decide +kernel

def stage3C3 : CertifiedComponents X :=
  (stage2.layer 3 fun s ↦ (positions3C3 s).map item3C3).withVirtualDimension

theorem correct3C3 (q : SurfaceAncestorKey X) :
    stage3C3.value q = pointCoordinateComponent X q := stage3C3.sound q

#print axioms indexed3C3
#print axioms correct3C3

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58Degree3

```lean
import components.X1K33eaebf39b58Layer3C0
import components.X1K33eaebf39b58Layer3C1
import components.X1K33eaebf39b58Layer3C2
import components.X1K33eaebf39b58Layer3C3

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def route3 (b : X.Curve) : CertifiedComponents X :=
  match b 0, b 1 with
  | 1, 0 => stage3C0
  | 2, 0 => stage3C1
  | 3, 0 => stage3C2
  | 4, 0 => stage3C3
  | _, _ => stage2

def stage3 : CertifiedComponents X where
  value q := (route3 q.beta).value q
  sound q := (route3 q.beta).sound q

theorem correct3 (q : SurfaceAncestorKey X) :
    stage3.value q = pointCoordinateComponent X q := stage3.sound q

#print axioms correct3

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58D4C0B0

```lean
import components.X1K33eaebf39b58Degree3

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D4C0B0
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 8) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 1⟩],
    vertexKey 1 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 1⟩],
    vertexKey 1 ![4, 0] [⟨.unit, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 3⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.unit, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.point, 0⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 3⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩, ⟨.hyperplane, 3⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 8) : ℚ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 8) :
    numbers j = stagedValue stage3.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 8) : Entry X :=
  stage3.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D4C0B0
```

## components.X1K33eaebf39b58D4C0B1

```lean
import components.X1K33eaebf39b58Degree3

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58.D4C0B1
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def vertices (j : Fin 2) : SurfaceAncestorKey X :=
  (#[vertexKey 1 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.hyperplane, 2⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 1⟩],
    vertexKey 1 ![4, 0] [⟨.hyperplane, 1⟩, ⟨.exceptional 0, 0⟩, ⟨.exceptional 0, 0⟩, ⟨.hyperplane, 3⟩]] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin 2) : ℚ :=
  (#[0, 0] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin 2) :
    numbers j = stagedValue stage3.value (vertices j) := by
  fin_cases j <;> decide +kernel

def row (j : Fin 2) : Entry X :=
  stage3.entry (vertices j) (numbers j) (checked j)

#print axioms checked

end AxiomaticGW.PairComponents.X1K33eaebf39b58.D4C0B1
```

## components.X1K33eaebf39b58Layer4C0

```lean
import components.X1K33eaebf39b58D4C0B0
import components.X1K33eaebf39b58D4C0B1

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def item4C0 (j : Fin 10) : Entry X :=
  (#[D4C0B0.row 0,
    D4C0B0.row 1,
    D4C0B0.row 2,
    D4C0B0.row 3,
    D4C0B0.row 4,
    D4C0B0.row 5,
    D4C0B0.row 6,
    D4C0B0.row 7,
    D4C0B1.row 0,
    D4C0B1.row 1] : Array (Entry X))[j.val]'j.isLt

def positions4C0 (s : ℕ) : List (Fin 10) :=
  let groups : Array (List (Fin 10)) := #[[2],
    [],
    [],
    [],
    [],
    [],
    [5],
    [],
    [],
    [1],
    [],
    [],
    [],
    [3],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [8],
    [0],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [7],
    [],
    [9],
    [6],
    [],
    [],
    [],
    [],
    [],
    [],
    [4]]
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed4C0 : ∀ j : Fin 10,
    (item4C0 j).key.beta = (![4, 0] : X.Curve) ∧ (item4C0 j).key.totalPsi = 4 ∧ j ∈ positions4C0 (slot (item4C0 j).key) := by
  decide +kernel

def stage4C0 : CertifiedComponents X :=
  (stage3.layer 4 fun s ↦ (positions4C0 s).map item4C0).withVirtualDimension

theorem correct4C0 (q : SurfaceAncestorKey X) :
    stage4C0.value q = pointCoordinateComponent X q := stage4C0.sound q

#print axioms indexed4C0
#print axioms correct4C0

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```

## components.X1K33eaebf39b58Degree4

```lean
import components.X1K33eaebf39b58Layer4C0

namespace AxiomaticGW.PairComponents.X1K33eaebf39b58
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536

def route4 (b : X.Curve) : CertifiedComponents X :=
  match b 0, b 1 with
  | 4, 0 => stage4C0
  | _, _ => stage3

def stage4 : CertifiedComponents X where
  value q := (route4 q.beta).value q
  sound q := (route4 q.beta).sound q

theorem correct4 (q : SurfaceAncestorKey X) :
    stage4.value q = pointCoordinateComponent X q := stage4.sound q

#print axioms correct4

end AxiomaticGW.PairComponents.X1K33eaebf39b58
```
