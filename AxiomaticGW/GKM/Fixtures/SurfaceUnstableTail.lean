/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.SurfaceStableBridge
public import AxiomaticGW.GKM.UnstableTailLocalization

/-!
# Class contributions of positive covers with one unstable end

The orientation records which fixed point supports the stable curve.
The full curve, degree, edge factor, tangent characters and restrictions
come from the same pinned surface and wall.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfaceUnstableTail

open EquivariantCoefficients SurfaceStableBridge StableBridgeLocalization UnstableTailLocalization
open HodgeCohFT Matrix
open BlowupQuantumIdempotents (Index)

/-- A positive cover of one wall with a distinguished stable endpoint. -/
structure Cover (X : SurfaceTarget) where
  /-- Index in the original fan edge table. -/
  wall : Index X
  /-- Positive covering multiplicity. -/
  degree : ℕ+
  /-- When true, the root is the target of the edge in the input orientation. -/
  rootAtTarget : Bool

namespace Cover

variable {X : SurfaceTarget} (c : Cover X)

/-- The two-vertex, one-edge localization support, oriented from the stable root. -/
def support := FixedGraphSupport.singleCover (curveTables X) c.wall c.degree c.rootAtTarget

/-- The root flag is signed in the incident direction and divided by the covering degree. -/
def rootFlag : Coefficientˣ :=
  let u := flagUnit (curveTables X) c.wall c.degree
    (weight_ne_zero_of_isSome _ _ _ (edge_available X c.wall c.degree))
  if c.rootAtTarget then -u else u

/-- The root sign agrees with the outgoing flag computed from the source incidence. -/
theorem rootFlag_eq :
    (c.rootFlag : Coefficient) = SurfaceLocalizationVertex.outgoing c.support (0, 0) := by
  obtain ⟨i, d, b⟩ := c
  cases b
  · change _ = (if ((curveTables X).edges i).source = ((curveTables X).edges i).source then _
        else _) / (d.val : Coefficient)
    rw [if_pos rfl]
    rfl
  · change _ = (if ((curveTables X).edges i).target = ((curveTables X).edges i).source then _
        else _) / (d.val : Coefficient)
    rw [if_neg ((curve_accepted X).edge_endpoints i).1.symm, neg_div]
    rfl

/-- The opposite sign at the unstable leaf follows from the accepted incidence data. -/
theorem leafFlag_eq :
    SurfaceLocalizationVertex.outgoing c.support (0, 1) = -(c.rootFlag : Coefficient) := by
  rw [c.rootFlag_eq, SurfaceLocalizationVertex.outgoing_opposite (curve_accepted X)]

/-- The exact moving coefficient, with one deck-group divisor. -/
def edgeScalar : Coefficient :=
  (SurfaceLocalizationEdge.atEdge? (curveTables X) c.wall c.degree).get
    (edge_available X c.wall c.degree) / c.degree.val

/-- Either orientation gives the same actual multiple of the full wall class. -/
theorem support_degree : c.support.degree = (c.degree : ℕ) • ((curveTables X).edges c.wall).curve :=
  FixedGraphSupport.degree_singleCover _ _ _ _

/-- A rooted cover has distinct endpoint colours. In particular the two
choices of stable endpoint cannot be identified by a colour-preserving orbit. -/
theorem endpoints_distinct : c.support.image 0 ≠ c.support.image 1 := by
  obtain ⟨i, d, b⟩ := c
  cases b
  · exact ((curve_accepted X).edge_endpoints i).1
  · exact ((curve_accepted X).edge_endpoints i).1.symm

/-- The two tangent units at an incident vertex, in the table's own order. -/
def vertexWeights (endIndex : Fin 2) : Fin 2 → Coefficientˣ :=
  tangentUnits (curveTables X)
    (vertex_weights_ne_zero (curveTables X) (curve_accepted X) (state_accepted X))
    (c.support.image endIndex)

/-- Evaluating the native leaf with its incident flag and multiplying its
tangent normalization gives exactly the scalar used in the two class formulas.
The optional power distinguishes an absent mark from a primary insertion. -/
theorem leaf_source (seed : ↥GenusTwoVertexHodgeReduction.seeds → ℚ) (power : Option ℕ) :
    let w := c.vertexWeights 1 0
    let v := c.vertexWeights 1 1
    (SurfaceLocalizationVertex.factor? seed 0 power.toList (w : Coefficient) (v : Coefficient)
      [SurfaceLocalizationVertex.outgoing c.support (0, 1)]).map
        (fun b ↦ ((w : Coefficient) * (v : Coefficient)) * b) =
      some (power.elim (-(c.rootFlag : Coefficient)) (fun k ↦ (c.rootFlag : Coefficient) ^ k)) := by
  dsimp only
  rw [c.leafFlag_eq]
  cases power with
  | none => exact unmarked_source seed c.rootFlag (c.vertexWeights 1 0) (c.vertexWeights 1 1)
  | some k => exact marked_source seed c.rootFlag (c.vertexWeights 1 0) (c.vertexWeights 1 1) k

variable {C : StableCurveCohomology Coefficient} (P : PsiClasses C)
    {I : StableCurveIntegration C} (F : ForgetfulPushforward C I) (H : HodgeChernPolynomial C)
    {g : ℕ} {S : Type} [Fintype S]

/-- The stable root with its retained insertions in the ordered surface
basis, and its single node flag ready for smoothing. -/
def rootClass (h : StableArity g (Option S)) (a : S → Index X → Coefficient)
    (k : S → ℕ) : C.H g (Option S) :=
  let p := c.support.image 0
  vertex P H (c.vertexWeights 0) h
    (fun s ↦ ((EquivariantCalibrationReplay.tables X).restrictions *ᵥ a s) p) k

/-- Contribution with no mark on the leaf. Stabilizing forgets the root attachment. -/
def unmarkedContribution (h : StableArity g S) (a : S → Index X → Coefficient) (k : S → ℕ) :
    X.Curve × C.H g S :=
  (c.support.degree, c.edgeScalar • unmarked P F h c.rootFlag (c.rootClass P H h.option a k))

/-- Contribution with the marking none on the leaf. Its restriction is read
at the far fixed point, while all other restrictions are read at the root. -/
def markedContribution (h : StableArity g (Option S)) (a : Option S → Index X → Coefficient)
    (k : Option S → ℕ) : X.Curve × C.H g (Option S) :=
  let farState := ((EquivariantCalibrationReplay.tables X).restrictions *ᵥ a none)
    (c.support.image 1)
  (c.support.degree, c.edgeScalar • marked P h c.rootFlag
    (c.rootClass P H h (fun s ↦ a (some s)) (fun s ↦ k (some s))) farState (k none))

/-- The unmarked contribution integrates on the source with the attachment
still present. Its coefficient includes the native unstabilized leaf factor. -/
theorem integrate_unmarkedContribution (h : StableArity g S) (a : S → Index X → Coefficient)
    (k : S → ℕ) :
    I.integrate g S h (c.unmarkedContribution P F H h a k).2 = c.edgeScalar *
      (-(c.rootFlag : Coefficient) * I.integrate g (Option S) h.option
        (c.rootClass P H h.option a k * flag P h.option none c.rootFlag)) := by
  rw [unmarkedContribution, map_smul, smul_eq_mul, integrate_unmarked]

/-- The marked contribution integrates with the native distal character
power and the actual restrictions at its two distinct endpoint colours. -/
theorem integrate_markedContribution (h : StableArity g (Option S))
    (a : Option S → Index X → Coefficient) (k : Option S → ℕ) :
    let p := c.support.image 1
    let z := ((EquivariantCalibrationReplay.tables X).restrictions *ᵥ a none) p
    let x := c.rootClass P H h (fun s ↦ a (some s)) (fun s ↦ k (some s))
    I.integrate g (Option S) h (c.markedContribution P H h a k).2 =
      c.edgeScalar * ((z * (c.rootFlag : Coefficient) ^ (k none)) *
        I.integrate g (Option S) h (x * flag P h none c.rootFlag)) := by
  dsimp only
  rw [markedContribution, map_smul, smul_eq_mul, integrate_marked]

end Cover
end AxiomaticGW.GKM.SurfaceUnstableTail
