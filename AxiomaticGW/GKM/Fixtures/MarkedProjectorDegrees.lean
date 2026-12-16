/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.MarkedProjectorLow
public import AxiomaticGW.GKM.Fixtures.MarkedClassicalQuadratic
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicSingleSource

/-! # The order-three part of the marked curve-zero projector

Only strata in the retained degrees need a common realization. The
rational Hodge comparison already kills the quartic term.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.MarkedProjectorDegrees

open EquivariantCoefficients TensorProduct
open BlowupQuantumIdempotents (Index)
open GenusTwoLocalizationClass (stable)
open GenusTwoClassicalComparison (component component_eq_source sourceComponent graph)
open PrimitiveCubicAction (vertex restrictions_projector)
open PrimitiveCubicMarkedStrata (projector classicalPart)
open TautologicalStratum (boundedStrata mem_boundedStrata)
open StrataModule (basis)

variable (X : SurfaceTarget) (i : Index X) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    {P : PsiClasses C} {I : StableCurveIntegration C}
    (G : PrimitiveCubicSingleSource.Geometry X F P I)
    (Z : StrataRealization C 2 (Fin 1))

local notation "a" => (Pi.single i 1 : Index X → Coefficient)
local notation "src" => component G.Z.map X i a
local notation "val" => fun x ↦ projector X i x • Z.map (basis x)

/-- The homogeneous part of the actual graph at a given curve codimension. -/
def homogeneous (k : ℕ) : C.H 2 (Fin 1) :=
  ∑ x ∈ (boundedStrata (Fin 1) 2 k).filter (fun x ↦ x.codimension = k), val x

private theorem step (k : ℕ) :
    classicalPart X i Z (k + 1) = classicalPart X i Z k + homogeneous X i Z (k + 1) := by
  let s := boundedStrata (Fin 1) 2 k
  let t := boundedStrata (Fin 1) 2 (k + 1)
  let u := t.filter (fun x ↦ x.codimension = k + 1)
  have H : t = s ∪ u := by
    ext x
    simp only [s, t, u, Finset.mem_filter, Finset.mem_union, mem_boundedStrata]
    omega
  have D : Disjoint s u := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    have hx' := (mem_boundedStrata ..).mp hx
    have hu' := (Finset.mem_filter.mp hu).2
    omega
  change (∑ x ∈ t, val x) = (∑ x ∈ s, val x) + ∑ x ∈ u, val x
  rw [H, Finset.sum_union D]

private theorem initial : classicalPart X i Z 0 = homogeneous X i Z 0 := by
  unfold homogeneous classicalPart
  rw [Finset.filter_true_of_mem (fun x hx ↦ Nat.eq_zero_of_le_zero ((mem_boundedStrata ..).mp hx))]

/-- At a single projector all other colors vanish before integration. The
quartic term is zero by the two original marked relation witnesses. -/
theorem vertex_sum :
    vertex X F i (stable 1) = G.L.lift (src 0) + G.L.lift (src 1) +
      G.L.lift (src 2) + G.L.lift (src 3) := by
  rw [vertex, G.degreeZero, restrictions_projector, graph,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have h4 : src 4 = 0 := GenusTwoClassicalQuartic.graph_zero X i G.Z.map a G.hZ.quartic
    rw [Fin.sum_univ_succ, Fin.sum_univ_four]
    change G.L.lift (src 0 + (src 1 + src 2 + src 3 + src 4)) = _
    rw [h4, add_zero, map_add, map_add, map_add, ← add_assoc, ← add_assoc]
  intro j _ hji
  simp only [component_eq_source G.Z.map X _ _ G.hZ, sourceComponent,
    Pi.single_eq_of_ne hji, zero_mul, TensorProduct.zero_tmul, Finset.sum_const_zero]

variable (hA : ∀ x : TautologicalStratum 2 (Fin 1), x.codimension ≤ 3 →
    G.L.lift (1 ⊗ₜ[ℚ] G.Z.map (basis x)) = Z.map (basis x))

include hA in
/-- The cubic term is the last source needed to realize the entire projector
in the first three positive curve codimensions. -/
theorem of_cubic (h3 : G.L.lift (src 3) = homogeneous X i Z 3) :
    vertex X F i (stable 1) = classicalPart X i Z 3 := by
  have h0 : G.L.lift (src 0) = homogeneous X i Z 0 :=
    MarkedProjectorLow.constant X i G.L G.Z Z hA
  have h1 : G.L.lift (src 1) = homogeneous X i Z 1 :=
    MarkedProjectorLow.linear X i G.L G.Z Z hA
  have h2 : G.L.lift (src 2) = homogeneous X i Z 2 :=
    MarkedClassicalWeights.quadratic X i G.L G.Z Z hA
  rw [vertex_sum X i F G, h0, h1, h2, h3, step X i Z 2, step X i Z 1,
    step X i Z 0, initial]

end AxiomaticGW.GKM.MarkedProjectorDegrees
