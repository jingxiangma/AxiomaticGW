/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopVolumes
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopWeights
import AxiomaticGW.GKM.GiventalBoundaryPrecision

/-! # The unweighted two-marked elliptic integral of the Bernoulli action

In units of the common trace, the seven smooth strata contribute
`-1/48` and the six separating strata contribute `1/48`. The irreducible
one-node terms contribute `-1` and the two two-node terms contribute `1`.
The cancellation uses both nonseparating and separating gluings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopIntegral

open EquivariantCoefficients TautologicalStratum GiventalGraphAction
open EllipticPairTopFrame EllipticPairTopVolumes
open GiventalEllipticTwoFrame (stable)
open EllipticPairTopProfiles (multiplier)
open BlowupQuantumIdempotents (Index)
open ClassicalBernoulliLoop (certifiedJet)

variable {C : StableCurveCohomology Coefficient} {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (R : Operations G)

include L R in
/-- The degree-two part of any finite graph action is integrated by the
same nineteen raw volumes. All lower degrees vanish by homogeneity. -/
theorem integrate_graph_map {A ι W : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    (J : Factors 2 A ι W) (out : A → Coefficient) (a : Fin 2 → W) :
    G.integration.integrate 1 _ stable (J.graphClass out 1 Z a) =
      ∑ j, out (J.stratumCoefficient (columns j) a) * volume j := by
  have hdim : StableArity.dimension 1 (Fin 2) = 2 := by decide
  rw [GiventalBoundaryPrecision.map_sum_at J (le_refl 2) out Z a _
    (fun d hd x hx ↦ G.integration.integrate_of_degree_ne 1 _ stable d x hx (by omega)),
    show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2)) from
      Subsingleton.elim _ _]
  rw [← Finset.sum_filter_of_ne (p := fun x : TautologicalStratum 1 (Fin 2) ↦
    x.codimension = 2) (by
      intro x _ h
      by_contra hx
      apply h
      rw [G.integration.integrate_of_degree_ne 1 _ stable _ _ (Z.map_basis_degree x)
        (by rwa [hdim]), smul_zero])]
  rw [← complete_frame, Finset.sum_image (fun _ _ _ _ h ↦ columns_injective h)]
  simp only [integral G L R, smul_eq_mul]

include L R in
/-- On a graph action over the ground field no coefficient extraction is needed. -/
theorem integrate_graph {ι W : Type*} [Fintype ι]
    (J : Factors 2 Coefficient ι W) (a : Fin 2 → W) :
    G.integration.integrate 1 _ stable (J.graphClass id 1 Z a) =
      ∑ j, J.stratumCoefficient (columns j) a * volume j :=
  integrate_graph_map G L R J id a

/-- Exact cancellation with one symmetry divisor per decorated graph. -/
theorem cancellation : ∑ j, multiplier j * volume j = 0 := by
  norm_num [Fin.sum_univ_succ, multiplier, volume]

include L R in
/-- The complete two-marked elliptic graph integrates to zero on every pair
of fixed-point vectors, before specializing the equivariant characters. -/
theorem bernoulli (X : SurfaceTarget) (a : Fin 2 → Index X → Coefficient) :
    G.integration.integrate 1 _ stable (graphClass (certifiedJet X 2) 1 Z a) = 0 := by
  rw [graphClass, integrate_graph G L R]
  simp only [EllipticPairTopWeights.coefficient, mul_right_comm (multiplier _)
    (EllipticPairTopWeights.trace X a), ← Finset.sum_mul, cancellation, zero_mul]

end AxiomaticGW.GKM.EllipticPairTopIntegral
