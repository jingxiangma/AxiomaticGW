/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalFivePointTopIntegralVolumes
public import AxiomaticGW.GKM.GiventalFivePointTopFrame
import AxiomaticGW.GKM.GiventalBoundaryPrecision

/-! # The integral of a five-point graph action

Integration selects the codimension-two part of the finite graph sum.
Each coefficient is evaluated before multiplication by its raw volume,
so coefficient extraction need not preserve products.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalFivePointTopIntegral

open TautologicalStratum GiventalGraphAction GiventalFivePointTopFrame
open GiventalFivePointLabels (Marks total)
open GiventalFivePointVolumes (Operations smooth_kappa_two smooth_kappa_square smooth_mixed
  smooth_psi_square smooth_psi_pair)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {V : StrataRealization C 0 Marks} {W : StrataRealization C 0 (Option (Fin 3))}
    {T : StrataRealization C 0 (Option (Fin 2))} {Z : StrataRealization C 0 (Fin 5)}
    (G : GiventalFivePointGeometry.Geometry V W T)
    (vol : G.integration.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (rename : ∀ e : Marks ≃ Fin 5, V.RelabelCompatible Z total stable e)
    (B : Operations G.forget G.psi stable Z)

include vol rename B

/-- Integral of a graph action with an arbitrary coefficient evaluation. -/
theorem integrate_graph_map {A ι E : Type*} [CommRing A] [Algebra ℚ A] [Fintype ι]
    (J : Factors 2 A ι E) (out : A → K) (a : Fin 5 → E) :
    G.integration.integrate 0 _ stable (J.graphClass out 0 Z a) =
      weight (fun x ↦ out (J.stratumCoefficient x a)) := by
  have hdim : StableArity.dimension 0 (Fin 5) = 2 := by decide
  rw [GiventalBoundaryPrecision.map_sum_at J (le_refl 2) out Z a _
    (fun d hd x hx ↦ G.integration.integrate_of_degree_ne 0 _ stable d x hx (by omega))]
  rw [← Finset.sum_filter_of_ne (p := fun x : TautologicalStratum 0 (Fin 5) ↦
    x.codimension = 2) (by
      intro x _ h
      by_contra hx
      apply h
      rw [G.integration.integrate_of_degree_ne 0 _ stable _ _ (Z.map_basis_degree x)
        (by rwa [hdim]), smul_zero]), sum_frame]
  let L := geometry G vol
  have hs : Fintype.card (Fin 5) = 5 := by decide
  have pair (p : Pair) :
      G.integration.integrate 0 _ stable (Z.map (StrataModule.basis (doublePsi p))) = 2 :=
    smooth_psi_pair G.forget G.sep G.irr G.psi L stable hs B _ _
      ((labels p).injective.ne (by decide : (Sum.inr 0 : Marks) ≠ .inr 1))
  simp only [weight, kappaPsi, psiSq, smooth_kappa_two G.forget G.sep G.irr G.psi L stable hs B,
    smooth_kappa_square G.forget G.sep G.irr G.psi L stable hs B,
    smooth_mixed G.forget G.sep G.irr G.psi L stable hs B,
    smooth_psi_square G.forget G.sep G.irr G.psi L stable hs B, pair,
    onMain_integral G vol rename, onTail_integral G rename, tree_integral G vol rename,
    smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero]

/-- Specialization to graph coefficients in the ground algebra. -/
theorem integrate_graph {ι E : Type*} [Fintype ι] (J : Factors 2 K ι E) (a : Fin 5 → E) :
    G.integration.integrate 0 _ stable (J.graphClass id 0 Z a) =
      weight (fun x ↦ J.stratumCoefficient x a) :=
  integrate_graph_map G vol rename B J id a

end AxiomaticGW.GKM.GiventalFivePointTopIntegral
