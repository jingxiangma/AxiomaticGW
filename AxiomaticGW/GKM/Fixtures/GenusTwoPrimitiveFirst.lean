/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoCotangentBaseChange
public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticGeometry
public import AxiomaticGW.GW.Descendants.CurveClassImport

/-! # The first one-marked genus-two descendant at a primitive curve

The unique positive tail leaves a degree-zero primary on the genus-two component.
Its integral vanishes because the only graph component of curve codimension four
vanishes. Only the stable-curve classes need a grading in this argument.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitiveFirst

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open GenusTwoLocalizationClass (stable)
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open GenusTwoClassicalComparison (graph component_eq_source sourceComponent PacketRelations)
open AdmcyclesHodgeStrataNormalization (rawComponent_mem_degree)
open CurveClassCohFT (reduce reduceWith transferPower)

variable (X : SurfaceTarget) (d : Direction X)
    {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (a : Index X → Coefficient)

/-- For an imported curve-class theory, only the primary at the actual attached state
has to integrate to zero. The two-point operator itself can be arbitrary. -/
theorem descendant_eq_ancestor
    (hzero : I.integrate 2 (Fin 1) (stable 1)
      (F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ cal 1 (generator X d) a)) = 0) :
    reduce X.effective F cal P I 2 (stable 1) Finset.univ.toList (generator X d)
        1 0 (fun _ ↦ a) =
      F.ancestor P I 2 (Fin 1) (stable 1) (generator X d) 1 (fun _ ↦ a) := by
  have upd {W : Type} (v w : W) : Function.update (fun _ : Fin 1 ↦ v) 0 w = fun _ ↦ w := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  let tail (b : X.Curve × X.Curve) :=
    F.ancestor P I 2 (Fin 1) (stable 1) b.1 0 (fun _ ↦ cal 1 b.2 a)
  have ht : (∑ b : ↥(X.effective.positiveTailSplittings (generator X d)), tail b.val) =
      tail (0, generator X d) := by
    rw [Finset.sum_coe_sort, PrimitiveElliptic.tail_splittings d, Finset.sum_singleton]
  have hz : tail (0, generator X d) = 0 := by
    change I.integrate 2 (Fin 1) (stable 1)
      (F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ cal 1 (generator X d) a) *
        P.monomial 2 _ (stable 1) (fun _ ↦ 0)) = 0
    rw [PsiClasses.monomial_zero, mul_one, hzero]
  simp only [reduce, Finset.univ_unique, Fin.default_eq_zero, Finset.toList_singleton,
    reduceWith, transferPower, Pi.zero_def, upd, zero_add]
  change _ + ∑ b : ↥(X.effective.positiveTailSplittings (generator X d)), tail b.val = _
  rw [ht, hz, add_zero]
  rfl

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    (Z : StrataRealization CQ 2 (Fin 1)) (hZ : PacketRelations Z.map)
    (L : GenusTwoCotangentBaseChange.Comparison PQ IQ P I)

include hZ in
/-- Primary vanishing for every fixed-point insertion in the rational graph after
extension to the torus character field. -/
theorem primary_zero (v : Index X → Coefficient) :
    I.integrate 2 (Fin 1) (stable 1) (L.lift (graph Z.map X v)) = 0 := by
  rw [graph, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : k = 4
  · subst k
    change I.integrate 2 (Fin 1) (stable 1)
      (L.lift (GenusTwoClassicalQuartic.graph X i Z.map v)) = 0
    rw [GenusTwoClassicalQuartic.graph_zero _ _ _ _ hZ.quartic, map_zero, map_zero]
  rw [component_eq_source Z.map X i v hZ, sourceComponent, map_sum, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hdim : k.val ≠ StableArity.dimension 2 (Fin 1) := by
    change k.val ≠ 4
    exact fun h ↦ hk (Fin.ext h)
  rw [L.trace_tmul, IQ.integrate_of_degree_ne 2 _ (stable 1) _ _
    (Z.map_mem_degree (rawComponent_mem_degree r s k)) hdim, Rat.cast_zero, mul_zero]

include hZ in
/-- Identifying the attached primary with the classical graph leaves only the integrated
positive class against the stable-curve cotangent line, for any of the six generators. -/
theorem descendant_eq_integral
    (hclass : F.omega 2 (Fin 1) (stable 1) 0 (fun _ ↦ cal 1 (generator X d) a) =
      L.lift (graph Z.map X ((request X).restrictions *ᵥ cal 1 (generator X d) a))) :
    reduce X.effective F cal P I 2 (stable 1) Finset.univ.toList (generator X d)
        1 0 (fun _ ↦ a) =
      I.integrate 2 (Fin 1) (stable 1)
        (F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) *
          P.psi 2 (Fin 1) (stable 1) 0) := by
  rw [descendant_eq_ancestor X d F P I cal a (by rw [hclass, primary_zero X P I Z hZ L])]
  change I.integrate 2 (Fin 1) (stable 1)
    (F.omega 2 (Fin 1) (stable 1) (generator X d) (fun _ ↦ a) * P.monomial 2 _ (stable 1) 1) = _
  rw [PsiClasses.monomial, Fin.prod_univ_one, Pi.one_apply, pow_one]

end AxiomaticGW.GKM.GenusTwoPrimitiveFirst
