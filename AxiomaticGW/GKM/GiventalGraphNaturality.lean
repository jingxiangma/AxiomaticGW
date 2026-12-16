/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum
public import AxiomaticGW.Tautological.RelabelRealization

/-! # Relabelling the complete Givental graph expression

External labels reindex both the psi powers and the supplied insertions.
Graph automorphism orders and the full colour sums are preserved. Relabelling
of individual raw strata then gives naturality of the complete realized class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors

variable {K ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι]
variable {S T : Type} [Fintype S] [Fintype T] {N g : ℕ}

omit [Algebra ℚ K] [Fintype ι] in
/-- Each fixed colouring has the same amplitude after relabelling its external markings. -/
theorem colored_relabel (J : Factors N K ι W) (G : DecoratedStableGraph S) (e : S ≃ T)
    (c : Fin G.graph.vertexCount → ι) (a : T → W) :
    J.colored (G.relabel e) c a = J.colored G c (a ∘ e) := by
  unfold colored
  apply congrArg (fun b ↦ _ * b * _)
  apply Fintype.prod_equiv e.symm
  intro t
  change J.leg (G.legPsiPower (e.symm t)) (c (G.graph.legVertex (e.symm t))) (a t) =
    J.leg _ _ (a (e (e.symm t)))
  rw [Equiv.apply_symm_apply]

/-- The complete colour sum, including its decorated automorphism weight, preserves labels. -/
theorem coefficient_relabel (J : Factors N K ι W) (G : DecoratedStableGraph S)
    (e : S ≃ T) (a : T → W) : J.coefficient (G.relabel e) a = J.coefficient G (a ∘ e) := by
  unfold coefficient
  rw [G.relabel_automorphismCount]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun c _ ↦ J.colored_relabel G e c a)

theorem stratumCoefficient_relabel (J : Factors N K ι W) (x : TautologicalStratum g S)
    (e : S ≃ T) (a : T → W) :
    J.stratumCoefficient (x.relabel e) a = J.stratumCoefficient x (a ∘ e) := by
  induction x using Quotient.inductionOn with
  | h G =>
    change (if (G.1.relabel e).codimension ≤ N then _ else _) =
      (if G.1.codimension ≤ N then _ else _)
    rw [G.1.relabel_codimension, J.coefficient_relabel]

private def relabelEquiv (e : S ≃ T) : TautologicalStratum g S ≃ TautologicalStratum g T where
  toFun x := x.relabel e
  invFun x := x.relabel e.symm
  left_inv x := by
    change (x.relabel e).relabel e.symm = x
    rw [TautologicalStratum.relabel_trans, Equiv.self_trans_symm, TautologicalStratum.relabel_refl]
  right_inv x := by
    change (x.relabel e.symm).relabel e = x
    rw [TautologicalStratum.relabel_trans, Equiv.symm_trans_self, TautologicalStratum.relabel_refl]

/-- Renaming the output curve class commutes with the full bounded graph expression,
for any coefficient extraction and any raw-stratum realizations compatible with relabelling. -/
theorem graphClass_relabel {L : Type*} [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}
    (J : Factors N K ι W) (out : K → L) (Z : StrataRealization C g S)
    (Z' : StrataRealization C g T) (hS : StableArity g S) (hT : StableArity g T)
    (e : S ≃ T) (hZ : Z.RelabelCompatible Z' hS hT e) (a : T → W) :
    C.rename g S T hS hT e (J.graphClass out g Z (a ∘ e)) = J.graphClass out g Z' a := by
  classical
  unfold graphClass
  rw [map_sum]
  apply Finset.sum_equiv (relabelEquiv e)
  · intro x
    simp only [TautologicalStratum.mem_boundedStrata, relabelEquiv, Equiv.coe_fn_mk,
      TautologicalStratum.relabel_codimension]
  · intro x _
    change C.rename g S T hS hT e (_ • _) = out (J.stratumCoefficient (x.relabel e) a) • _
    rw [map_smul, J.stratumCoefficient_relabel]
    exact congrArg (_ • ·) (hZ x).symm

/-- Pairing the complete graph class against any transported cohomology insertion
gives the same correlator after relabelling the marked inputs. -/
theorem integrate_graphClass_relabel {L : Type*} [CommRing L] [Algebra ℚ L]
    {C : StableCurveCohomology L} (I : StableCurveIntegration C)
    (J : Factors N K ι W) (out : K → L) (Z : StrataRealization C g S)
    (Z' : StrataRealization C g T) (hS : StableArity g S) (hT : StableArity g T)
    (e : S ≃ T) (hZ : Z.RelabelCompatible Z' hS hT e) (a : T → W) (w : C.H g S) :
    I.integrate g T hT (C.rename g S T hS hT e w * J.graphClass out g Z' a) =
      I.integrate g S hS (w * J.graphClass out g Z (a ∘ e)) := by
  rw [← J.graphClass_relabel out Z Z' hS hT e hZ a, ← map_mul, I.integrate_rename]

end AxiomaticGW.GKM.GiventalGraphAction.Factors
