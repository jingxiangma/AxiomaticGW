/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalNodeFactorization

/-! # Sewing on zero-dimensional boundary sources

The ordered boundary pullback of the graph sum on the four-pointed rational
curve or the one-pointed elliptic curve kills every positive codimension by
gradedness. The fundamental coefficient is the moving topological field
theory over the bounded Novikov ring. Its metric contractions give the full
pulled-back classes, including every ordered splitting of the curve class. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDimensionOneSewing
open TautologicalStratum GiventalGraphAction GiventalNovikovJet GiventalNovikovGraphAction
open GiventalNovikovEdge
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {S T : Type} [Fintype S] [Fintype T] {l r : ℕ}

/-- Every homogeneous tensor above the sum of the dimensions of its two moduli spaces vanishes. -/
theorem tensor_zero_above_dimensions (s : StableArity l S) (t : StableArity r T) {d : ℕ}
    (hd : StableArity.dimension l S + StableArity.dimension r T < d)
    {x : C.H l S ⊗[K] C.H r T} (hx : x ∈ tensorDegree (C.H l S) (C.H r T) d) :
    x = 0 := by
  apply (Submodule.mem_bot K).mp
  refine (Submodule.span_le.mpr ?_) hx
  rintro _ ⟨i, j, a, b, hij, ha, hb, rfl⟩
  by_cases hi : StableArity.dimension l S < i
  · rw [C.eq_zero_of_dimension_lt l S s i a ha hi, TensorProduct.zero_tmul]
    exact Submodule.zero_mem _
  · have hj : StableArity.dimension r T < j := by omega
    rw [C.eq_zero_of_dimension_lt r T t j b hb hj, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _

variable {B I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {g h : I → NovikovSeries D K}
    {R : ℕ → Matrix I I (NovikovSeries D K)} {U : ℕ → I → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

section Realization
variable {L A : Type*} [CommRing L] [Algebra ℚ L] {M : StableCurveCohomology L}
    [CommRing A] [Algebra L A]

/-- After any algebraic restriction annihilating positive codimension, the entire graph
class is the unit multiple of its normalized fundamental coefficient. -/
theorem restrict_graphClass (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (s : StableArity l S) (Z : StrataRealization M l S)
    (hz : Z.map (StrataModule.basis (fundamental l S s)) = 1)
    (f : M.H l S →ₐ[L] A)
    (hf : ∀ d > 0, ∀ x ∈ (M.H l S).degree d, f x = 0) (a : S → I → NovikovSeries D K) :
    f ((factors c).graphClass out l Z a) =
      algebraMap L A (out ((topological c).omega l S s (fun x i ↦ project D E (a x i)))) := by
  classical
  unfold Factors.graphClass
  rw [map_sum, Finset.sum_eq_single (fundamental l S s)]
  · rw [map_smul, hz, map_one, fundamental_eq_topological, Algebra.smul_def, mul_one]
  · intro y _ hy
    have hd : 0 < y.codimension :=
      lt_of_not_ge fun h ↦ hy (Factors.eq_fundamental_of_codimension_zero s y h)
    rw [map_smul, hf _ hd _ (Z.map_basis_degree y), smul_zero]
  · intro hf
    exact (hf ((@mem_boundedStrata S _ (Classical.decEq _) _ _ _).mpr
      ((fundamental_codimension ..).trans_le (Nat.zero_le _)))).elim

/-- Restriction to an ordered separating boundary whose two components have dimension zero. -/
theorem separating (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (ds : StableArity.dimension l (Option S) = 0) (dt : StableArity.dimension r (Option T) = 0)
    (Z : StrataRealization M (l + r) (S ⊕ T))
    (hz : Z.map (StrataModule.basis (fundamental (l + r) (S ⊕ T) (s.separating t))) = 1)
    (a : S ⊕ T → I → NovikovSeries D K) :
    M.separating l r S T s t ((factors c).graphClass out (l + r) Z a) =
      algebraMap L _ (out (((topological c).pairing.pairContract
        ((topological c).omega l (Option S) s) ((topological c).omega r (Option T) t))
        (fun x i ↦ project D E (a x i)))) := by
  rw [(topological c).separating, restrict_graphClass c out (s.separating t) Z hz]
  intro d hd x hx
  apply tensor_zero_above_dimensions s t _ (M.separating_degree _ _ _ _ s t d x hx)
  simpa only [ds, dt, zero_add] using hd

/-- Restriction to the ordered irreducible boundary whose cut component has dimension zero. -/
theorem nonseparating (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (s : StableArity (l + 1) S) (ds : StableArity.dimension l (Option (Option S)) = 0)
    (Z : StrataRealization M (l + 1) S)
    (hz : Z.map (StrataModule.basis (fundamental (l + 1) S s)) = 1)
    (a : S → I → NovikovSeries D K) :
    M.nonseparating l S s ((factors c).graphClass out (l + 1) Z a) =
      algebraMap L _ (out (((topological c).pairing.selfContract
        ((topological c).omega l (S ⊕ Fin 2) (StableArity.sum_fin_two_iff.mpr s)))
        (fun x i ↦ project D E (a x i)))) := by
  rw [(topological c).nonseparating, restrict_graphClass c out s Z hz]
  intro d hd x hx
  apply M.eq_zero_of_dimension_lt l _ (StableArity.double_option_iff.mpr s) d _
    (M.nonseparating_degree l S s d x hx)
  rwa [ds]

/-- A zero-dimensional vertex realizes its entire graph sum as a multiple of the unit. -/
theorem vertex_class (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (s : StableArity l S) (ds : StableArity.dimension l S = 0)
    (Z : StrataRealization M l S) (hz : Z.map (StrataModule.basis (fundamental l S s)) = 1)
    (a : S → I → NovikovSeries D K) :
    (factors c).graphClass out l Z a =
      out ((topological c).omega l S s (fun x i ↦ project D E (a x i))) • (1 : M.H l S) := by
  rw [Algebra.smul_def, mul_one]
  apply restrict_graphClass c out s Z hz (AlgHom.id L (M.H l S))
  intro d hd x hx
  exact M.eq_zero_of_dimension_lt _ _ s d _ hx (ds ▸ hd)

end Realization

open GiventalNodeFactorization (insertFlag vertex_with_flag)

/-- The single marked elliptic component is stable. -/
theorem elliptic_stable : StableArity 1 (Fin 1) := by norm_num [StableArity]

variable {L : Type*} [CommRing L] [Algebra ℚ L] {M : StableCurveCohomology L}

/-- Four labelled points, with the first and second pair on their respective rational
components. Coefficient extraction follows the product of the moving inverse metric and
both cut three-point correlators. -/
theorem fourPoint_contraction (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (Z : StrataRealization M 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      StableArity.zero_option_fin_two StableArity.zero_option_fin_two))) = 1)
    (a : Fin 2 ⊕ Fin 2 → I → NovikovSeries D K) :
    M.separating 0 0 (Fin 2) (Fin 2) StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two ((factors c).graphClass out 0 Z a) =
      algebraMap L _ (out (∑ i, project D E (h i) *
        (topological c).omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two
          (insertFlag i (fun s j ↦ project D E (a (.inl s) j))) *
        (topological c).omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two
          (insertFlag i (fun s j ↦ project D E (a (.inr s) j))))) := by
  rw [separating c _ StableArity.zero_option_fin_two StableArity.zero_option_fin_two
    (by norm_num [StableArity.dimension]) (by norm_num [StableArity.dimension]) Z hz,
    (topological c).separating 0 0 _ _ StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two]
  apply congrArg (algebraMap L _)
  apply congrArg out
  change (FixedPointAlgebra.algebra c.inverseMetricUnit).correlator 0 _ _ = _
  rw [FixedPointTFT.correlator_eq]
  simp only [vertex_with_flag, pow_zero, mul_one, Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro i _
  change project D E (g i) * (_ * _) = _
  rw [← mul_assoc (project D E (h i)), (GiventalNovikovEdge.laws c).reciprocal i, one_mul]
  ring

/-- Pullback from the one-pointed elliptic curve to its ordered irreducible boundary.
Both flags carry the same idempotent and the moving inverse metric is used once. -/
theorem onePointElliptic_contraction (c : Certified D E N g h R U) (out : Coefficients D K E → L)
    (Z : StrataRealization M 1 (Fin 1))
    (hz : Z.map (StrataModule.basis (fundamental 1 _ elliptic_stable)) = 1)
    (a : Fin 1 → I → NovikovSeries D K) :
    M.nonseparating 0 (Fin 1) elliptic_stable ((factors c).graphClass out 1 Z a) =
      algebraMap L _ (out (∑ i, project D E (h i) *
        (topological c).omega 0 (Option (Option (Fin 1)))
          (StableArity.double_option_iff.mpr elliptic_stable)
          (insertFlag i (insertFlag i (fun s j ↦ project D E (a s j)))))) := by
  rw [nonseparating c _ elliptic_stable (by norm_num [StableArity.dimension]) Z hz,
    (topological c).nonseparating 0 _ elliptic_stable]
  apply congrArg (algebraMap L _)
  apply congrArg out
  change (FixedPointAlgebra.algebra c.inverseMetricUnit).correlator 1 _ _ = _
  rw [FixedPointTFT.correlator_eq]
  simp only [vertex_with_flag, pow_zero, pow_one, mul_one]
  simp only [Fintype.prod_option, insertFlag, Option.elim'_none, Option.elim'_some,
    Pi.single_eq_same, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  change project D E (g i) * project D E (h i) * _ = _
  ring

/-- Complete fixed-curve coefficient of the four-point separating restriction. -/
theorem fourPoint (c : Certified D E N g h R U) (β : B) (hβ : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      StableArity.zero_option_fin_two StableArity.zero_option_fin_two))) = 1)
    (a : Fin 2 ⊕ Fin 2 → I → NovikovSeries D K) :
    C.separating 0 0 (Fin 2) (Fin 2) StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two (graphClass c β hβ 0 Z a) =
      algebraMap K _ (coeffAt ⟨β, hβ⟩ (∑ i, project D E (h i) *
        (topological c).omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two
          (insertFlag i (fun s j ↦ project D E (a (.inl s) j))) *
        (topological c).omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two
          (insertFlag i (fun s j ↦ project D E (a (.inr s) j))))) :=
  fourPoint_contraction c (coeffAt ⟨β, hβ⟩) Z hz a

/-- Complete fixed-curve coefficient of the one-point elliptic restriction. -/
theorem onePointElliptic (c : Certified D E N g h R U) (β : B) (hβ : β ∈ D.bounded E)
    (Z : StrataRealization C 1 (Fin 1))
    (hz : Z.map (StrataModule.basis (fundamental 1 _ elliptic_stable)) = 1)
    (a : Fin 1 → I → NovikovSeries D K) :
    C.nonseparating 0 (Fin 1) elliptic_stable (graphClass c β hβ 1 Z a) =
      algebraMap K _ (coeffAt ⟨β, hβ⟩ (∑ i, project D E (h i) *
        (topological c).omega 0 (Option (Option (Fin 1)))
          (StableArity.double_option_iff.mpr elliptic_stable)
          (insertFlag i (insertFlag i (fun s j ↦ project D E (a s j)))))) :=
  onePointElliptic_contraction c (coeffAt ⟨β, hβ⟩) Z hz a

section MovingClasses
-- Use the project’s instance-search depth for the two scalar actions on the tensor product.
set_option maxSynthPendingDepth 3
variable {M : StableCurveCohomology (Coefficients D K E)}

omit [Fintype I] [Algebra ℚ K] [Fintype S] [DecidableEq B] in
private theorem project_flag (i : I) (a : S → I → NovikovSeries D K) :
    (fun s j ↦ project D E (insertFlag i a s j)) =
      insertFlag i (fun s j ↦ project D E (a s j)) := by
  funext s j
  cases s with
  | none =>
    simp only [insertFlag, Option.elim'_none, Pi.single_apply]
    split <;> simp only [map_zero, map_one]
  | some s => rfl

/-- The ordered four-point boundary of the moving graph class is a contraction of
the two full three-point graph classes in the cohomological tensor product. -/
theorem fourPoint_classes (c : Certified D E N g h R U)
    (Z : StrataRealization M 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      StableArity.zero_option_fin_two StableArity.zero_option_fin_two))) = 1)
    (V : StrataRealization M 0 (Option (Fin 2))) (hv : V.map (StrataModule.basis
      (fundamental 0 _ StableArity.zero_option_fin_two)) = 1)
    (a : Fin 2 ⊕ Fin 2 → I → NovikovSeries D K) :
    M.separating 0 0 (Fin 2) (Fin 2) StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two ((factors c).graphClass id 0 Z a) =
      ∑ i, project D E (h i) •
        (((factors c).graphClass id 0 V (insertFlag i (fun x ↦ a (.inl x)))) ⊗ₜ[Coefficients D K E]
          ((factors c).graphClass id 0 V (insertFlag i (fun y ↦ a (.inr y))))) := by
  rw [fourPoint_contraction c id Z hz]
  simp only [vertex_class c id StableArity.zero_option_fin_two
    (by norm_num [StableArity.dimension]) V hv, project_flag, id_eq, Algebra.algebraMap_eq_smul_one,
    Finset.sum_smul, TensorProduct.smul_tmul_smul,
    ← Algebra.TensorProduct.one_def, smul_smul, mul_assoc]

/-- The ordered elliptic boundary is the moving inverse-metric contraction of the
full three-point graph class at the two node flags. -/
theorem onePointElliptic_classes (c : Certified D E N g h R U)
    (Z : StrataRealization M 1 (Fin 1))
    (hz : Z.map (StrataModule.basis (fundamental 1 _ elliptic_stable)) = 1)
    (V : StrataRealization M 0 (Option (Option (Fin 1))))
    (hv : V.map (StrataModule.basis (fundamental 0 _
      (StableArity.double_option_iff.mpr elliptic_stable))) = 1)
    (a : Fin 1 → I → NovikovSeries D K) :
    M.nonseparating 0 (Fin 1) elliptic_stable ((factors c).graphClass id 1 Z a) =
      ∑ i, project D E (h i) • (factors c).graphClass id 0 V (insertFlag i (insertFlag i a)) := by
  rw [onePointElliptic_contraction c id Z hz]
  simp only [vertex_class c id (StableArity.double_option_iff.mpr elliptic_stable)
    (by norm_num [StableArity.dimension]) V hv, project_flag, id_eq, Algebra.algebraMap_eq_smul_one,
    Finset.sum_smul, smul_smul]

end MovingClasses
end AxiomaticGW.GKM.GiventalDimensionOneSewing
