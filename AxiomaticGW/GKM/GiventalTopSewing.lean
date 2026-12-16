/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTopPairing
public import AxiomaticGW.GKM.GiventalDimensionOneSewing
public import AxiomaticGW.CohFT.TensorDegreeProduct
public import AxiomaticGW.CohFT.SeparatingPushforward

/-! # Top-degree boundary tests for a moving surface packet

Multiplication on the normalization by a top-degree test kills the pullbacks
of all positive-codimension summands. The complete surface graph therefore
recovers the sewn topological theory at the full curve coefficient. Both branches of a handle
are ordered, and the separating test may be any tensor of total top degree.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open scoped TensorProduct

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q eta : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q eta u) (c : GiventalNovikovJet.Certified D E N m v R T)
    (β : B) (hb : β ∈ D.bounded E) {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    {g h : ℕ} {S V : Type} [Fintype S] [Fintype V]

local instance topSewingAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

private theorem pullback_mul_top {A : Type*} [CommRing A] [Algebra K A]
    (s : StableArity g S) (Z : StrataRealization C g S)
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (a : S → ι → NovikovSeries D K) (f : C.H g S →ₐ[K] A) (x : A)
    (kill : ∀ d > 0, ∀ y ∈ (C.H g S).degree d, f y * x = 0) :
    f (frame.surfaceClass c β hb g Z a) * x =
      coeffAt ⟨β, hb⟩ ((topological c).omega g S s
        (fun l ↦ frame.basisEquiv (fun i ↦ project D E (a l i)))) • x := by
  have h := (factors c).map_graphClass_fundamental (coeffAt ⟨β, hb⟩) s Z hz
    (fun l ↦ P *ᵥ a l) ((LinearMap.mulRight K x).comp f.toLinearMap) kill
  rw [fundamental_eq_topological] at h
  simpa only [surfaceClass, graphClass, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, map_one, one_mul, ← frame.restrict_project] using h

/-- With a top-degree test on the space carrying the new marking, inserting
the submitted surface unit agrees in cohomology with forgetful pullback. -/
theorem unit_mul_top (s : StableArity g S)
    (Z : StrataRealization C g S) (Z' : StrataRealization C g (Option S))
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (hz' : Z'.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s.option)) = 1)
    (a : S → ι → NovikovSeries D K) (x : C.H g (Option S))
    (hx : x ∈ (C.H g (Option S)).degree (StableArity.dimension g (Option S))) :
    frame.surfaceClass c β hb g Z' (Option.elim' u a) * x =
      C.forget g S s (frame.surfaceClass c β hb g Z a) * x := by
  have kill : ∀ d > 0, ∀ y ∈ (C.H g S).degree d, C.forget g S s y * x = 0 := by
    intro d hd y hy
    exact C.eq_zero_of_dimension_lt _ _ s.option _ _
      (SetLike.mul_mem_graded (C.forget_degree _ _ s d y hy) hx) (by omega)
  rw [pullback_mul_top frame c β hb s Z hz a (C.forget g S s) x kill,
    surfaceClass, graphClass_mul_top c β hb s.option Z' hz' _ _ hx]
  have hu : (fun l i ↦ project D E ((P *ᵥ Option.elim' u a l) i)) =
      (fun | none => (topological c).unit | some l => fun i ↦ project D E ((P *ᵥ a l) i)) := by
    funext l
    cases l with
    | none => exact (frame.restrict_project u).trans frame.unit_eq
    | some l => rfl
  rw [hu]
  simp_rw [← frame.restrict_project]
  exact congrArg (fun w ↦ coeffAt ⟨β, hb⟩ w • x)
    ((topological c).unit_insert g S s (fun l i ↦ project D E ((P *ᵥ a l) i)))

/-- The product on the geometric separating normalization is the ordered
topological contraction times the original test class. -/
theorem separating_mul_top (s : StableArity g (Option S)) (t : StableArity h (Option V))
    (Z : StrataRealization C (g + h) (S ⊕ V))
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ (s.separating t))) = 1)
    (a : S ⊕ V → ι → NovikovSeries D K) (x : C.H g (Option S) ⊗[K] C.H h (Option V))
    (hx : x ∈ tensorDegree (C.H g (Option S)) (C.H h (Option V))
      (StableArity.dimension g (Option S) + StableArity.dimension h (Option V))) :
    C.separating g h S V s t (frame.surfaceClass c β hb (g + h) Z a) * x =
      coeffAt ⟨β, hb⟩ (((topological c).pairing.pairContract
        ((topological c).omega g (Option S) s) ((topological c).omega h (Option V) t))
        (fun l ↦ frame.basisEquiv (fun i ↦ project D E (a l i)))) • x := by
  rw [(topological c).separating g h S V s t]
  apply pullback_mul_top
  · exact hz
  · intro d hd y hy
    exact GiventalDimensionOneSewing.tensor_zero_above_dimensions s t (by omega)
      (mul_mem_tensorDegree _ _ (C.separating_degree g h S V s t d y hy) hx)

/-- The product on the ordered handle normalization contracts the two distinct
node slots in the quotient before taking the requested full curve coefficient. -/
theorem handle_mul_top (s : StableArity (g + 1) S) (Z : StrataRealization C (g + 1) S)
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (a : S → ι → NovikovSeries D K) (x : C.H g (Option (Option S)))
    (hx : x ∈ (C.H g (Option (Option S))).degree (StableArity.dimension g (Option (Option S)))) :
    C.nonseparating g S s (frame.surfaceClass c β hb (g + 1) Z a) * x =
      coeffAt ⟨β, hb⟩ (((topological c).pairing.selfContract
        ((topological c).omega g (S ⊕ Fin 2) (StableArity.sum_fin_two_iff.mpr s)))
        (fun l ↦ frame.basisEquiv (fun i ↦ project D E (a l i)))) • x := by
  rw [(topological c).nonseparating g S s]
  apply pullback_mul_top
  · exact hz
  · intro d hd y hy
    exact C.eq_zero_of_dimension_lt _ _ (StableArity.double_option_iff.mpr s) _ _
      (SetLike.mul_mem_graded (C.nonseparating_degree _ _ s d y hy) hx) (by omega)

/-- Inserting the submitted moving unit and forgetting its marking agree against
every top-degree test on the space carrying that marking. -/
theorem unit_top_pairing (s : StableArity g S)
    (Z : StrataRealization C g S) (Z' : StrataRealization C g (Option S))
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (hz' : Z'.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s.option)) = 1)
    (a : S → ι → NovikovSeries D K) (x : C.H g (Option S))
    (hx : x ∈ (C.H g (Option S)).degree (StableArity.dimension g (Option S))) :
    I.integrate g _ s.option
        (frame.surfaceClass c β hb g Z' (Option.elim' u a) * x) =
      I.integrate g _ s.option (C.forget g S s (frame.surfaceClass c β hb g Z a) * x) := by
  rw [unit_mul_top frame c β hb s Z Z' hz hz' a x hx]

/-- Pairing the geometric separating pullback with a top-degree test equals the
ordered contraction of the two lower topological correlators in the Novikov quotient. -/
theorem separating_top_pairing (s : StableArity g (Option S)) (t : StableArity h (Option V))
    (Z : StrataRealization C (g + h) (S ⊕ V))
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ (s.separating t))) = 1)
    (a : S ⊕ V → ι → NovikovSeries D K) (x : C.H g (Option S) ⊗[K] C.H h (Option V))
    (hx : x ∈ tensorDegree (C.H g (Option S)) (C.H h (Option V))
      (StableArity.dimension g (Option S) + StableArity.dimension h (Option V))) :
    I.tensorIntegral g h _ _ s t (C.separating g h S V s t
      (frame.surfaceClass c β hb (g + h) Z a) * x) =
      coeffAt ⟨β, hb⟩ (((topological c).pairing.pairContract
        ((topological c).omega g (Option S) s) ((topological c).omega h (Option V) t))
        (fun l ↦ frame.basisEquiv (fun i ↦ project D E (a l i)))) *
        I.tensorIntegral g h _ _ s t x := by
  rw [separating_mul_top frame c β hb s t Z hz a x hx, map_smul, smul_eq_mul]

/-- On an ordered handle normalization the lower topological correlator contracts
its two distinct node slots before the requested curve coefficient is extracted. -/
theorem handle_top_pairing (s : StableArity (g + 1) S)
    (Z : StrataRealization C (g + 1) S)
    (hz : Z.map (StrataModule.basis (TautologicalStratum.fundamental _ _ s)) = 1)
    (a : S → ι → NovikovSeries D K) (x : C.H g (Option (Option S)))
    (hx : x ∈ (C.H g (Option (Option S))).degree (StableArity.dimension g (Option (Option S)))) :
    I.integrate g _ (StableArity.double_option_iff.mpr s)
        (C.nonseparating g S s (frame.surfaceClass c β hb (g + 1) Z a) * x) =
      coeffAt ⟨β, hb⟩ (((topological c).pairing.selfContract
        ((topological c).omega g (S ⊕ Fin 2) (StableArity.sum_fin_two_iff.mpr s)))
        (fun l ↦ frame.basisEquiv (fun i ↦ project D E (a l i)))) *
        I.integrate g _ (StableArity.double_option_iff.mpr s) x := by
  rw [handle_mul_top frame c β hb s Z hz a x hx, map_smul, smul_eq_mul]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
