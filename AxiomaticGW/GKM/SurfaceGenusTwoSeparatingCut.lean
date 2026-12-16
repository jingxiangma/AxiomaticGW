/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceGenusTwoSeparatingWeights
public import AxiomaticGW.GKM.GiventalActionTensor

/-! # The unmarked genus-two separating cut

Each one-point elliptic component has fundamental and cotangent terms.
Reduction against arbitrary additive functionals keeps the moving inverse
metric inside the Novikov product until both factors have been assembled.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open TautologicalStratum GiventalNovikovJet GiventalNovikovEdge
open GiventalGenusTwoSeparating GiventalNodeFactorization GiventalEllipticTwoFrame
open scoped TensorProduct

variable {K : Type*} [CommRing K]

private theorem pair_cut {A H S : Type*} [CommRing A] [CommRing H] [Algebra K H]
    (s : Finset S) (X Y : S → A) (Z : S → H) (ξ : H) (e w : A) (out : A →+ K)
    (left : ∀ t : A →+ K, ∑ x ∈ s, t (X x) • Z x = t 1 • (1 : H) + t e • ξ)
    (right : ∀ t : A →+ K, ∑ y ∈ s, t (Y y) • Z y = t 1 • (1 : H) + t e • ξ) :
    ∑ x ∈ s, ∑ y ∈ s, out (w * (X x * Y y)) • (Z x ⊗ₜ[K] Z y) =
      out w • ((1 : H) ⊗ₜ[K] (1 : H)) +
      out (w * e) • (ξ ⊗ₜ[K] (1 : H) + (1 : H) ⊗ₜ[K] ξ) +
      out (w * e ^ 2) • (ξ ⊗ₜ[K] ξ) := by
  have l (r : A) (v : H) : (∑ x ∈ s, out (r * X x) • (Z x ⊗ₜ[K] v)) =
      out r • ((1 : H) ⊗ₜ[K] v) + out (r * e) • (ξ ⊗ₜ[K] v) := by
    have eq := congrArg (fun z ↦ z ⊗ₜ[K] v) (left (out.comp (.mulLeft r)))
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_one,
      TensorProduct.sum_tmul, TensorProduct.add_tmul, TensorProduct.smul_tmul'] using eq
  have r (x : S) : (∑ y ∈ s, out (w * (X x * Y y)) • (Z x ⊗ₜ[K] Z y)) =
      out (w * X x) • (Z x ⊗ₜ[K] (1 : H)) + out (w * e * X x) • (Z x ⊗ₜ[K] ξ) := by
    have eq := congrArg (fun z ↦ Z x ⊗ₜ[K] z) (right (out.comp (.mulLeft (w * X x))))
    rw [mul_right_comm w e]
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_one, mul_assoc,
      TensorProduct.tmul_sum, TensorProduct.tmul_add, TensorProduct.tmul_smul] using eq
  simp only [r, Finset.sum_add_distrib, l]
  simp only [smul_add, pow_two, mul_assoc, add_assoc]

variable {B ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}
    (c : Certified D E n g h R T) (hn : 1 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    (V : StrataRealization C 1 (Option (Fin 0))) (ξ : C.H 1 (Option (Fin 0)))
    (hV : V.map (StrataModule.basis (fundamental 1 _ handleStable)) = 1)
    (hκ : V.map (StrataModule.basis (kappaGenerator 1 _ handleStable 1)) = ξ)
    (hψ : V.map (StrataModule.basis (oneVertex 1 _ handleStable 0 (Pi.single none 1))) = ξ)
    (hloop : V.map (StrataModule.basis
      (loop (StableArity.double_option_iff.mpr handleStable)).stratum) = (24 : ℕ) • ξ)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra

include hn hV hκ hψ hloop

/-- The complete elliptic sum with a fixed idempotent at the node reduces
to two terms under any additive extraction of the curve coefficients. -/
theorem genusTwo_flag (a : Fin 0 → ι → NovikovSeries D K) (i : ι)
    {dec : DecidableEq (Option (Fin 0))} (out : Coefficients D K E →+ K) :
    (∑ x ∈ @boundedStrata (Option (Fin 0)) _ dec 1 n,
      out ((factors c).stratumCoefficient x (insertFlag i a)) • V.map (StrataModule.basis x)) =
      out 1 • (1 : C.H 1 (Option (Fin 0))) +
      out (elliptic ((R 1).map (project D E)) i) • ξ := by
  rw [show dec = Option.instDecidableEq from Subsingleton.elim _ _, handle_sum hn]
  · rw [hV, hκ, hψ, hloop, fundamental_weight, ← elliptic_weight c hn a i, map_add,
      map_add, map_nsmul, add_smul, add_smul, smul_comm, ← smul_assoc]
    simp only [add_assoc]
  · intro x hx
    have high : StableArity.dimension 1 (Option (Fin 0)) < x.codimension := by
      simpa only [StableArity.dimension, Fintype.card_option, Fintype.card_fin] using hx
    rw [C.eq_zero_of_dimension_lt 1 _ handleStable _ _ (V.map_basis_degree x) high, smul_zero]

/-- On the ordered elliptic components the full cut contracts the two
elliptic corrections with a single copy of the moving inverse metric. -/
theorem genusTwo_cut (a b : Fin 0 → ι → NovikovSeries D K) :
    separatingCut c β hb V V a b =
      coeffAt ⟨β, hb⟩ (∑ i, project D E (h i)) •
        ((1 : C.H 1 (Option (Fin 0))) ⊗ₜ[K] (1 : C.H 1 (Option (Fin 0)))) +
      coeffAt ⟨β, hb⟩ (∑ i, project D E (h i) * elliptic ((R 1).map (project D E)) i) •
        (ξ ⊗ₜ[K] (1 : C.H 1 (Option (Fin 0))) + (1 : C.H 1 (Option (Fin 0))) ⊗ₜ[K] ξ) +
      coeffAt ⟨β, hb⟩ (∑ i, project D E (h i) * elliptic ((R 1).map (project D E)) i ^ 2) •
        (ξ ⊗ₜ[K] ξ) := by
  classical
  let out := (coeffAtLinear (K := K) (D := D) ⟨β, hb⟩).toAddMonoidHom
  have m (x : ι → Coefficients D K E) :
      coeffAt ⟨β, hb⟩ (∑ i, x i) = ∑ i, out (x i) := map_sum out x Finset.univ
  simp only [separatingCut, m, Finset.sum_smul, ← Finset.sum_add_distrib]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact pair_cut _ _ _ _ _ _ _ out (genusTwo_flag c hn V ξ hV hκ hψ hloop a i)
    (genusTwo_flag c hn V ξ hV hκ hψ hloop b i)

end AxiomaticGW.GKM.GiventalNovikovGraphAction
