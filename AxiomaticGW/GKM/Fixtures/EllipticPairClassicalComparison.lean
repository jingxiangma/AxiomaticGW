/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairBernoulliDivisors
public import AxiomaticGW.GKM.Fixtures.EllipticPairClassicalTop
public import AxiomaticGW.GKM.Fixtures.EllipticPairDivisorGeometry
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing

/-! # Positive cotangent tests of the classical elliptic graph

The three top tests see only the fundamental term. A single marked
cotangent sees the two smooth leg terms, the kappa term and the two
boundary divisors. The raw loop has ordered branches, so its integral
against either cotangent is one before division by the symmetry factor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairClassicalComparison

open EquivariantCoefficients TautologicalStratum GiventalEllipticTwoFrame
open EllipticPairVolumes (Geometry ellipticBoundary moment)
open GenusOnePsi (stableArity)
open BlowupQuantumIdempotents (Index)

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    (L : Geometry U F N P) (Z : StrataRealization C 1 (Fin 2))

/-- Geometric images of the six strata of codimension at most one.
The ordering of the branches is retained in the nonseparating push. -/
structure Realization (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Z : StrataRealization C 1 (Fin 2)) :
    Prop where
  fundamental : Z.map (StrataModule.basis (TautologicalStratum.fundamental 1 _ stable)) = 1
  kappa : Z.map (StrataModule.basis (kappaGenerator 1 _ stable 1)) = P.kappa U 1 _ stable 1
  cotangent (i : Fin 2) : Z.map (StrataModule.basis (psi i)) = P.psi 1 _ stable i
  loop : Z.map (StrataModule.basis irreducible) = N.push 0 (Fin 2) stable 1
  separating : Z.map (StrataModule.basis tail) =
    C.rename 1 _ _ (handleStable.separating StableArity.zero_option_fin_two) stable
      (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
      (F.push 1 0 (Fin 0) (Fin 2) handleStable StableArity.zero_option_fin_two 1)

/-- The geometric sewing data realize the fundamental class, forgotten
cotangent, both marked legs and both labelled gluings on the elliptic curve. -/
theorem Realization.of_operations {Z : StrataRealization C 1 (Fin 2)}
    {V : StrataRealization C 0 (Fin 4)} (G : GiventalEllipticTwoGeometricSewing.Geometry Z V) :
    Realization G.forget G.sep G.irr G.psi Z := by
  refine ⟨G.elliptic_one, ?_, ?_, ?_, ?_⟩
  · exact Z.map_kappaGenerator G.ellipticNew G.forget G.psi stable 1 G.elliptic_kappa
      G.elliptic_new_psi G.elliptic_new_one
  · intro i
    have eq := Z.map_addLegPsi_single G.psi stable G.elliptic_psi
      (TautologicalStratum.fundamental 1 _ stable) i 1
    rw [G.elliptic_one, one_mul, pow_one] at eq
    simpa only [TautologicalStratum.fundamental, addLegPsi_oneVertex, ← Pi.zero_def,
      zero_add] using eq
  · change Z.map (StrataModule.basis
      (TautologicalStratum.fundamental 0 _
        (StableArity.double_option_iff.mpr stable)).nonseparating) = _
    rw [G.elliptic_irr, G.normalization_one]
  · rw [tail, G.elliptic_relabel]
    change C.rename 1 _ _ _ stable finSumFinEquiv (G.ellipticSplit.map
      (StrataModule.basis ((TautologicalStratum.fundamental 1 _ handleStable).separating
        (TautologicalStratum.fundamental 0 _ StableArity.zero_option_fin_two)))) = _
    rw [G.elliptic_sep, G.elliptic_component_one, G.rational_component_one]
    rfl

include L in
/-- Both cotangent self-pairings and the mixed pairing have the same volume. -/
theorem pair (i j : Fin 2) :
    I.integrate 1 _ stable (P.psi 1 _ stable j * P.psi 1 _ stable i) = 1 / 24 := by
  have h := EllipticPairVolumes.integral U F N P L stable
    (Pi.single j 1 + Pi.single i 1) 0 (by decide)
  simp only [P.monomial_add, P.monomial_single, pow_one, pow_zero, mul_one, moment,
    Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
    Fintype.card_fin, Nat.reduceLeDiff, Nat.reduceEqDiff, add_zero, true_and, false_and,
    Nat.reduceAdd, Nat.cast_one] at h
  exact h

include L in
/-- The loop has ordered flags, with the symmetry handled by its graph coefficient. -/
theorem ordered_loop (i : Fin 2) :
    I.integrate 1 _ stable (N.push 0 (Fin 2) stable 1 * P.psi 1 _ stable i) = 1 := by
  have h := EllipticPairVolumes.integral U F N P L stable (Pi.single i 1) 1 (by decide)
  simp only [P.monomial_single, pow_one, moment, Finset.sum_pi_single', Finset.mem_univ,
    Fintype.card_fin, Nat.reduceLeDiff, Nat.reduceEqDiff, true_and, false_and, Nat.reduceAdd,
    ↓reduceIte, Nat.cast_one, ellipticBoundary, mul_smul_comm, map_smul, smul_eq_mul] at h
  rw [mul_comm]
  exact mul_left_cancel₀ (by norm_num : (1 / 24 : Coefficient) ≠ 0) (h.trans (mul_one _).symm)

variable (X : SurfaceTarget) (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (R : Realization U F N P Z) (v : Fin 2 → Index X → Coefficient)

include L hL R in
/-- Both single-cotangent tests compare for arbitrary ordered fixed-point vectors. -/
theorem single (i : Fin 2) :
    I.integrate 1 _ stable (GiventalGraphAction.graphClass
      (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z v * P.psi 1 _ stable i) =
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable v *
      P.psi 1 _ stable i) := by
  have h := EllipticPairBernoulliDivisors.single_psi X 2 (v 0) (v 1) (by decide) Z P I i
    (by rw [R.kappa, EllipticPairDivisorGeometry.kappa_mul_psi U F N P L])
    (fun j ↦ by rw [R.cotangent, pair L i j])
    (by rw [R.loop, ordered_loop L])
    (by rw [R.separating, EllipticPairDivisorGeometry.tail_mul_psi F P])
  have hv : ![v 0, v 1] = v := by funext t; fin_cases t <;> rfl
  rw [hv] at h
  let d : Fin 2 → ℕ := Pi.single i 1
  have hodge := EllipticPairClassicalMoments.integral X L H hL (v 0) (v 1) (d 0) (d 1)
  have hi : ![d 0, d 1] = d := by
    funext t
    fin_cases t <;> rfl
  rw [hv, hi, ← Fin.sum_univ_two d] at hodge
  simp only [d, P.monomial_single, pow_one, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte] at hodge
  exact h.trans hodge.symm

include L hL R in
/-- All five nonconstant cotangent monomials of degree at most two.
For higher degrees the monomial already vanishes. -/
theorem positive (r s : ℕ) (hp : 0 < r + s) (hd : r + s ≤ 2) :
    I.integrate 1 _ stable (GiventalGraphAction.graphClass
      (ClassicalBernoulliLoop.certifiedJet X 2) 1 Z v * P.monomial 1 _ stable ![r, s]) =
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable v *
      P.monomial 1 _ stable ![r, s]) := by
  by_cases ht : r + s = 2
  · exact EllipticPairClassicalTop.comparison X L H hL Z R.fundamental v r s ht
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, ![r, s] = Pi.single i 1 := by
    rcases show (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  rw [hi, P.monomial_single, pow_one]
  exact single L Z X H hL R v i

end AxiomaticGW.GKM.EllipticPairClassicalComparison
