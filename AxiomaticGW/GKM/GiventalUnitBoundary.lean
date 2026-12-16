/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalThreePoint
public import AxiomaticGW.Tautological.ForgetfulKappa

/-! # The flat unit in codimension one over a finite Novikov window

The translated corolla cancels the cotangent correction at the new unit.
Contracting a three-point rational tail with the constant sewing bivector
cancels the cotangent correction at an old marking. All factors multiply
before taking a curve coefficient.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalUnitBoundary
open Matrix GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K}

private theorem constant_entry (c : Certified D E N g h R T) (i j : ι) :
    project D E (R 0 i j) = if i = j then 1 else 0 :=
  (congrFun (congrFun (normalized c) i) j).trans (Matrix.one_apply ..)

private theorem unit_equation (c : Certified D E N g h R T) (n : ℕ) (hn : n ≤ N) (i : ι) :
    (∑ a ∈ Finset.range (n + 2), ∑ j, project D E (R a i j) * project D E (T (n+1-a) j)) =
      (∑ j, project D E (R n i j)) - (if n = 0 then 1 else 0) := by
  have he : project D E (∑ a ∈ Finset.range (n + 2), ∑ j, R a i j * T (n+1-a) j) =
      project D E ((∑ j, R n i j) - (if n = 0 then 1 else 0)) := by
    apply (quotient_eq_iff D E _ _).mpr
    intro β hβ
    change NovikovSeries.coeff D β (∑ a ∈ Finset.range (n + 2), ∑ j, R a i j * T (n+1-a) j) =
      NovikovSeries.coeff D β ((∑ j, R n i j) - (if n = 0 then 1 else 0))
    simp only [map_sum, map_sub]
    have ht := c.flatUnit ⟨n+1, by omega⟩ β hβ i
    change translationCoeff D R T (n+1) β i = translationRhs D R (n+1) β i at ht
    simp only [translationCoeff, productCoeff_eq, translationRhs] at ht
    by_cases hz : n = 0
    · simpa only [if_pos hz, hz, true_and, if_true, map_sum, map_sub, NovikovSeries.coeff_apply,
        coeff_one] using ht
    · simpa only [if_neg hz, hz, false_and, if_false, map_sum, map_sub, map_zero,
        NovikovSeries.coeff_apply] using ht
  simpa only [map_sum, map_mul, map_sub, apply_ite, map_one, map_zero] using he

/-- The two cotangent powers available at first order determine the first nonzero
translation from the actual submitted loop at every retained effective class. -/
theorem translation_two (c : Certified D E N g h R T) (hn : 1 ≤ N) (i : ι) :
    project D E (T 2 i) = ∑ j, project D E (R 1 i j) := by
  have t0 (j : ι) : project D E (T 0 j) = 0 := by
    rw [← map_zero (project D E)]
    exact (quotient_eq_iff D E _ _).mpr (c.translation_zero j)
  have t1 (j : ι) : project D E (T 1 j) = 0 := by
    simpa [Finset.sum_range_succ, constant_entry c, t0, ite_mul]
      using unit_equation c 0 (Nat.zero_le _) j
  simpa [Finset.sum_range_succ, constant_entry c, t0, t1, ite_mul]
    using unit_equation c 1 hn i

private theorem adjoint_one (c : Certified D E N g h R T) (hn : 1 ≤ N) (i j : ι) :
    project D E (g i) * project D E (R 1 i j) =
      project D E (R 1 j i) * project D E (g j) := by
  have hs := (laws c).symplectic ⟨1, by omega⟩ i j
  change (∑ a ∈ Finset.range 2, ∑ k, (-1 : Coefficients D K E)^a *
    project D E (R a k i) * project D E (g k) * project D E (R (1-a) k j)) = _ at hs
  simp [Finset.sum_range_succ, constant_entry c, ite_mul, mul_ite] at hs
  linear_combination hs

variable [Algebra ℚ K]
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The first inverse-loop leg acts by minus the linear positive-loop coefficient. -/
theorem leg_one (c : Certified D E N g h R T) (hn : 1 ≤ N) (i : ι)
    (a : ι → NovikovSeries D K) :
    (factors c).leg 1 i a = -(∑ j, project D E (R 1 i j) * project D E (a j)) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change project D E (h i) * ((-1)^1 * project D E (R 1 j i)) *
    project D E (g j) * project D E (a j) = _
  calc
    _ = -(project D E (h i) * (project D E (R 1 j i) * project D E (g j)) *
        project D E (a j)) := by ring
    _ = -(project D E (h i) * (project D E (g i) * project D E (R 1 i j)) *
        project D E (a j)) := by rw [adjoint_one c hn i j]
    _ = _ := by rw [← mul_assoc, (laws c).reciprocal, one_mul]

/-- A single forgotten marking of cotangent power two has κ₁ coefficient one. -/
theorem translation_kappa_one {A I : Type*} [CommRing A] [Algebra ℚ A]
    (t : ℕ → I → A) (i : I) :
    GiventalGraphAction.translation t i (Finsupp.single 1 1) = t 2 i :=
  GiventalGraphAction.translation_single_one t i

/-- At the unit, the first leg and the first translated vertex have opposite coefficients. -/
theorem new_mark (c : Certified D E N g h R T) (hn : 1 ≤ N) (genus : ℕ) (i : ι) :
    (factors c).vertex i genus 0 * (factors c).leg 1 i 1 +
      (factors c).vertex i genus (Finsupp.single 1 1) = 0 := by
  rw [leg_one c hn]
  simp only [factors, GiventalGraphAction.translation_zero, translation_kappa_one,
    Pi.one_apply, map_one, mul_one, translation_two c hn]
  ring

/-- Collision with an old marking transfers its inverse-leg coefficient of order `p+1`
to the edge with order `p` on the main component and order zero on the three-point tail. -/
theorem rational_tail_power (c : Certified D E N g h R T) (p : ℕ) (i : ι)
    (a : ι → NovikovSeries D K) :
    (factors c).leg (p+1) i a +
      ∑ j, (factors c).edge p 0 i j * (factors c).vertex j 0 0 * (factors c).leg 0 j a = 0 := by
  have edge_norm (j : ι) : (factors c).edge p 0 i j * (factors c).vertex j 0 0 =
      -inverseLeg D E g h R (p+1) i j := by
    change GiventalMetricEdge.edge _ _ _ p 0 i j * _ = _
    rw [GiventalMetricEdge.axis_right]
    simp [GiventalMetricEdge.numerator, factors, GiventalGraphAction.translation_zero,
      Matrix.map_apply, constant_entry c, inverseLeg, mul_ite, mul_assoc]
    linear_combination ((-1 : Coefficients D K E)^(p+1) * project D E (h i) *
      project D E (R (p+1) j i) * project D E (g j)) * (laws c).reciprocal j
  simp only [edge_norm, leg_zero c]
  change (∑ j, inverseLeg D E g h R (p+1) i j * project D E (a j)) + _ = _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by ring

/-- The coefficient of the node from an old marking colliding with the forgotten unit,
after contracting the three-point tail metric, cancels the first old-leg coefficient. -/
theorem rational_tail_cancellation (c : Certified D E N g h R T) (i : ι)
    (a : ι → NovikovSeries D K) :
    (factors c).leg 1 i a +
      ∑ j, (factors c).edge 0 0 i j * (factors c).vertex j 0 0 * (factors c).leg 0 j a = 0 :=
  rational_tail_power c 0 i a

section Corolla
open GiventalGraphAction
variable {S : Type} [Fintype S]

/-- The coefficient of any supported decorated corolla is the one-colour sum.
Its markings are labelled and it has no edges, so its automorphism group is trivial. -/
theorem corolla_coefficient {A I W : Type*} [CommRing A] [Algebra ℚ A] [Fintype I]
    (J : Factors N A I W) (genus : ℕ) (st : StableArity genus S)
    (κ : ℕ+ →₀ ℕ) (p : S → ℕ) (hd : kappaDegree κ + ∑ s, p s ≤ N) (a : S → W) :
    J.stratumCoefficient (TautologicalStratum.oneVertex genus S st κ p) a =
      ∑ i, J.vertex i genus κ * ∏ s, J.leg (p s) i (a s) := by
  have h := (DecoratedStableGraph.oneVertex_codimension genus S st κ p).trans_le hd
  change (if _ then J.coefficient (DecoratedStableGraph.oneVertex genus S st κ p) a else 0) = _
  rw [if_pos h, J.oneVertex_coefficient]

/-- Adding the new unit without a cotangent power preserves every retained corolla
coefficient, including the old κ and ψ terms in the forgetful identities. -/
theorem corolla_unit_zero (c : Certified D E N g h R T) (genus : ℕ)
    (st : StableArity genus S) (κ : ℕ+ →₀ ℕ) (p : S → ℕ)
    (hd : kappaDegree κ + ∑ s, p s ≤ N) (a : S → ι → NovikovSeries D K) :
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus (Option S) st.option κ
      (fun s ↦ Option.elim s 0 p)) (fun s ↦ Option.elim s 1 a) =
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st κ p) a := by
  rw [corolla_coefficient, corolla_coefficient _ _ _ _ _ hd]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.prod_option]
    dsimp only [Option.elim]
    rw [leg_zero c, Pi.one_apply, map_one, one_mul]
  · simpa only [Fintype.sum_option, Option.elim, zero_add] using hd

/-- At every stable genus and for every collection of moving states, the actual
corolla with a unit carrying one ψ upstairs cancels the actual κ₁ corolla downstairs. -/
theorem corolla_unit_cancellation (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (genus : ℕ) (st : StableArity genus S) (a : S → ι → NovikovSeries D K) :
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus (Option S) st.option
      0 (fun s ↦ Option.elim s 1 (fun _ ↦ 0))) (fun s ↦ Option.elim s 1 a) +
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st
      (Finsupp.single 1 1) (fun _ ↦ 0)) a = 0 := by
  rw [corolla_coefficient, corolla_coefficient, ← Finset.sum_add_distrib]
  · apply Finset.sum_eq_zero
    intro i _
    rw [Fintype.prod_option]
    dsimp only [Option.elim]
    rw [← mul_assoc, ← add_mul, new_mark c hn, zero_mul]
  · simpa [kappaDegree] using hn
  · simpa [kappaDegree, Fintype.sum_option] using hn

/-- The old ψ coefficient used by the pullback is exactly the labelled stratum
coefficient, with all other markings undecorated. -/
theorem old_psi_power_coefficient [DecidableEq S] (c : Certified D E N g h R T)
    (p : ℕ) (hn : p ≤ N) (genus : ℕ) (st : StableArity genus S) (s : S)
    (a : S → ι → NovikovSeries D K) :
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st 0
      (fun t ↦ if t = s then p else 0)) a =
      ∑ i, ((factors c).vertex i genus 0 *
        ∏ t ∈ Finset.univ.erase s, (factors c).leg 0 i (a t)) * (factors c).leg p i (a s) := by
  rw [corolla_coefficient]
  · apply Finset.sum_congr rfl
    intro i _
    let f (t : S) := (factors c).leg (if t = s then p else 0) i (a t)
    have hp : (∏ t ∈ Finset.univ.erase s, f t) =
        ∏ t ∈ Finset.univ.erase s, (factors c).leg 0 i (a t) := by
      apply Finset.prod_congr rfl
      intro t ht
      simp only [f, if_neg (Finset.ne_of_mem_erase ht)]
    have hs : f s = (factors c).leg p i (a s) := by simp only [f, ite_true]
    change (factors c).vertex i genus 0 * (∏ t, f t) = _
    rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ s), hp, hs, mul_assoc]
  · simpa [kappaDegree] using hn

/-- The old ψ coefficient used by the pullback is exactly the labelled stratum
coefficient, with all other markings undecorated. -/
theorem old_psi_coefficient [DecidableEq S] (c : Certified D E N g h R T)
    (hn : 1 ≤ N) (genus : ℕ) (st : StableArity genus S) (s : S)
    (a : S → ι → NovikovSeries D K) :
    (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st 0
      (fun t ↦ if t = s then 1 else 0)) a =
      ∑ i, ((factors c).vertex i genus 0 *
        ∏ t ∈ Finset.univ.erase s, (factors c).leg 0 i (a t)) * (factors c).leg 1 i (a s) :=
  old_psi_power_coefficient c 1 hn genus st s a

private theorem weighted_sub {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]
    {x y : A} (h : y + x = 0) (v w : M) : x • (v - w) = x • v + y • w := by
  rw [eq_neg_of_add_eq_zero_left h, smul_sub, neg_smul, sub_eq_add_neg]

section Geometry
open PsiBoundaryExpansion
variable {C : StableCurveCohomology (Coefficients D K E)} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {F : SeparatingPushforward C I}
    (NS : NonseparatingPushforward C I) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (hψ : TailCompatible Kψ F NS)
include hψ

/-- Pulling back the κ₁ corolla produces the upstairs κ₁ and the cotangent class
of the new unit with exactly its graph coefficient. -/
theorem forget_kappa_corolla (Q : ForgetfulSquareCompatibility U F)
    (H : TailForgetCompatible C) (c : Certified D E N g h R T) (hn : 1 ≤ N)
    (genus : ℕ) (st : StableArity genus S) (a : S → ι → NovikovSeries D K) :
    let k := (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st
      (Finsupp.single 1 1) (fun _ ↦ 0)) a
    let l := (factors c).stratumCoefficient (TautologicalStratum.oneVertex genus (Option S)
      st.option 0 (fun s ↦ Option.elim s 1 (fun _ ↦ 0))) (fun s ↦ Option.elim s 1 a)
    C.forget genus S st (k • P.kappa U genus S st 1) =
      k • P.kappa U genus (Option S) st.option 1 +
        l • P.psi genus (Option S) st.option none := by
  intro k l
  rw [map_smul, Q.forget_kappa NS P Kψ hψ H, pow_one]
  exact weighted_sub (M := C.H genus (Option S))
    (corolla_unit_cancellation c hn genus st a) _ _

/-- Each old ψ term pulls back to the old marking upstairs and the actual collision
section weighted by contraction with the genus-zero three-point tail. The other
states remain arbitrary Novikov-valued states on the main component. -/
theorem forget_old_leg [DecidableEq S] (c : Certified D E N g h R T) (hn : 1 ≤ N) (genus : ℕ)
    (st : StableArity genus S) (s : S) (a : S → ι → NovikovSeries D K) :
    let w := fun i ↦ (factors c).vertex i genus 0 *
      ∏ t ∈ Finset.univ.erase s, (factors c).leg 0 i (a t)
    let l := ∑ i, w i * (factors c).leg 1 i (a s)
    let b := ∑ i, w i * ∑ j, (factors c).edge 0 0 i j * (factors c).vertex j 0 0 *
      (factors c).leg 0 j (a s)
    C.forget genus S st ((factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st
      0 (fun t ↦ if t = s then 1 else 0)) a • P.psi genus S st s) =
      l • P.psi genus (Option S) st.option (some s) + b • tailPush F st s 1 := by
  intro w l b
  have hb : b + l = 0 := by
    dsimp only [b, l]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_add, add_comm, rational_tail_cancellation c, mul_zero]
  rw [old_psi_coefficient c hn, map_smul, forget_psi_eq F NS P Kψ hψ]
  exact weighted_sub (M := C.H genus (Option S)) hb _ _

/-- Pullback of an old marked cotangent power through a flat-unit insertion. The
collision term has one fewer power on the main branch of the node and retains the
whole curve-class convolution, at any supported inverse-leg order. -/
theorem forget_old_leg_power [DecidableEq S] (H : TailForgetCompatible C)
    (c : Certified D E N g h R T) (p : ℕ) (hn : p + 1 ≤ N) (genus : ℕ)
    (st : StableArity genus S) (s : S) (a : S → ι → NovikovSeries D K) :
    let w := fun i ↦ (factors c).vertex i genus 0 *
      ∏ t ∈ Finset.univ.erase s, (factors c).leg 0 i (a t)
    let l := ∑ i, w i * (factors c).leg (p+1) i (a s)
    let b := ∑ i, w i * ∑ j, (factors c).edge p 0 i j * (factors c).vertex j 0 0 *
      (factors c).leg 0 j (a s)
    C.forget genus S st ((factors c).stratumCoefficient (TautologicalStratum.oneVertex genus S st
      0 (fun t ↦ if t = s then p+1 else 0)) a • P.psi genus S st s ^ (p+1)) =
      l • P.psi genus (Option S) st.option (some s) ^ (p+1) +
        b • tailPush F st s (P.psi genus S st s ^ p) := by
  intro w l b
  have hb : b + l = 0 := by
    dsimp only [b, l]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← mul_add, add_comm, rational_tail_power c, mul_zero]
  rw [old_psi_power_coefficient c _ hn, map_smul, forget_psi_pow_succ F NS P Kψ hψ H]
  exact weighted_sub (M := C.H genus (Option S)) hb _ _

end Geometry

end Corolla

end AxiomaticGW.GKM.GiventalUnitBoundary
