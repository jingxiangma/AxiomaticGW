/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.PacketDescendant
public import AxiomaticGW.GKM.GiventalActionTensor

/-! # Finite ordinary comparison in the flat surface basis

The proper ancestor tensors and the two-point operators are tested on the
ordered basis. Multilinearity and regular arithmetic then handle every tuple
of regular insertions. Above the moduli dimension the cotangent product vanishes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PacketDescendant
open EquivariantCoefficients Matrix
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]

private theorem expand {K : Type*} [CommRing K] (x : ι → K) :
    (∑ j, x j • Pi.single j (1 : K)) = x := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Coordinates of a flat state may be regular combinations of the surface basis. -/
def StateSpecializes (x : ι → Coefficient) (y : ι → ℚ) : Prop :=
  ∀ i, Specializes (x i) (y i)

omit [DecidableEq S] in
private theorem specializes_prod {f : S → Coefficient} {q : S → ℚ}
    (h : ∀ s, Specializes (f s) (q s)) : Specializes (∏ s, f s) (∏ s, q s) := by
  classical
  have hp (t : Finset S) : Specializes (∏ s ∈ t, f s) (∏ s ∈ t, q s) := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, map_one] using specializes_of_eq_polynomial 1 rfl
    | @insert s t hs ih => simpa only [Finset.prod_insert hs] using (h s).mul ih
  exact hp _

private theorem multilinear_expand {K : Type*} [CommRing K]
    (L : MultilinearMap K (fun _ : S ↦ ι → K) K) (a : S → ι → K) :
    L a = ∑ i : S → ι, (∏ s, a s (i s)) * L (fun s ↦ Pi.single (i s) 1) := by
  calc
    _ = L (fun s ↦ ∑ j, a s j • Pi.single j 1) := congrArg L (funext fun s ↦ (expand (a s)).symm)
    _ = _ := by rw [L.map_sum]; simp only [L.map_smul_univ, smul_eq_mul]

omit [Fintype S] [Fintype ι] [DecidableEq S] in
/-- Specialization of all basis entries implies specialization of a complete
multilinear correlator on arbitrary regular surface states. -/
theorem tensor_specializes [Finite ι] [Finite S]
    (L : MultilinearMap Coefficient (fun _ : S ↦ ι → Coefficient) Coefficient)
    (Q : MultilinearMap ℚ (fun _ : S ↦ ι → ℚ) ℚ)
    (h : ∀ i : S → ι,
      Specializes (L (fun s ↦ Pi.single (i s) 1)) (Q (fun s ↦ Pi.single (i s) 1)))
    (a : S → ι → Coefficient) (v : S → ι → ℚ) (ha : ∀ s, StateSpecializes (a s) (v s)) :
    Specializes (L a) (Q v) := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite S
  rw [multilinear_expand L, multilinear_expand Q]
  exact Specializes.sum _ _ _ (fun i _ ↦ (specializes_prod (fun s ↦ ha s (i s))).mul (h i))

omit [Fintype ι] in
/-- Basis matrices suffice for comparing the two-point calibration on every related state. -/
theorem operator_specializes [Finite ι] (L : (ι → Coefficient) →ₗ[Coefficient] (ι → Coefficient))
    (Q : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (h : ∀ i, StateSpecializes (L (Pi.single i 1)) (Q (Pi.single i 1)))
    (a : ι → Coefficient) (v : ι → ℚ) (ha : StateSpecializes a v) :
    StateSpecializes (L a) (Q v) := by
  letI := Fintype.ofFinite ι
  intro j
  conv_lhs => rw [← expand a, map_sum]
  conv_rhs => rw [← expand v, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Specializes.sum _ _ _ (fun i _ ↦ (ha i).mul (h i j))

variable {B : Type} [AddCancelCommMonoid B] [DecidableEq B] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q eta : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T)
    {C : StableCurveCohomology Coefficient} {genus : ℕ} (hs : StableArity genus S)
    (Z : StrataRealization C genus S) (psi : PsiClasses C) (I : StableCurveIntegration C)

/-- A constant surface insertion in its moving quantum projector coordinates. -/
def flatRestriction (P : Matrix ι ι (NovikovSeries D Coefficient)) :
    (ι → Coefficient) →ₗ[Coefficient] (ι → NovikovSeries D Coefficient) :=
  LinearMap.pi fun i ↦ ∑ j,
    (LinearMap.toSpanSingleton Coefficient _ (P i j)).comp (LinearMap.proj j)

omit [DecidableEq ι] [DecidableEq B] in
theorem flatRestriction_apply (a : ι → Coefficient) (i : ι) :
    flatRestriction P a i = (P *ᵥ fun j ↦ NovikovSeries.C D (a j)) i := by
  simp only [flatRestriction, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.toSpanSingleton_apply, Matrix.mulVec,
    dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ext β
  change a j * P i j β =
    NovikovSeries.coeff D β (P i j * NovikovSeries.monomial D 0 (a j))
  rw [NovikovSeries.coeff_mul_monomial_zero, NovikovSeries.coeff_apply, mul_comm]

/-- Complete ancestor tensor for constant surface states at one retained curve coefficient. -/
def ancestorTensor (b : B) (hb : b ∈ D.bounded E) (e : S → ℕ) :
    MultilinearMap Coefficient (fun _ : S ↦ ι → Coefficient) Coefficient :=
  (I.integrate genus S hs).compMultilinearMap
    ((CohFT.multiplyPsi psi genus S hs e).compMultilinearMap
      ((GiventalNovikovGraphAction.graphTensor J b hb genus Z).compLinearMap
        (fun _ ↦ flatRestriction P)))

omit [DecidableEq S] in
theorem ancestorTensor_apply (b : B) (hb : b ∈ D.bounded E) (e : S → ℕ)
    (a : S → ι → Coefficient) :
    ancestorTensor (P := P) J hs Z psi I b hb e a = ancestor F J hs Z psi I b hb e a := by
  simp only [ancestorTensor, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    GiventalNovikovGraphAction.graphTensor_apply, ancestor,
    GiventalNovikovFrame.Certified.surfaceClass,
    show ∀ x, flatRestriction P x = P *ᵥ (fun j ↦ NovikovSeries.C D (x j)) from
      fun x ↦ funext (flatRestriction_apply x)]
  rfl

variable {CQ : StableCurveCohomology ℚ} {Ω : GromovWittenTheory ℚ (ι → ℚ) B D CQ}
    {M : StableMapDescendants Ω} {IQ : StableCurveIntegration CQ}
    {U : UnstableDescendantConventions M IQ} {G : StableMapIntersection U}
    {St : StableMapStabilization G} {PQ : PsiClasses CQ}

/-- The ordinary comparison requires only finitely many curve coefficients, basis tensors,
cotangent products through the moduli dimension, and positive-order two-point basis entries. -/
theorem ordinary_descendant_on_basis (hN : StableArity.dimension genus S ≤ N)
    (K : RationalTailIntersection G St PQ)
    (cal : ℕ → B → (ι → Coefficient) →ₗ[Coefficient] (ι → Coefficient)) (m : ℕ)
    (regular : ∀ b (hb : b ∈ D.bounded E) (e : S → ℕ), ∑ s, e s ≤ StableArity.dimension genus S →
      ∀ i : S → ι, Specializes (ancestor F J hs Z psi I b hb e (fun s ↦ Pi.single (i s) 1))
        (Ω.ancestorInvariant PQ IQ genus S hs b e (fun s ↦ Pi.single (i s) 1)))
    (tails : ∀ k, 0 < k → k ≤ m → ∀ b ∈ D.bounded E, b ≠ 0 → ∀ i,
      StateSpecializes (cal k b (Pi.single i 1)) (U.calibrationCoefficient k b (Pi.single i 1)))
    (β : B) (hb : β ∈ D.bounded E) (d : S → ℕ) (a : S → ι → Coefficient) (v : S → ι → ℚ)
    (ha : ∀ s, StateSpecializes (a s) (v s)) (hd : ∀ s, d s ≤ m) :
    Specializes (descendant F J hs Z psi I cal hN β hb d a) (M.invariant IQ genus S hs β d v) := by
  apply ordinary_descendant F J hs hN Z psi I cal K StateSpecializes m _ _ β hb d a v ha hd
  · intro b hb e a v hav
    by_cases he : ∑ s, e s ≤ StableArity.dimension genus S
    · have hc (i : S → ι) := regular b hb e he i
      have H := tensor_specializes (ancestorTensor (P := P) J hs Z psi I b hb e)
        (Ω.ancestorInvariant PQ IQ genus S hs b e)
        (fun i ↦ (ancestorTensor_apply F J hs Z psi I b hb e _).symm ▸ hc i) a v hav
      rwa [ancestorTensor_apply F] at H
    · rw [GromovWittenTheory.ancestorInvariant_apply,
        C.eq_zero_of_dimension_lt _ _ hs _ _ (psi.monomial_degree _ _ hs e) (lt_of_not_ge he),
        CQ.eq_zero_of_dimension_lt _ _ hs _ _ (PQ.monomial_degree _ _ hs e) (lt_of_not_ge he)]
      simpa only [mul_zero, map_zero] using specializes_of_eq_polynomial 0 rfl
  · intro k hk hm b hb hn
    exact operator_specializes _ _ (tails k hk hm b hb hn)

end AxiomaticGW.GKM.PacketDescendant
