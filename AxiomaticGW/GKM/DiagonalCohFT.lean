/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.Basic
public import AxiomaticGW.GKM.FixedPointTFT

/-!
# Class-valued CohFTs in the fixed-point basis

A normalized multiplicative class on stable curves can twist each fixed-point
summand independently. Separating gluing multiplies the two classes by external
product. On a nonseparating boundary a normalized Hodge characteristic class
loses a trivial line, whose characteristic factor is one. The inverse metric
contributes the Euler factor at the common node in either case.
-/

@[expose] public section

namespace AxiomaticGW.GKM.DiagonalCohFT

open TensorProduct
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra ℚ K]
variable (C : StableCurveCohomology K)

/-- A characteristic class on stable curves, normalized at three points and
multiplicative for the two boundary pullbacks. No states or metric enter
these identities. -/
structure MultiplicativeClass where
  /-- The class at each stable genus and marking type. -/
  value : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S → C.H g S
  /-- The class is independent of the names of the markings. -/
  rename : ∀ g (S T : Type) [Fintype S] [Fintype T] hS hT (e : S ≃ T),
    C.rename g S T hS hT e (value g S hS) = value g T hT
  /-- Adding a marking pulls back the same class. -/
  forget : ∀ g (S : Type) [Fintype S] h,
    C.forget g S h (value g S h) = value g (Option S) (StableArity.option h)
  /-- A nonseparating node contributes no extra characteristic class. -/
  nonseparating : ∀ g (S : Type) [Fintype S] h,
    C.nonseparating g S h (value (g + 1) S h) =
      value g (Option (Option S)) (StableArity.double_option_iff.mpr h)
  /-- Pullback at a separating node is the external product. -/
  separating : ∀ g₁ g₂ (S T : Type) [Fintype S] [Fintype T] h₁ h₂,
    C.separating g₁ g₂ S T h₁ h₂ (value (g₁ + g₂) (S ⊕ T) (StableArity.separating h₁ h₂)) =
      value g₁ (Option S) h₁ ⊗ₜ[K] value g₂ (Option T) h₂
  /-- The three-point genus-zero normalization. -/
  three : value 0 (Option (Fin 2)) StableArity.zero_option_fin_two = 1

/-- The untwisted family exists for every stable-curve cohomology system. -/
def untwisted : MultiplicativeClass C where
  value := fun _ _ _ _ ↦ 1
  rename := by intros; exact map_one _
  forget := by intros; exact map_one _
  nonseparating := by intros; exact map_one _
  separating := by intros; exact map_one _
  three := rfl

variable {C} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (euler : ι → Kˣ) (twist : ι → MultiplicativeClass C)

/-- The inverse Euler trace weight with one Euler factor per handle. -/
def weight (u : Kˣ) (g : ℕ) : K := (↑(u⁻¹) : K) * (u : K) ^ g

omit [Algebra ℚ K] in
private theorem weight_succ (u : Kˣ) (g : ℕ) :
    (u : K) * weight u g = weight u (g + 1) := by
  unfold weight
  rw [pow_succ]
  ac_rfl

omit [Algebra ℚ K] in
private theorem weight_add (u : Kˣ) (g h : ℕ) :
    (u : K) * (weight u g * weight u h) = weight u (g + h) := by
  unfold weight
  rw [pow_add]
  calc
    _ = ((u : K) * ↑(u⁻¹)) * ((↑(u⁻¹) : K) * ((u : K)^g * (u : K)^h)) := by ac_rfl
    _ = _ := by rw [Units.mul_inv, one_mul]

/-- The fixed-point class before contraction of any nodes. Each state is
evaluated at the same fixed point in a summand. -/
noncomputable def omega (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) :
    MultilinearMap K (fun _ : S ↦ ι → K) (C.H g S) :=
  ∑ p, (MultilinearMap.mkPiRing K S (weight (euler p) g • (twist p).value g S h)).compLinearMap
    (fun _ ↦ LinearMap.proj p)

omit [DecidableEq ι] in
private theorem omega_formula (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
    (a : S → ι → K) :
    omega euler twist g S h a =
      ∑ p, ((∏ s, a s p) * weight (euler p) g) • (twist p).value g S h := by
  simp only [omega, sum_apply, MultilinearMap.compLinearMap_apply,
    LinearMap.proj_apply, MultilinearMap.mkPiRing_apply, smul_smul]

private def addMark {V S : Type*} (v : V) (a : S → V) : Option S → V
  | none => v
  | some s => a s

private theorem omega_idempotent (g : ℕ) (S : Type) [Fintype S] (h : StableArity g (Option S))
    (a : S → ι → K) (p : ι) :
    omega euler twist g (Option S) h (addMark (Pi.single p 1) a) =
      ((∏ s, a s p) * weight (euler p) g) • (twist p).value g (Option S) h := by
  rw [omega_formula, Finset.sum_eq_single p]
  · simp only [Fintype.prod_option, addMark, Pi.single_eq_same, one_mul]
  · intro q _ hq
    simp only [Fintype.prod_option, addMark, Pi.single_eq_of_ne hq, zero_mul, zero_smul]
  · intro hp
    exact (hp (Finset.mem_univ p)).elim

omit [Algebra ℚ K] in
private theorem contract_idempotents {W : Type*} [AddCommGroup W] [Module K W]
    (f : MultilinearMap K (fun _ : Fin 2 ↦ ι → K) W) :
    (FixedPointAlgebra.algebra euler).pairing.contractTwoTarget f =
      ∑ p, (euler p : K) • f (Fin.cons (Pi.single p 1) fun _ ↦ Pi.single p 1) := by
  rw [SymmetricPerfectPairing.contractTwoTarget_apply]
  change TensorProduct.lift _ (FixedPointAlgebra.algebra euler).casimir = _
  rw [FixedPointTFT.casimir_eq]
  simp only [map_sum, map_smul, lift.tmul, SymmetricPerfectPairing.finTwoToLinearTarget_apply]

omit [Algebra ℚ K] [Fintype ι] in
private theorem self_inputs {S : Type} (a : S → ι → K) (p : ι) :
    (fun s ↦ Sum.elim a (Fin.cons (Pi.single p 1) fun _ ↦ Pi.single p 1)
        (doubleOptionEquiv S s)) = addMark (Pi.single p 1) (addMark (Pi.single p 1) a) := by
  funext s
  rcases s with _ | (_ | s) <;> rfl

omit [Algebra ℚ K] [Fintype ι] in
private theorem left_inputs {S T : Type} (a : S ⊕ T → ι → K) (p : ι) :
    (fun s ↦ Sum.elim a (Fin.cons (Pi.single p 1) fun _ ↦ Pi.single p 1)
        (SymmetricPerfectPairing.separatingLabelsEquiv S T (.inl s))) =
      addMark (Pi.single p 1) (fun s ↦ a (.inl s)) := by
  funext s
  cases s <;> rfl

omit [Algebra ℚ K] [Fintype ι] in
private theorem right_inputs {S T : Type} (a : S ⊕ T → ι → K) (p : ι) :
    (fun t ↦ Sum.elim a (Fin.cons (Pi.single p 1) fun _ ↦ Pi.single p 1)
        (SymmetricPerfectPairing.separatingLabelsEquiv S T (.inr t))) =
      addMark (Pi.single p 1) (fun t ↦ a (.inr t)) := by
  funext t
  cases t <;> rfl

/-- The class-valued diagonal CohFT on the idempotents of the localized GKM
state space. The flat unit is the constant function one. -/
noncomputable def theory : CohFT K (ι → K) C where
  pairing := (FixedPointAlgebra.algebra euler).pairing
  unit := 1
  omega := omega euler twist
  relabel := by
    intro g S T _ _ hS hT e
    ext a
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
      omega_formula, AlgEquiv.toLinearMap_apply, map_sum, map_smul, (twist _).rename]
    apply Finset.sum_congr rfl
    intro p _
    rw [Equiv.prod_comp e (fun t ↦ a t p)]
  unit_insert := by
    intro g S _ h a
    simp only [omega_formula, Fintype.prod_option, Pi.one_apply, one_mul, map_sum, map_smul,
      (twist _).forget]
  nonseparating := by
    intro g S _ h
    ext a
    simp only [SymmetricPerfectPairing.selfContractTarget_apply, contract_idempotents,
      MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply, self_inputs,
      omega_idempotent]
    simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, omega_formula,
      map_sum, map_smul, (twist _).nonseparating, Fintype.prod_option, addMark,
      Pi.single_eq_same, one_mul, smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← weight_succ]
    congr 1
    ac_rfl
  separating := by
    intro g₁ g₂ S T _ _ h₁ h₂
    ext a
    simp only [SymmetricPerfectPairing.pairContractTarget_apply, contract_idempotents,
      MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply,
      left_inputs, right_inputs, omega_idempotent]
    simp only [LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, omega_formula, map_sum,
      map_smul, (twist _).separating, Fintype.prod_sum_type, smul_tmul_smul, smul_smul]
    apply Finset.sum_congr rfl
    intro p _
    rw [← weight_add]
    congr 1
    ac_rfl
  normalization := by
    intro a
    change _ = algebraMap K _ (FixedPointAlgebra.counit euler (a 0 * a 1))
    simp only [omega_formula, Fintype.prod_option, Pi.one_apply, one_mul, Fin.prod_univ_two,
      (twist _).three, weight, pow_zero, mul_one, Algebra.smul_def, FixedPointAlgebra.counit_apply,
      map_sum, Pi.mul_apply]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    ac_rfl

/-- The class formula retains the inverse Euler weight at genus zero, including
when the state contains a single fixed point, and the handle power in all genera. -/
theorem theory_omega (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
    (a : S → ι → K) :
    (theory euler twist).omega g S h a =
      ∑ p, ((∏ s, a s p) * (↑((euler p)⁻¹) : K) * (euler p : K) ^ g) •
        (twist p).value g S h := by
  simpa only [theory, weight, mul_assoc] using omega_formula euler twist g S h a

/-- The untwisted model recovers the existing scalar fixed-point TFT via the
coefficient embedding into the cohomology of each stable-curve space. -/
theorem untwisted_omega (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (a : S → ι → K) :
    (theory euler (fun _ ↦ untwisted C)).omega g S h a =
      algebraMap K (C.H g S) ((FixedPointAlgebra.algebra euler).correlator g S a) := by
  rw [theory_omega, FixedPointTFT.correlator_eq, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Algebra.algebraMap_eq_smul_one]
  change _ • (1 : C.H g S) = _ • 1
  congr 1
  ac_rfl

end AxiomaticGW.GKM.DiagonalCohFT
