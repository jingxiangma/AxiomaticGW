/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairReduction

/-! # All ordinary descendant pairs at the exceptional double

Compare the two labelled tail sums to the independent rational recurrence.
A tail uses the entire calibrated column in the original basis. When both
marks have tails the two columns must each belong to the primitive class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients SurfaceDescendant
open EllipticPairStabilization (stable)
open SmallQuantumGeneratorComparison (state generator)
open PrimitivePacketTails (stateEquiv)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "State" => Fin 4 → Coefficient

variable {C : StableCurveCohomology Coefficient}

local notation "Primary" =>
  MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (C.H 1 (Fin 2))

/-- Both ancestor theories kill cotangent monomials above the dimension. -/
theorem Moments.all {ψ : PsiClasses C} {I : StableCurveIntegration C}
    {c : (X).Curve} {A : Primary} (h : Moments ψ I c A)
    (r s : ℕ) (j l : Fin 4) :
    Specializes (I.integrate 1 _ stable
      (A ![Pi.single j 1, Pi.single l 1] * ψ.monomial 1 _ stable ![r, s]))
      (ordinaryMoment c r s j l) := by
  by_cases hle : r + s ≤ 2
  · exact h r s hle j l
  have ht := lt_of_not_ge hle
  have hz : ψ.monomial 1 _ stable ![r, s] = 0 := by
    apply C.eq_zero_of_dimension_lt 1 _ stable _ _ (ψ.monomial_degree 1 _ stable ![r, s])
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      show StableArity.dimension 1 (Fin 2) = 2 by decide] using ht
  have ho : ordinaryMoment c r s j l = 0 := by
    apply SurfaceGenusOne.ancestorValue_zero_of_cotangent_bound _ rfl
    rw [SurfaceAncestorKey.totalPsi_ofLabels]
    simpa only [SurfaceAncestorKey.ofLabels, Multiset.card_map, Finset.card_val,
      Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using ht
  rw [hz, mul_zero, map_zero, ho]
  simpa only [map_zero] using specializes_of_eq_polynomial 0 rfl

private theorem eval_transfer_sum (i : Fin 2)
    (next : (X).Curve → (Fin 2 → ℕ) → (Fin 2 → SurfaceBasisLabel X) →
      RationalTerms (SurfaceAncestorKey X))
    (n : ℕ) (c : (X).Curve) (e : Fin 2 → ℕ) (a : Fin 2 → SurfaceBasisLabel X) :
    RationalTerms.eval (SurfaceGenusOne.ancestorValue X) (transferMark i next n c e a) =
      RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
        (next c (Function.update e i (e i + n)) a) +
        ∑ k ∈ Finset.range n, ∑ p ∈ (D₁).positiveTailSplittings c, ∑ t : Fin 4,
          reconstructedCalibrationMatrix X (k + 1) p.2 (state X t) (a i) *
            RationalTerms.eval (SurfaceGenusOne.ancestorValue X)
              (next p.1 (Function.update e i (e i + (n - 1 - k)))
                (Function.update a i (state X t))) := by
  induction n generalizing e with
  | zero =>
    rw [transferMark, Nat.add_zero, Function.update_eq_self, Finset.range_zero, Finset.sum_empty,
      add_zero]
  | succ n ih =>
    rw [transferMark, RationalTerms.eval_add, ih, Finset.sum_range_succ, ← add_assoc]
    simp only [Function.update_self, Function.update_idem, Nat.add_sub_cancel, Nat.sub_self,
      Nat.add_zero, Function.update_eq_self, Nat.add_right_comm (e i) 1 n]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have he : e i + 1 + (n - 1 - k) = e i + (n - k) := by
        have := Finset.mem_range.mp hk
        omega
      rw [he]
    · simp only [RationalTerms.eval_sum, RationalTerms.eval_scale,
        SurfaceTarget.positiveTailSplittings_eq]
      apply Finset.sum_congr rfl
      intro p _
      rw [← (stateEquiv X).sum_comp]
      rfl

private theorem expansion (A : Primary) (u v : State) :
    A ![u, v] = ∑ i, ∑ j,
      (u i * v j) • A ![Pi.single i 1, Pi.single j 1] := by
  have ht : A = primaryTensor (fun i j ↦ A ![Pi.single i 1, Pi.single j 1]) :=
    primary_ext fun i j ↦ by rw [primaryTensor_single]
  exact (congrArg (fun T : Primary ↦ T ![u, v]) ht).trans (primaryTensor_apply _ _ _)

private theorem integrate_left (I : StableCurveIntegration C) (A : Primary) (u v : State)
    (z : C.H 1 (Fin 2)) :
    I.integrate 1 _ stable (A ![u, v] * z) =
      ∑ i, u i * I.integrate 1 _ stable (A ![Pi.single i 1, v] * z) := by
  rw [expansion]
  simp only [expansion A (Pi.single _ 1) v, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
    smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem integrate_right (I : StableCurveIntegration C) (A : Primary) (u v : State)
    (z : C.H 1 (Fin 2)) :
    I.integrate 1 _ stable (A ![u, v] * z) =
      ∑ j, v j * I.integrate 1 _ stable (A ![u, Pi.single j 1] * z) := by
  rw [expansion, Finset.sum_comm]
  simp only [expansion A u (Pi.single _ 1), Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul,
    smul_mul_assoc, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Six moments on each possible residual curve and regularity of the full
tail columns give all ordered ordinary descendants of the exceptional double. -/
theorem transfer_specializes (ψ : PsiClasses C) (I : StableCurveIntegration C)
    {A₀ A₁ A₂ : Primary} (h₀ : Moments ψ I 0 A₀) (h₁ : Moments ψ I ε A₁)
    (h₂ : Moments ψ I β A₂) (a b : ℕ) (j l : Fin 4) :
    ∃ c : ℚ, Specializes (I.integrate 1 _ stable
      (transferClass ψ allCalibration A₀ A₁ A₂ a b (Pi.single j 1) (Pi.single l 1))) c ∧
      SurfaceGenusOne.queryValue?
        (⟨1, β, [⟨state X j, a⟩, ⟨state X l, b⟩]⟩ : SurfaceQuery X) = some c := by
  refine ⟨SurfaceGenusOne.stableValue X 2 (by decide) β ![a, b] ![state X j, state X l],
    ?_, ?_⟩
  · have hz : (D₁).positiveTailSplittings 0 = ∅ := by
      rw [EffectiveCurveMonoid.positiveTailSplittings, (D₁).splittings_zero,
        Finset.filter_singleton, if_neg (not_not_intro rfl)]
    have he : (D₁).positiveTailSplittings ε = {(0, ε)} := by
      rw [← show generator X 0 = ε by decide +kernel, PrimitiveElliptic.tail_splittings]
    have hn : (0, β) ∉ ({(ε, ε)} : Finset ((X).Curve × (X).Curve)) := by decide
    have replace {α : Type} (r : Fin 2 → α) (i : Fin 2) (x : α) :
        Function.update r i x = ![if 0 = i then x else r 0, if 1 = i then x else r 1] := by
      funext t
      fin_cases t <;> rw [Function.update_apply] <;> rfl
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have colβ (n : ℕ) (i t : Fin 4) :=
      allCalibration_specializes (n+1) (Nat.succ_pos _) β double_mem (by decide) i t
    have colε (n : ℕ) (i t : Fin 4) :=
      allCalibration_specializes (n+1) (Nat.succ_pos _) ε exceptional_mem (by decide) i t
    simp only [SurfaceGenusOne.stableValue, show List.finRange 2 = [0, 1] by decide,
      mixedAncestorTerms, eval_transfer_sum, replace, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, h01, h01.symm, ↓reduceIte, zero_add, he, hz, double_positive,
      Finset.sum_insert hn, Finset.sum_empty, Finset.sum_singleton, Finset.sum_const_zero,
      add_zero, RationalTerms.eval_term, map_one, Multiset.map_singleton, Multiset.prod_singleton,
      one_mul, transferClass, EllipticPairIteration.calibrated, add_mul, map_sum, map_add]
    rw [add_right_comm _ (∑ _ ∈ Finset.range a, _) (∑ _ ∈ Finset.range b, _),
      add_assoc, ← Finset.sum_add_distrib]
    refine EquivariantCoefficients.Specializes.add ((h₂.all a b j l).add ?_) ?_
    · refine Specializes.sum _ _ _ fun k _ ↦ ?_
      rw [integrate_right I A₀, integrate_right I A₁]
      exact (Specializes.sum _ _ _ fun i _ ↦ (colβ k i l).mul (h₀.all a _ j i)).add
        (Specializes.sum _ _ _ fun i _ ↦ (colε k i l).mul (h₁.all a _ j i))
    · refine Specializes.sum _ _ _ fun k _ ↦ ?_
      rw [add_assoc, integrate_left I A₀, integrate_left I A₁]
      refine (Specializes.sum _ _ _ fun i _ ↦ (colβ k i j).mul (h₀.all _ b i l)).add ?_
      simp only [mul_add, Finset.sum_add_distrib]
      refine (Specializes.sum _ _ _ fun i _ ↦ (colε k i j).mul (h₁.all _ b i l)).add ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Specializes.sum _ _ _ fun t _ ↦ ?_
      rw [integrate_left]
      refine Specializes.sum _ _ _ fun i _ ↦ ?_
      rw [integrate_right, Finset.mul_sum]
      exact Specializes.sum _ _ _ fun p _ ↦ (colε k i j).mul
        ((colε t p l).mul (h₀.all _ _ i p))
  · let xs : List (SurfaceInsertion X) := [⟨state X j, a⟩, ⟨state X l, b⟩]
    change some (SurfaceGenusOne.stableValue X 2 (by decide) β
      (fun i : Fin 2 ↦ (xs.get i).psi) (fun i : Fin 2 ↦ (xs.get i).label)) = _
    congr 2 <;> funext t <;> fin_cases t <;> rfl

local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)

variable {g h unit : Fin 4 → NovikovSeries D₁ Coefficient}
    {A B η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    {n : ℕ} (f : GiventalNovikovFrame.Certified D₁ 2 g A B η unit)
    (jet : GiventalNovikovJet.Certified D₁ 2 n g h R T)
    (Z : StrataRealization C 1 (Fin 2)) (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)

/-- Each packet descendant specializes to the ordinary evaluator on the same
ordered query. Only the three reachable curves require ancestor comparison. -/
theorem pair_result
    (h₀ : Moments ψ I 0 (f.flatTensor jet 0 zero_mem 1 Z))
    (h₁ : Moments ψ I ε (f.flatTensor jet ε exceptional_mem 1 Z))
    (h₂ : Moments ψ I β (f.flatTensor jet β double_mem 1 Z))
    (a b : ℕ) (j l : Fin 4) :
    ∃ c : ℚ, Specializes (PacketDescendant.descendant f jet stable Z ψ I allCalibration hd
      β double_mem ![a, b] ![Pi.single j 1, Pi.single l 1]) c ∧
      SurfaceGenusOne.queryValue?
        (⟨1, β, [⟨state X j, a⟩, ⟨state X l, b⟩]⟩ : SurfaceQuery X) = some c := by
  rw [← integrate_packetTransfer f jet Z ψ I hd a b (Pi.single j 1) (Pi.single l 1)]
  exact transfer_specializes ψ I h₀ h₁ h₂ a b j l

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
