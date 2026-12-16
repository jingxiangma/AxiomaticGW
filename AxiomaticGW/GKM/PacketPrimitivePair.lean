/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.PacketDescendant

/-! # Two labelled primitive descendants of a finite graph packet

A positive tail uses the entire primitive curve. The other mark therefore
retains its full exponent as an ancestor, independently of which marking
is processed first. No geometric identification of the packet is required.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PacketDescendant
open EquivariantCoefficients CurveClassCohFT

/-- Expand one transfer before processing the remaining markings. A tail
carrying calibration order `k + 1` leaves `n - 1 - k` ancestor powers. -/
theorem transfer_sum {ι B : Type} [AddCancelCommMonoid B] (D : EffectiveCurveMonoid B)
    (cal : ℕ → B → Module.End Coefficient (ι → Coefficient)) (i : Fin 2)
    (next : B → (Fin 2 → ℕ) → (Fin 2 → ι → Coefficient) → Coefficient)
    (n : ℕ) (β : B) (e : Fin 2 → ℕ) (x : Fin 2 → ι → Coefficient) :
    transferPower D cal i next n β e x =
      next β (Function.update e i (e i + n)) x +
        ∑ k ∈ Finset.range n, ∑ p ∈ D.positiveTailSplittings β,
          next p.1 (Function.update e i (e i + (n - 1 - k)))
            (Function.update x i (cal (k + 1) p.2 (x i))) := by
  induction n generalizing e with
  | zero =>
    rw [transferPower, Nat.add_zero, Function.update_eq_self, Finset.range_zero, Finset.sum_empty,
      add_zero]
  | succ n ih =>
    rw [transferPower, ih, Finset.sum_range_succ, ← add_assoc]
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
    · exact Finset.sum_coe_sort _ (fun p : B × B ↦ next p.1 e
        (Function.update x i (cal (n + 1) p.2 (x i))))

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {g h unit : ι → NovikovSeries D Coefficient}
    {P Q eta : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    (F : GiventalNovikovFrame.Certified D E g P Q eta unit)
    (J : GiventalNovikovJet.Certified D E N g h R T)
    {C : StableCurveCohomology Coefficient} {genus : ℕ} (hs : StableArity genus (Fin 2))
    (Z : StrataRealization C genus (Fin 2)) (psi : PsiClasses C) (I : StableCurveIntegration C)

/-- At primitive degree the two labelled descendants consist of the unchanged
ancestor and the class-zero ancestors with a single calibrated tail on either mark. -/
theorem primitive_pair (cal : ℕ → B → Module.End Coefficient (ι → Coefficient))
    (hd : StableArity.dimension genus (Fin 2) ≤ N) (β : B) (hb : β ∈ D.bounded E)
    (h0 : 0 ∈ D.bounded E) (hp : D.positiveTailSplittings β = {(0, β)})
    (a b : ℕ) (u v : ι → Coefficient) :
    descendant F J hs Z psi I cal hd β hb ![a, b] ![u, v] =
      ancestor F J hs Z psi I β hb ![a, b] ![u, v] +
        (∑ k ∈ Finset.range a, ancestor F J hs Z psi I 0 h0 ![a - 1 - k, b]
          ![cal (k + 1) β u, v]) +
        (∑ k ∈ Finset.range b, ancestor F J hs Z psi I 0 h0 ![a, b - 1 - k]
          ![u, cal (k + 1) β v]) := by
  have hz : D.positiveTailSplittings 0 = ∅ := by
    rw [EffectiveCurveMonoid.positiveTailSplittings, D.splittings_zero, Finset.filter_singleton,
      if_neg (not_not_intro rfl)]
  have marks : (Finset.univ : Finset (Fin 2)).toList = [0, 1] ∨
      (Finset.univ : Finset (Fin 2)).toList = [1, 0] := by
    apply List.perm_pair.mp
    rw [show (Finset.univ : Finset (Fin 2)) = [0, 1].toFinset by decide]
    exact List.toFinset_toList (by decide)
  have replace {α : Type} (r : Fin 2 → α) (j : Fin 2) (x : α) :
      Function.update r j x = ![if 0 = j then x else r 0, if 1 = j then x else r 1] := by
    funext i
    rcases (by decide : ∀ n : Fin 2, n = 0 ∨ n = 1) i with rfl | rfl <;>
      rw [Function.update_apply] <;> rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases marks with hm | hm <;>
    simp only [descendant, hm, reduceWith, transfer_sum, replace, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h01, h01.symm, ↓reduceIte, zero_add, hp, hz,
      Finset.sum_empty, Finset.sum_singleton, Finset.sum_const_zero, add_zero,
      dif_pos hb, dif_pos h0]
  rw [add_right_comm]

end AxiomaticGW.GKM.PacketDescendant
