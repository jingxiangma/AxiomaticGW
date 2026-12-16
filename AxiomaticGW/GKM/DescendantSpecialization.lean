/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.RegularSpecialization
public import AxiomaticGW.GW.Descendants.BoundedClassImport

/-! # Ordinary specialization of GKM descendant reconstruction

Specialization is tested on complete ancestors and on the action of the
two-point calibration on states. The state relation may be expressed in the
surface basis even when the fixed-point projector basis has poles.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM
open EquivariantCoefficients CurveClassCohFT

variable {V W B : Type} [AddCommGroup V] [Module Coefficient V]
    [AddCommGroup W] [Module ℚ W] [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {S : Type} [DecidableEq S]
variable {rel : V → W → Prop} {cal : ℕ → B → V →ₗ[Coefficient] V} {qcal : ℕ → B → W →ₗ[ℚ] W}

omit [AddCommGroup V] [Module Coefficient V] [AddCommGroup W] [Module ℚ W] in
private theorem update_related (s : S) {a : S → V} {b : S → W} {v : V} {w : W}
    (h : ∀ i, rel (a i) (b i)) (hw : rel v w) (i : S) :
    rel (Function.update a s v i) (Function.update b s w i) := by
  by_cases hi : i = s
  · subst i
    simpa only [Function.update_self] using hw
  · simpa only [Function.update_of_ne hi] using h i

private theorem transfer_specializes {E m : ℕ} (s : S)
    (hcal : ∀ k, 0 < k → k ≤ m → ∀ β ∈ D.bounded E, β ≠ 0 →
      ∀ v w, rel v w → rel (cal k β v) (qcal k β w))
    {next : B → (S → ℕ) → (S → V) → Coefficient} {qnext : B → (S → ℕ) → (S → W) → ℚ}
    (hn : ∀ β ∈ D.bounded E, ∀ e a b, (∀ i, rel (a i) (b i)) →
      Specializes (next β e a) (qnext β e b))
    (k : ℕ) (hk : k ≤ m) (β : B) (hb : β ∈ D.bounded E)
    (e : S → ℕ) (a : S → V) (b : S → W) (h : ∀ i, rel (a i) (b i)) :
    Specializes (transferPower D cal s next k β e a) (transferPower D qcal s qnext k β e b) := by
  induction k generalizing e with
  | zero => exact hn β hb e a b h
  | succ k ih =>
    apply (ih (by omega) (Function.update e s (e s + 1))).add
    apply Specializes.sum
    intro t _
    obtain ⟨hs, hpos⟩ := (D.mem_positiveTailSplittings _ _ _).mp t.property
    have hsum := congrArg D.energy hs
    rw [map_add] at hsum
    change D.energy t.val.1 + D.energy t.val.2 = D.energy β at hsum
    have he := (D.mem_bounded _ _).mp hb
    have hmain := (D.mem_bounded E t.val.1).mpr (by omega)
    have htail := (D.mem_bounded E t.val.2).mpr (by omega)
    exact hn t.val.1 hmain e _ _ (update_related s h
      (hcal _ (Nat.succ_pos _) hk _ htail hpos _ _ (h s)))

/-- A finite energy window and the greatest requested power suffice for ordinary
specialization. Only complete ancestors and actions on the actual states need regularity. -/
theorem reduceWith_specializes {E m : ℕ}
    {A : B → (S → ℕ) → (S → V) → Coefficient} {AQ : B → (S → ℕ) → (S → W) → ℚ}
    (hanc : ∀ β ∈ D.bounded E, ∀ e a b, (∀ i, rel (a i) (b i)) →
      Specializes (A β e a) (AQ β e b))
    (hcal : ∀ k, 0 < k → k ≤ m → ∀ β ∈ D.bounded E, β ≠ 0 →
      ∀ v w, rel v w → rel (cal k β v) (qcal k β w))
    (marks : List S) (β : B) (hb : β ∈ D.bounded E) (d e : S → ℕ) (a : S → V) (b : S → W)
    (ha : ∀ i, rel (a i) (b i)) (hd : ∀ i, d i ≤ m) :
    Specializes (reduceWith D cal A marks β d e a) (reduceWith D qcal AQ marks β d e b) := by
  induction marks generalizing β d e a b with
  | nil => exact hanc β hb e a b ha
  | cons s marks ih =>
    apply transfer_specializes s hcal
    · intro β' hβ e' a' b' h'
      apply ih β' hβ (Function.update d s 0) e' a' b' h'
      intro t
      by_cases h : t = s
      · subst t
        rw [Function.update_self]
        exact Nat.zero_le _
      · rw [Function.update_of_ne h]
        exact hd t
    · exact hd s
    · exact hb
    · exact ha

variable [Fintype S] [Module.Free Coefficient V] [Module.Finite Coefficient V] [Module.Free ℚ W]
    [Module.Finite ℚ W] {C : StableCurveCohomology Coefficient} {CQ : StableCurveCohomology ℚ}
    (F : CurveClassCohFT Coefficient V B D C) (FQ : CurveClassCohFT ℚ W B D CQ)
    (P : PsiClasses C) (I : StableCurveIntegration C)
    (PQ : PsiClasses CQ) (IQ : StableCurveIntegration CQ)

/-- Regularity and ordinary comparison propagate through every rational-tail reduction.
The hypotheses concern integrated ancestors after summing their fixed loci and the
positive two-point operators on related inputs. -/
theorem reduce_specializes (g : ℕ) (h : StableArity g S)
    (hanc : ∀ β e a b, (∀ i, rel (a i) (b i)) →
      Specializes (F.ancestor P I g S h β e a) (FQ.ancestor PQ IQ g S h β e b))
    (hcal : ∀ k β, β ≠ 0 → ∀ v w, rel v w → rel (cal (k + 1) β v) (qcal (k + 1) β w))
    (marks : List S) (β : B) (d e : S → ℕ) (a : S → V) (b : S → W)
    (ha : ∀ i, rel (a i) (b i)) :
    Specializes (reduce D F cal P I g h marks β d e a)
      (reduce D FQ qcal PQ IQ g h marks β d e b) := by
  apply reduceWith_specializes (E := D.energy β) (m := Finset.univ.sup d)
    (fun b _ ↦ hanc b) _ marks β ((D.mem_bounded _ _).mpr le_rfl) d e a b ha
    (fun i ↦ Finset.le_sup (f := d) (Finset.mem_univ i))
  intro k hp _ b _ hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  exact hcal k b hn

end AxiomaticGW.GKM
