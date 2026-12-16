/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GW.Descendants.PrimitiveCotangentBounds
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitivePairGeometry

/-! # Two-marked genus-two primitive descendants above top cotangent degree

For total cotangent power greater than five the positive-class ancestor vanishes.
At either marking only the four Hodge sectors of a constant map can remain.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GenusTwoPrimitivePair
open GenusTwoLocalizationClass GenusTwoClassicalPairGeometry
open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveEllipticAllPowers (toric column calibration_of_localization)
open PrimitiveCalibrationPowers (localization)

/-- Columns lowering the first power while leaving total cotangent degree two through five. -/
def tailColumns (p q : ℕ) : Finset ℕ := Finset.Ico (p + q - 6) (min p (p + q - 2))

/-- A marking needs at most four genus-zero two-point columns, independently of its power. -/
theorem tailColumns_card_le (p q : ℕ) : (tailColumns p q).card ≤ 4 := by
  rw [tailColumns, Nat.card_Ico]
  omega

variable (X : SurfaceTarget) (d : Direction X)

/-- The correction from the tail at the first marking, with the second insertion retained. -/
def markedTail (a b : Index X) (p q : ℕ) : Coefficient :=
  ∑ k ∈ tailColumns p q, localization X d 0 k
    (fun i ↦ (request X).restrictions i b *
      eulerWeight (p - (k+1)) q ((request X).euler i) ((request X).tangentSum i))
    ((request X).restrictions.col a)

/-- Full two-marked expression above total degree five. The two terms distinguish
which of the ordered markings carries the positive rational tail. -/
def highValue (a b : Index X) (p q : ℕ) : Coefficient :=
  markedTail X d a b p q + markedTail X d b a q p

theorem highValue_swap (a b : Index X) (p q : ℕ) :
    highValue X d a b p q = highValue X d b a q p := add_comm _ _

/-- When both powers exceed five, even the remaining marking exceeds the curve dimension. -/
theorem highValue_zero (a b : Index X) (p q : ℕ) (hp : 5 < p) (hq : 5 < q) :
    highValue X d a b p q = 0 := by
  have empty (m n : ℕ) (hn : 5 < n) : tailColumns m n = ∅ :=
    Finset.Ico_eq_empty_of_le (by omega)
  simp only [highValue, markedTail, empty p q hq, empty q p hp, Finset.sum_empty, add_zero]

private theorem markedTail_eq (a b : Index X) (p q : ℕ) (A : ℕ → Index X → Coefficient)
    (hA : ∀ k ∈ tailColumns p q, A k = column X d k a) :
    (∑ k ∈ Finset.Ico (p + q - 6) p, classicalValue X (p - (k+1)) q
      ((request X).restrictions *ᵥ A k) ((request X).restrictions.col b)) =
        markedTail X d a b p q := by
  let f k := classicalValue X (p - (k+1)) q ((request X).restrictions *ᵥ A k)
    ((request X).restrictions.col b)
  change (∑ k ∈ Finset.Ico _ _, f k) = _
  calc
    _ = ∑ k ∈ tailColumns p q, f k := by
      symm
      apply Finset.sum_subset (fun k hk ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hk).1, lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (min_le_left ..)⟩)
      intro k hk hout
      have hskip : ¬(p + q - 6 ≤ k ∧ k < min p (p + q - 2)) :=
        fun h ↦ hout (Finset.mem_Ico.mpr h)
      obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hk
      have hz : p - (k+1) + q < 2 := by omega
      simp only [f, classicalValue, weight,
        GenusTwoPairHodgeMoments.weight_zero _ _ _ _ (Or.inl hz), mul_zero, Finset.sum_const_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [f]
      rw [hA k hk, left_contraction]
      have raised (i : Index X) : (request X).euler i *
          ((request X).restrictions i b * weight X (p - (k+1)) q i) =
          (request X).restrictions i b *
            eulerWeight (p - (k+1)) q ((request X).euler i) ((request X).tangentSum i) := by
        rw [mul_left_comm, euler_times_weight]
      simp only [raised]

variable {CQ : StableCurveCohomology ℚ} {PQ : PsiClasses CQ} {IQ : StableCurveIntegration CQ}
    {D : HodgeClasses CQ} {C : StableCurveCohomology Coefficient} {P : PsiClasses C}
    {I : StableCurveIntegration C}
    (Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (B : MarkedBaseChange PQ IQ P I 2) (R : CurveGeometry PQ IQ D)
    (hclass : RealizesClass X B Ω D)
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- For two powers above five, rational-tail comparison alone gives vanishing.
The complement of either attaching marking exceeds the dimension. -/
theorem descendant_zero_of_both_high (K : RationalTailIntersection G T P)
    (a b : Index X → Coefficient) (p q : ℕ) (hp : 5 < p) (hq : 5 < q) :
    M.invariant I 2 (Fin 2) (stable 2) (generator X d) ![p, q] ![a, b] = 0 := by
  apply K.descendant_primitive_vanish_of_complements (PrimitiveElliptic.tail_splittings d)
  intro t
  have dim : StableArity.dimension 2 (Fin 2) = 5 := by decide
  rw [dim]
  have cases : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases cases with rfl | rfl
  · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide, Finset.sum_singleton]
    exact hq
  · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.sum_singleton]
    exact hp

include R hclass in
/-- Only the toric metric over the localized field, the class-zero realization
and the indicated genus-zero two-point columns enter the primitive stable-map descendant. -/
theorem high_geometric (K : RationalTailIntersection G T P) (a b : Index X) (p q : ℕ)
    (htop : 5 < p + q)
    (hmetric : ∀ i v, Ω.pairing.form (Pi.single i 1) v = ((tables X).metric *ᵥ v) i)
    (ha : ∀ k ∈ tailColumns p q, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single a 1] = toric X d k i a)
    (hb : ∀ k ∈ tailColumns q p, ∀ i, U.invariant 0 (Fin 2) (generator X d)
      ![0, k] ![Pi.single i 1, Pi.single b 1] = toric X d k i b) :
    M.invariant I 2 (Fin 2) (stable 2) (generator X d) ![p, q] ![Pi.single a 1, Pi.single b 1] =
      highValue X d a b p q := by
  have dim : StableArity.dimension 2 (Fin 2) = 5 := by decide
  have above : StableArity.dimension 2 (Fin 2) < ∑ s, (![p, q] : Fin 2 → ℕ) s := by
    simpa only [dim, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using htop
  rw [K.descendant_primitive_markings_bounded (PrimitiveElliptic.tail_splittings d),
    RationalTailIntersection.ancestor_vanish_of_total Ω P I _ _ _ _ above, zero_add]
  simp only [Fin.sum_univ_two, highValue, classical_ancestor X Ω B R hclass, dim, Nat.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.mulVec_single_one]
  apply congrArg₂ (· + ·)
  · apply markedTail_eq
    exact fun k hk ↦ calibration_of_localization X d U k a hmetric (ha k hk)
  · have swap (k : ℕ) (v : Index X → Coefficient) :
        classicalValue X p (q - (k+1)) ((request X).restrictions.col a) v =
          classicalValue X (q - (k+1)) p v ((request X).restrictions.col a) :=
      classicalValue_swap ..
    simp only [swap, Nat.add_comm p q]
    apply markedTail_eq
    exact fun k hk ↦ calibration_of_localization X d U k b hmetric (hb k hk)

end AxiomaticGW.GKM.GenusTwoPrimitivePair
