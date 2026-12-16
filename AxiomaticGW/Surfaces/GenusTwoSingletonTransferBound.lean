/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.GenusTwoZeroDivisorPairs
public import AxiomaticGW.Surfaces.GenusTwoFewMarkingDimension
public import AxiomaticGW.Surfaces.GenusTwoOneMarkingSquare

/-! # Genus-two singleton transfer with bounded terminal data

The raised two-point calibration respects a codimension bound in every full curve class.
Consequently every contributing singleton ancestor of power at most one lies at energy
zero or one. At higher powers the ten square graphs require only lower-genus vertices.
This gives a scalar expression for all dimension-compatible genus-two singletons on the
blowups, using a single canonical table through energy one.

For the two higher energy layers of the few-marking benchmark we also identify the
ordered string, dilaton and primary-divisor reductions from the singleton expressions.
The full-query lookup checks the cotangent exponent and class. The support filter excludes
the exceptional point, exceptional divisor and zero-divisor reductions already recorded.
-/

@[expose] public section
namespace AxiomaticGW.SurfaceGenusTwo.SingletonTransfer
open SurfaceGenusTwoBlowupDescendants
variable {X : SurfaceTarget} {i : Fin X.blowups}

/-- The genus-two singleton at the cotangent power prescribed by dimension. -/
def request (b : X.Curve) (a : SurfaceBasisLabel X) : SurfaceQuery X :=
  ⟨2, b, [⟨a, X.effective.energy b + 2 - a.codimension⟩]⟩

/-- Singleton inputs for the two higher energies, keyed by full class and basis label. -/
def Accepted (i : Fin X.blowups) (v : X.Curve → SurfaceBasisLabel X → ℚ) : Prop :=
  ∀ b, 2 < X.effective.energy b → X.effective.energy b ≤ 4 →
    ∀ a, queryValue? i (request b a) = some (v b a)

open SurfaceDescendant SurfaceGenusTwoBlowupOrder
open SurfaceGenusTwoBlowupBoundedCertificate (checkTable checkTable_sound)

-- In the signed dual basis a nonzero two-point primary has no unit insertion. Each
-- point contributes one more than the baseline codimension one of a divisor.
private theorem first_zero (b : X.Curve) (i j : SurfaceBasisLabel X)
    (h : i.codimension + X.effective.energy b < j.codimension + 1) :
    firstCalibrationMatrix X b i j = 0 := by
  let marks (u v : SurfaceBasisLabel X) :=
    (Finset.univ : Finset (Fin 2)).val.map (![u.dual, v] : Fin 2 → SurfaceBasisLabel X)
  have hc : (marks i j).card = 2 := by
    simp only [marks, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  change i.inverseWeight * SurfaceGenusZero.primaryValue _ b (marks i j) = 0
  unfold SurfaceGenusZero.primaryValue
  split
  · rw [SurfacePrimary.classicalValue, hc, if_neg (by decide : (2 : ℕ) ≠ 3), mul_zero]
  · rename_i hb
    split
    · rename_i hn
      have hm : ∀ u v, .unit ∈ marks u v ∨
          v.codimension = u.codimension + (marks u v).count .point := by
        unfold marks
        cases X <;> decide +kernel
      rcases hm i j with hu | he
      · have hz : ((marks i j).map (SurfaceBasisLabel.primaryFactor b)).prod = 0 :=
          Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨.unit, hu, rfl⟩)
        rw [hz, zero_mul, mul_zero]
      · have hp := mt (X.effective.energy_eq_zero_iff b).mp hb
        omega
    · exact mul_zero _

private theorem primary_zero (b : X.Curve) (i j : SurfaceBasisLabel X)
    (h : i.codimension + X.effective.energy b < j.codimension + 1) :
    anticanonicalPrimaryMatrix X b i j = 0 := by
  rw [anticanonicalPrimaryMatrix]
  split
  · exact (by cases X <;> decide +kernel : ∀ u v : SurfaceBasisLabel X,
      u.codimension < v.codimension + 1 → anticanonicalCupMatrix X u v = 0) i j (by omega)
  · rw [Matrix.smul_apply, first_zero b i j h, smul_zero]

/-- Codimension bound for every raised two-point column. The argument retains the full
effective classes in the recursion, including the classical left and right cup actions. -/
theorem calibration_zero (n : ℕ) (b : X.Curve) (i j : SurfaceBasisLabel X)
    (h : i.codimension + X.effective.energy b < j.codimension + (n + 1)) :
    reconstructedCalibrationMatrix X (n + 1) b i j = 0 := by
  induction n generalizing b i j with
  | zero => exact first_zero b i j h
  | succ n ih =>
    rw [reconstructedCalibrationMatrix]
    split
    · rfl
    rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply]
    suffices hs : ∀ t ∈ X.positiveTailSplittings b,
        (anticanonicalPrimaryMatrix X t.1 *
          reconstructedCalibrationMatrix X (n + 1) t.2) i j = 0 by
      rw [Finset.sum_eq_zero hs, Finset.sum_eq_zero, sub_zero, smul_zero]
      intro k _
      by_cases hk : k.codimension < j.codimension + 1
      · have hz := primary_zero 0 k j (by rw [map_zero, add_zero]; exact hk)
        rw [anticanonicalPrimaryMatrix, if_pos rfl] at hz
        rw [hz, mul_zero]
      · rw [ih b i k (by omega), zero_mul]
    intro t ht
    rw [X.positiveTailSplittings_eq,
      X.effective.mem_positiveTailSplittings] at ht
    have he := congrArg X.effective.energy ht.1
    rw [map_add] at he
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i.codimension + X.effective.energy t.1 < k.codimension + 1
    · rw [primary_zero _ _ _ hk, zero_mul]
    · rw [ih t.2 k j (by omega), mul_zero]

/-- A singleton of power at least two uses only genus-zero and genus-one vertices.
At lower powers the dimension equation forces the remaining energy to be at most one. -/
def ancestor (t : State X → ℚ) (b : X.Curve)
    (a : SurfaceBasisLabel X) (e : ℕ) : ℚ :=
  if e ≤ 1 then SurfaceGenusTwoBlowupLowPsi.ancestorValueWith t (oneMarkingKey b a e)
  else oneMarkingSquareValue b a (e - 2)

private theorem ancestor_eq {t : State X → ℚ} (ht : checkTable i 1 t = true)
    (b : X.Curve) (a : SurfaceBasisLabel X) (e : ℕ)
    (he : X.effective.energy b ≤ e) :
    ancestor t b a e =
      ancestorValueWith (SurfaceGenusTwoBlowupRecursion.values i) (oneMarkingKey b a e) := by
  rw [ancestor]
  split
  · rename_i h
    have hp : (oneMarkingKey b a e).totalPsi ≤ 1 := h
    rw [← ancestorValue_low (SurfaceGenusTwoBlowupLowPsi.ancestorValueWith t)
      (oneMarkingKey b a e) rfl hp, ← ancestorValueWith,
      ancestorValueWith_eq_of_table i 1 t (checkTable_sound i 1 t ht) _ rfl (he.trans h)]
    rfl
  · rename_i h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ e by omega)
    rw [Nat.add_sub_cancel, ancestorValueWith, ancestorValue_oneMarking_square]

/-- Transfer one marking using just scalar square contractions and low-power normalizations.
A zero calibration coefficient skips its ancestor without imposing any value there. -/
def transfer (t : State X → ℚ) (b : X.Curve)
    (a : SurfaceBasisLabel X) : ℕ → ℕ → ℚ
  | 0, e => ancestor t b a e
  | n + 1, e => transfer t b a n (e + 1) +
      ∑ s ∈ X.positiveTailSplittings b, ∑ i : SurfaceBasisLabel X,
        let c := reconstructedCalibrationMatrix X (n + 1) s.2 i a
        if c = 0 then 0 else c * ancestor t s.1 i e

private theorem transfer_eq {t : State X → ℚ} (ht : checkTable i 1 t = true)
    (b : X.Curve) (a : SurfaceBasisLabel X) (n e : ℕ)
    (h : X.effective.energy b + 2 ≤ a.codimension + n + e) :
    transfer t b a n e =
      RationalTerms.eval (ancestorValueWith (SurfaceGenusTwoBlowupRecursion.values i))
        (oneMarkingTerms (reconstructedCalibrationMatrix X) b a n e) := by
  have hc := (by cases X <;> decide +kernel : ∀ l : SurfaceBasisLabel X, l.codimension ≤ 2)
  induction n generalizing e with
  | zero =>
    simp only [transfer, oneMarkingTerms, RationalTerms.eval_term, map_one, one_mul,
      Multiset.map_singleton, Multiset.prod_singleton]
    exact ancestor_eq ht b a e (by have := hc a; omega)
  | succ n ih =>
    simp only [transfer, oneMarkingTerms, RationalTerms.eval_add, RationalTerms.eval_sum,
      RationalTerms.eval_scale, RationalTerms.eval_term, Algebra.algebraMap_self_apply,
      one_mul, Multiset.map_singleton, Multiset.prod_singleton, ih (e + 1) (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    rw [X.positiveTailSplittings_eq,
      X.effective.mem_positiveTailSplittings] at hs
    have he := congrArg X.effective.energy hs.1
    rw [map_add] at he
    apply Finset.sum_congr rfl
    intro i _
    split
    · rename_i hz
      rw [hz, zero_mul]
    · rename_i hz
      have hi := mt (calibration_zero n s.2 i a) hz
      have := hc i
      rw [ancestor_eq ht s.1 i e (by omega)]

/-- Singleton expression using a single energy-one terminal table. -/
def singleton (t : State X → ℚ) (b : X.Curve)
    (a : SurfaceBasisLabel X) : ℚ :=
  transfer t b a (X.effective.energy b + 2 - a.codimension) 0

/-- All singleton queries at the dimension-compatible power reduce to the low-energy table.
Lower-genus contractions and calibration still run at the full requested class. -/
theorem accepted {t : State X → ℚ} (ht : checkTable i 1 t = true)
    (b : X.Curve) (a : SurfaceBasisLabel X) :
    queryValue? i (request b a) = some (singleton t b a) := by
  have hc := (by cases X <;> decide +kernel : ∀ l : SurfaceBasisLabel X, l.codimension ≤ 2) a
  rw [← queryValueWith?_eq_of_table i _ (SurfaceGenusTwoBlowupRecursion.values i)
    (fun _ _ ↦ rfl) _ le_rfl, request, queryValueWith?_oneMarking, singleton,
    transfer_eq ht _ _ _ _ (by omega)]

/-- The checked expression supplies all inputs for both higher-energy benchmark layers. -/
theorem accepted_of_table {t : State X → ℚ} (ht : checkTable i 1 t = true) :
    Accepted i (singleton t) := fun b _ _ ↦ accepted ht b

/-- Finite input indices keyed by full curve class and basis label. -/
def inputKeys (X : SurfaceTarget) : Finset (X.Curve × SurfaceBasisLabel X) :=
  ((X.bounded 4).filter (fun b ↦ 2 < X.effective.energy b)) ×ˢ Finset.univ

theorem mem_inputKeys (b : X.Curve) (a : SurfaceBasisLabel X) :
    (b, a) ∈ inputKeys X ↔ 2 < X.effective.energy b ∧ X.effective.energy b ≤ 4 := by
  rw [inputKeys, Finset.mem_product, Finset.mem_filter, X.bounded_eq,
    X.effective.mem_bounded, and_iff_left (Finset.mem_univ a), and_comm]

/-- Each singleton key denotes a distinct ordered query. -/
theorem request_injective :
    Function.Injective (fun p : X.Curve × SurfaceBasisLabel X ↦
      request p.1 p.2) := by
  intro p r h
  exact Prod.ext (congrArg SurfaceQuery.beta h)
    (congrArg SurfaceInsertion.label (List.cons.inj (congrArg SurfaceQuery.insertions h)).1)

/-- The finite table test requires precisely the singleton equalities in the two energy layers. -/
theorem accepted_iff (i : Fin X.blowups) (v : X.Curve → SurfaceBasisLabel X → ℚ) :
    Accepted i v ↔ ∀ p ∈ inputKeys X, queryValue? i (request p.1 p.2) = some (v p.1 p.2) := by
  constructor
  · rintro h ⟨b, a⟩ hp
    obtain ⟨h3, h4⟩ := (mem_inputKeys b a).mp hp
    exact h b h3 h4 a
  · intro h b h3 h4 a
    exact h (b, a) ((mem_inputKeys b a).mpr ⟨h3, h4⟩)

/-- All required inputs themselves satisfy the original genus, degree and dimension bounds. -/
theorem input_domain {b : X.Curve} {a : SurfaceBasisLabel X}
    (h : (b, a) ∈ inputKeys X) : FewMarkingQuery (request b a) := by
  obtain ⟨h3, h4⟩ := (mem_inputKeys b a).mp h
  have hn : b ≠ 0 := fun he ↦ (ne_of_gt (show 0 < X.effective.energy b by omega))
    ((X.effective.energy_eq_zero_iff _).mpr he)
  refine ⟨rfl, hn, h4, ?_⟩
  apply (mem_dimensionShapes_iff b (by omega) (request b a).insertions).mp
  exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))

/-- Exact-match lookup in one class of the singleton table. -/
def lookup (b : X.Curve) (v : SurfaceBasisLabel X → ℚ)
    (q : SurfaceQuery X) : Option ℚ :=
  match q.insertions with
  | [s] => if request b s.label = q then some (v s.label) else none
  | _ => none

private theorem lookup_sound (b : X.Curve) (v : SurfaceBasisLabel X → ℚ)
    (h : ∀ a, queryValue? i (request b a) = some (v a))
    (q : SurfaceQuery X) (z : ℚ) (hz : lookup b v q = some z) :
    queryValue? i q = some z := by
  unfold lookup at hz
  split at hz
  · rename_i s _
    split at hz
    · rename_i he
      rw [← he, ← Option.some.inj hz]
      exact h s.label
    · contradiction
  · contradiction

/-- Evaluate a singleton or an ordered marked reduction from one class's singleton table. -/
def evaluate? (v : SurfaceBasisLabel X → ℚ) (q : SurfaceQuery X) : Option ℚ :=
  if q.insertions.length = 1 then lookup q.beta v q
  else markedPairValueWith? (lookup q.beta v) q

/-- The precise rational output is certified by the original surface evaluator or a marked law. -/
theorem evaluate_checked {v : SurfaceBasisLabel X → ℚ} {q : SurfaceQuery X} {z : ℚ}
    (h : ∀ a, queryValue? i (request q.beta a) = some (v a))
    (hz : evaluate? v q = some z) : CheckedDescendant i q z := by
  unfold evaluate? at hz
  split at hz
  · exact .mixed (lookup_sound q.beta v h q z hz)
  · exact markedPairValueWith?_checked i (lookup_sound q.beta v h) hz

private theorem lookup_some (b : X.Curve) (v : SurfaceBasisLabel X → ℚ)
    (q : SurfaceQuery X) :
    (lookup b v q).isSome = (lookup b 0 q).isSome := by
  unfold lookup
  split
  · split <;> rfl
  · rfl

private theorem weighted_some (b : X.Curve) (v : SurfaceBasisLabel X → ℚ) (c : ℚ)
    (d : X.Curve) (s : SurfaceInsertion X) :
    (weightedSingleton? (lookup b v) c d s).isSome =
      (weightedSingleton? (lookup b 0) c d s).isSome := by
  unfold weightedSingleton?
  split
  · rfl
  · simp only [Option.isSome_map, lookup_some b v]

private theorem bind_map_some (x y : Option ℚ) :
    (x.bind fun a ↦ y.map (a + ·)).isSome = (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl

/-- Table entries affect the returned value, but success depends only on the requested keys. -/
theorem evaluate_some (v : SurfaceBasisLabel X → ℚ) (q : SurfaceQuery X) :
    (evaluate? v q).isSome = (evaluate? 0 q).isSome := by
  unfold evaluate?
  split
  · exact lookup_some ..
  · cases hu : unitPairReduction? q with
    | some p =>
      obtain ⟨rule, s⟩ := p
      simp only [markedPairValueWith?, hu, Option.isSome_map, lookup_some q.beta v]
    | none =>
      cases hd : divisorPairReduction? q with
      | none => simp only [markedPairValueWith?, hu, divisorPairValueWith?, hd]
      | some p =>
        obtain ⟨d, s⟩ := p
        simp only [markedPairValueWith?, hu, divisorPairValueWith?, hd, bind_map_some,
          weighted_some q.beta v]

/-- Membership in previously recorded exceptional and zero-divisor slices is excluded here.
The all-zero table tests only whether the necessary singleton requests exist. -/
def fresh (q : SurfaceQuery X) : Bool :=
  (evaluate? 0 q).isSome && (exceptionalPointQueryValue? q).isNone &&
    (zeroDivisorPair? q).isNone && (exceptionalDivisorPair? q).isNone

theorem fresh_iff (q : SurfaceQuery X) :
    fresh q = true ↔ (evaluate? 0 q).isSome = true ∧ exceptionalPointQueryValue? q = none ∧
      zeroDivisorPair? q = none ∧ exceptionalDivisorPair? q = none := by
  simp only [fresh, Bool.and_eq_true, Option.isNone_iff_eq_none, and_assoc]

/-- At a fixed curve class the basis input equalities suffice for every new marked request. -/
theorem fresh_checked {q : SurfaceQuery X} (hq : fresh q = true)
    {v : SurfaceBasisLabel X → ℚ}
    (h : ∀ a, queryValue? i (request q.beta a) = some (v a)) :
    ∃ z, evaluate? v q = some z ∧ CheckedDescendant i q z := by
  have hs := (evaluate_some v q).trans ((fresh_iff q).mp hq).1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨z, hz, evaluate_checked h hz⟩

/-- Additional singleton and marked queries in one energy slice of the original benchmark. -/
def rows (X : SurfaceTarget) (e : ℕ) : Finset (SurfaceQuery X) :=
  (fewMarkingsAtEnergy X e).filter (fun q ↦ fresh q = true)

/-- The two higher-energy slices of the fixed benchmark. -/
def additional (X : SurfaceTarget) := rows X 3 ∪ rows X 4

theorem mem_additional (q : SurfaceQuery X) :
    q ∈ additional X ↔
      FewMarkingQuery q ∧ 2 < X.effective.energy q.beta ∧ fresh q = true := by
  simp only [additional, rows, Finset.mem_union, Finset.mem_filter, mem_fewMarkingsAtEnergy_iff]
  constructor
  · rintro (⟨⟨h, he⟩, hf⟩ | ⟨⟨h, he⟩, hf⟩) <;> exact ⟨h, by omega, hf⟩
  · rintro ⟨h, he, hf⟩
    have h4 := h.2.2.1
    rcases (show X.effective.energy q.beta = 3 ∨
      X.effective.energy q.beta = 4 by omega) with h3 | h4
    · exact .inl ⟨⟨h, h3⟩, hf⟩
    · exact .inr ⟨⟨h, h4⟩, hf⟩

/-- The certified output at each new request, conditional only on the singleton table. -/
theorem additional_checked {v : X.Curve → SurfaceBasisLabel X → ℚ}
    (h : Accepted i v) {q : SurfaceQuery X} (hq : q ∈ additional X) :
    FewMarkingQuery q ∧ ∃ z, evaluate? (v q.beta) q = some z ∧ CheckedDescendant i q z := by
  obtain ⟨hd, he, hf⟩ := (mem_additional q).mp hq
  exact ⟨hd, fresh_checked hf (h q.beta he hd.2.2.1)⟩

/-- Two certified tables, even if obtained by different reductions, return the same
rational number at each of the new labelled requests. -/
theorem evaluate_eq {v w : X.Curve → SurfaceBasisLabel X → ℚ}
    (hv : Accepted i v) (hw : Accepted i w) {q : SurfaceQuery X} (hq : q ∈ additional X) :
    evaluate? (v q.beta) q = evaluate? (w q.beta) q := by
  obtain ⟨hd, he, _⟩ := (mem_additional q).mp hq
  have h : v q.beta = w q.beta := by
    funext a
    exact Option.some.inj ((hv q.beta he hd.2.2.1 a).symm.trans (hw q.beta he hd.2.2.1 a))
  rw [h]

/-- Count the selected requests separately at each full class by solving for the last power. -/
theorem card_eq (X : SurfaceTarget) (e : ℕ) (he : 0 < e) (h4 : e ≤ 4) :
    (rows X e).card =
      ∑ b ∈ (X.bounded e).filter (fun b ↦ X.effective.energy b = e),
        ((dimensionShapes X e).filter (fun m ↦ fresh ⟨2, b, m⟩ = true)).card := by
  rw [rows, fewMarkingsAtEnergy_eq_shapes X e he h4, Finset.filter_biUnion]
  simp_rw [Finset.filter_image]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro b _
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg SurfaceQuery.insertions h)
  · intro b _ c _ hbc
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hq'
    exact hbc (congrArg SurfaceQuery.beta heq).symm

/-- The two higher energy slices are disjoint, preserving both marking orders. -/
theorem card_additional_eq (X : SurfaceTarget) :
    (additional X).card = (rows X 3).card + (rows X 4).card := by
  have hd : Disjoint (rows X 3) (rows X 4) := by
    apply Finset.disjoint_left.mpr
    intro q h3 h4
    simp only [rows, Finset.mem_filter, mem_fewMarkingsAtEnergy_iff] at h3 h4
    exact (by decide : 3 ≠ 4) (h3.1.2.symm.trans h4.1.2)
  rw [additional, Finset.card_union_of_disjoint hd]

end AxiomaticGW.SurfaceGenusTwo.SingletonTransfer
