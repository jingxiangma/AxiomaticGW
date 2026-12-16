/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticOrbits
public import AxiomaticGW.GKM.GiventalNodeLeg
public import AxiomaticGW.Tautological.LegPsiRealization

/-! # The two attaching powers in an ordered elliptic sum

A choice of exponents at the node consumes part of the combined source
degree. Lower both powers together and carry the sign on the right flag
through the change of variables.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticPowers

open GiventalEllipticPair (Pair)
open GiventalNodeLeg (added power lowerStratum addLegPsi_lowerStratum
  lowerStratum_addLegPsi power_addLegPsi degree_add power_le)
open PrimitiveCubicEllipticOrbits (sources mem_sources)
open StrataModule (basis)

/-- Add powers to the two node markings independently. -/
def shift (p : Pair) (l r : ℕ) : Pair :=
  (p.1.addLegPsi (added _ l), p.2.addLegPsi (added _ r))

/-- Consume the two powers used by the divided difference. -/
def lower (p : Pair) (l r : ℕ) : Pair :=
  (lowerStratum p.1 l, lowerStratum p.2 r)

private theorem restore (p : Pair) (l r : ℕ) (hl : l ≤ power p.1) (hr : r ≤ power p.2) :
    shift (lower p l r) l r = p :=
  Prod.ext (addLegPsi_lowerStratum p.1 l hl) (addLegPsi_lowerStratum p.2 r hr)

private theorem budget (p : Pair) (l r n : ℕ) :
    shift p l r ∈ sources n ↔ l + r ≤ n ∧ p ∈ sources (n - (l + r)) := by
  simp only [mem_sources, shift, degree_add]
  omega

private def terms (n : ℕ) :=
  (sources n).sigma fun p ↦ Finset.range (power p.1 + 1) ×ˢ Finset.range (power p.2 + 1)

private theorem mem_terms (n : ℕ) (p : Pair) (l r : ℕ) :
    (⟨p, l, r⟩ : Σ _ : Pair, ℕ × ℕ) ∈ terms n ↔
      p ∈ sources n ∧ l ≤ power p.1 ∧ r ≤ power p.2 := by
  simp only [terms, Finset.mem_sigma, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]

/-- Group by total order, then by the power at the second flag. The source
bound decreases by the total power before the gluing contributes degree one. -/
theorem reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → Pair → Pair → M) :
    (∑ p ∈ sources n, ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
      f l r (lower p l r) p) =
      ∑ m : Fin (n + 1), ∑ r ∈ Finset.range (m.val + 1), ∑ p ∈ sources (n - m.val),
        f (m.val - r) r p (shift p (m.val - r) r) := by
  simp only [← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let up := fun t : Σ m : Fin (n + 1), ℕ × Pair ↦
    (⟨shift t.2.2 (t.1.val - t.2.1) t.2.1, t.1.val - t.2.1, t.2.1⟩ : Σ _ : Pair, ℕ × ℕ)
  have bound (p : Pair) (l r : ℕ) (ht : (⟨p, l, r⟩ : Σ _ : Pair, ℕ × ℕ) ∈ terms n) :
      l + r < n + 1 := by
    obtain ⟨hp, hl, hr⟩ := (mem_terms ..).mp ht
    rw [mem_sources] at hp
    have := power_le p.1
    have := power_le p.2
    omega
  refine Finset.sum_bij'
    (fun t ht ↦ ⟨⟨t.2.1 + t.2.2, bound _ _ _ ht⟩, t.2.2, lower t.1 t.2.1 t.2.2⟩)
    (fun t _ ↦ up t) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, l, r⟩ ht
    obtain ⟨hp, hl, hr⟩ := (mem_terms ..).mp ht
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, ((budget _ l r n).mp ((restore p l r hl hr).symm ▸ hp)).2⟩
  · rintro ⟨m, r, p⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_range, Nat.lt_succ_iff] at ht
    refine (mem_terms ..).mpr ⟨(budget ..).mpr ?_, ?_, ?_⟩
    · rw [Nat.sub_add_cancel ht.1]
      exact ⟨Nat.lt_succ_iff.mp m.isLt, ht.2⟩
    · simp only [shift, power_addLegPsi, Nat.le_add_left]
    · simp only [shift, power_addLegPsi, Nat.le_add_left]
  · rintro ⟨p, l, r⟩ ht
    obtain ⟨_, hl, hr⟩ := (mem_terms ..).mp ht
    simp only [up, Nat.add_sub_cancel, restore p l r hl hr]
  · rintro ⟨m, r, p⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_range, Nat.lt_succ_iff] at ht
    apply Sigma.ext
    · exact Fin.ext (Nat.sub_add_cancel ht.1)
    · apply heq_of_eq
      simp only [up, lower, shift, lowerStratum_addLegPsi]
  · rintro ⟨p, l, r⟩ ht
    obtain ⟨_, hl, hr⟩ := (mem_terms ..).mp ht
    simp only [Nat.add_sub_cancel, restore p l r hl hr]

/-- Realize a single added node power as multiplication on the elliptic factor. -/
theorem realize {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    {V : Type} [Fintype V] (Z : StrataRealization C 1 (Option V)) (P : PsiClasses C)
    (s : StableArity 1 (Option V)) (hZ : Z.LegPsiCompatible P s)
    (x : TautologicalStratum 1 (Option V)) (l : ℕ) :
    Z.map (basis (x.addLegPsi (added V l))) =
      P.psi 1 _ s none ^ l * Z.map (basis x) := by
  classical
  have h : added V l = Pi.single none l := by
    funext t
    cases t with
    | none => rw [Pi.single_eq_same]; rfl
    | some v => rw [Pi.single_eq_of_ne (Option.some_ne_none v)]; rfl
  rw [h, Z.map_addLegPsi_single P s hZ, mul_comm]

end AxiomaticGW.GKM.PrimitiveCubicEllipticPowers
