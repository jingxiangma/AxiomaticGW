/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementSupport

/-! # Evaluation of a curve coefficient on a boundary normalization

A ground-linear realization of the marked graphs can be applied to the entire
finite packet. Applying it before collecting the inputs produces the same class.
Each normalized source weight is extracted after multiplication in the Novikov
quotient. The support remembers the genus and the actual ordered boundary.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementEvaluation
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementEnumeration
open GiventalRefinementPacket GiventalRefinementSupport

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E N : ℕ}
  {η δ : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K} {S : Type} [Fintype S]

local instance : Algebra K (Coefficients D K E) := baseAlgebra D K E
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The full finitely supported class on marked outputs for a retained curve class. -/
def curvePacket (c : Certified D E N η δ R T) (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) (β : {b // b ∈ D.bounded E}) : MarkedClass S →₀ K :=
  Finsupp.mapRange.linearMap (coeffAtLinear β) (movingPacket c g a B)

open Classical in
/-- In the raw stratum convention the coefficients are the same weights as the
ambient packet; the boundary multiplicity and excess live in the basis expansion. -/
theorem curvePacket_raw (c : Certified D E N η δ R T) (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) (β : {b // b ∈ D.bounded E}) :
    curvePacket c g a B β = ∑ x ∈ TautologicalStratum.boundedStrata S g N,
      coeffAt β ((factors c).stratumCoefficient x a) • extend K (rawBasis x B) := by
  classical
  ext q
  change coeffAt β (packet (factors c) g a B q) = _
  rw [packet_raw, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  change coeffAtLinear β (∑ x ∈ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  exact coeffAt_rational_mul β _ _

/-- The marked output of a retained packet cannot move to another genus or
another ordered boundary. After cutting it is in one of the input degrees through
the submitted Taylor order. -/
theorem curvePacket_support (c : Certified D E N η δ R T) (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) (β : {b // b ∈ D.bounded E}) (q : MarkedClass S)
    (hq : q ∈ (curvePacket c g a B β).support) :
    Eligible B q ∧ genus q = g ∧ 1 ≤ markedCodimension q ∧ markedCodimension q ≤ N + 1 := by
  classical
  have h := Finsupp.mem_support_iff.mp hq
  rw [curvePacket_raw, Finsupp.finsetSum_apply] at h
  obtain ⟨x, hx, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hs : q ∈ (onStratum x B).support := by
    apply Finsupp.mem_support_iff.mpr
    intro hz
    apply hn
    simp only [Finsupp.smul_apply, extend_apply, rawBasis, smul_eq_mul, hz, mul_zero, map_zero]
  obtain ⟨hb, hg, hd⟩ := onStratum_support x B q hs
  obtain hbound := TautologicalStratum.codimension_le_of_mem_boundedStrata S g N x hx
  exact ⟨hb, hg, by omega, by omega⟩

open Classical in
/-- Cut and realize every marked term after extracting the requested curve class.
Equivalently apply the same linear realization to each source expansion and use the
original normalized source weight. -/
theorem realize_curvePacket {M : Type*} [AddCommMonoid M] [Module K M]
    (L : (MarkedClass S →₀ K) →ₗ[K] M) (c : Certified D E N η δ R T)
    (g : ℕ) (a : S → ι → NovikovSeries D K) (B : OrderedBoundary S)
    (β : {b // b ∈ D.bounded E}) :
    L (curvePacket c g a B β) = ∑ x ∈ TautologicalStratum.boundedStrata S g N,
      coeffAt β ((factors c).stratumCoefficient x a) • L (extend K (rawBasis x B)) := by
  rw [curvePacket_raw, map_sum]
  apply Finset.sum_congr rfl
  exact fun _ _ ↦ map_smul L _ _

open Classical in
/-- A dimension bound for the cut realizations permits evaluating the packet with
only the input strata through that dimension, including when the jet is shorter. -/
theorem realize_curvePacket_at {M : Type*} [AddCommMonoid M] [Module K M]
    (L : (MarkedClass S →₀ K) →ₗ[K] M) (c : Certified D E N η δ R T)
    (g : ℕ) (a : S → ι → NovikovSeries D K) (B : OrderedBoundary S)
    (β : {b // b ∈ D.bounded E}) (d : ℕ)
    (hd : ∀ x : TautologicalStratum g S, d < x.codimension → L (extend K (rawBasis x B)) = 0) :
    L (curvePacket c g a B β) = ∑ x ∈ TautologicalStratum.boundedStrata S g (min N d),
      coeffAt β ((factors c).stratumCoefficient x a) • L (extend K (rawBasis x B)) := by
  rw [realize_curvePacket]
  symm
  apply Finset.sum_subset
  · intro x hx
    exact (TautologicalStratum.mem_boundedStrata ..).mpr
      (((TautologicalStratum.mem_boundedStrata ..).mp hx).trans (min_le_left _ _))
  · intro x hx hn
    have high : d < x.codimension := by
      by_contra! h
      exact hn ((TautologicalStratum.mem_boundedStrata ..).mpr
        (le_min ((TautologicalStratum.mem_boundedStrata ..).mp hx) h))
    rw [hd x high, smul_zero]

end AxiomaticGW.GKM.GiventalRefinementEvaluation
