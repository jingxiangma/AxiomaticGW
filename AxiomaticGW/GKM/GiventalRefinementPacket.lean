/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalRefinementEnumeration
public import AxiomaticGW.GKM.GiventalActionTensor

/-!
# Automorphism normalization of a Givental packet on an ordered boundary

The numbered refinement sum divides by both graph automorphism orders. A raw
stratum basis vector therefore contributes its input order times that sum.
The division already present in the Givental coefficient cancels this factor.
The construction here takes values in the formal module on marked decorated graphs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementPacket
open GiventalGraphAction GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction
open GiventalBoundaryType GiventalRefinementOrbits GiventalRefinementTransport
open GiventalRefinementEnumeration
variable {S : Type} [Fintype S] {g N : ℕ}

/-- The decorated automorphism order descends to the input stratum isomorphism class. -/
def order (x : TautologicalStratum g S) : ℕ :=
  Quotient.liftOn x (fun P ↦ P.1.automorphismCount) fun _ _ ⟨a⟩ ↦ a.automorphismCount_eq

theorem order_pos (x : TautologicalStratum g S) : 0 < order x := by
  induction x using Quotient.inductionOn with
  | _ P => exact P.1.automorphismCount_pos

/-- Formal refinement of a raw stratum basis vector. The input keeps all its numbered maps. -/
def rawBasis (x : TautologicalStratum g S) (B : OrderedBoundary S) : MarkedClass S →₀ ℚ :=
  (order x : ℚ) • onStratum x B

open Classical in
/-- At a fixed refinement incidence the raw convention divides by precisely the
refinement's automorphism order. -/
theorem raw_numbered (G H : DecoratedStableGraph S) (B : OrderedBoundary S) :
    (H.automorphismCount : ℚ) • numbered G H B = (G.automorphismCount : ℚ)⁻¹ •
      ∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
        markedContribution m := by
  have h : (H.automorphismCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'
  unfold numbered
  rw [smul_smul]
  congr 1
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

open Classical in
/-- The two input conventions agree at every underlying bare incidence, so the
whole raw basis has a presentation formula using just the refinement denominators. -/
theorem rawBasis_mk (H : DecoratedStableGraph S) (B : OrderedBoundary S) :
    rawBasis (TautologicalStratum.mk H rfl) B = ∑ x ∈ candidates H,
      let G := bare x.out.1.graph
      (G.automorphismCount : ℚ)⁻¹ •
        ∑ m : Maps G H with ContractsTo m ∧ Nonempty (B.Contraction m.boundary),
          markedContribution m := by
  classical
  rw [rawBasis, onStratum_mk, expansion, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : coefficient x H B = numbered (bare x.out.1.graph) H B := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [hx]
  exact raw_numbered _ _ _

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Extend rational formal graph coefficients to the packet algebra. -/
def extend (w : MarkedClass S →₀ ℚ) : MarkedClass S →₀ K :=
  w.mapRange (algebraMap ℚ K) (map_zero _)

theorem extend_apply (w : MarkedClass S →₀ ℚ) (q : MarkedClass S) :
    extend K w q = algebraMap ℚ K (w q) := rfl

/-- The linear extension on raw stratum basis vectors, over the packet coefficient ring. -/
def action (B : OrderedBoundary S) :
    (TautologicalStratum g S →₀ K) →ₗ[K] (MarkedClass S →₀ K) :=
  Finsupp.linearCombination K (fun x ↦ extend K (rawBasis x B))

theorem action_single (B : OrderedBoundary S) (x : TautologicalStratum g S) (r : K) :
    action K B (Finsupp.single x r) = r • extend K (rawBasis x B) :=
  Finsupp.linearCombination_single _ _ _

variable {K} {ι W : Type*} [Fintype ι]

/-- Remove the division by the input's decorated automorphism order from one already
normalized scalar. The equality holds in any rational algebra, including finite-energy quotients. -/
theorem coefficient_order (J : Factors N K ι W) (H : DecoratedStableGraph S) (a : S → W) :
    J.coefficient H a * algebraMap ℚ K (H.automorphismCount : ℚ) = ∑ c, J.colored H c a := by
  have h : (H.automorphismCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr H.automorphismCount_pos.ne'
  unfold Factors.coefficient
  rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]

/-- The normalized packet coefficient on a raw basis vector has exactly one copy of
the input-order division. Equivalently use the unrestricted colour sum on the normalized
refinement expansion. -/
theorem coefficient_rawBasis (J : Factors N K ι W) (H : DecoratedStableGraph S)
    (a : S → W) (B : OrderedBoundary S) :
    J.coefficient H a • extend K (rawBasis (TautologicalStratum.mk H rfl) B) =
      (∑ c, J.colored H c a) • extend K (expansion H B) := by
  ext q
  simp only [Finsupp.smul_apply, extend_apply, rawBasis, onStratum_mk, smul_eq_mul, map_mul]
  change J.coefficient H a * (algebraMap ℚ K (H.automorphismCount : ℚ) * _) = _
  rw [← mul_assoc, coefficient_order]

/-- The finite packet on raw input strata, with its original normalized coefficients. -/
def input (J : Factors N K ι W) (g : ℕ) (a : S → W) : TautologicalStratum g S →₀ K := by
  classical
  exact ∑ x ∈ TautologicalStratum.boundedStrata S g N, Finsupp.single x (J.stratumCoefficient x a)

/-- The formal Givental packet on the prescribed ordered boundary. -/
def packet (J : Factors N K ι W) (g : ℕ) (a : S → W) (B : OrderedBoundary S) :
    MarkedClass S →₀ K :=
  action K B (input J g a)

open Classical in
theorem packet_raw (J : Factors N K ι W) (g : ℕ) (a : S → W) (B : OrderedBoundary S) :
    packet J g a B = ∑ x ∈ TautologicalStratum.boundedStrata S g N,
      J.stratumCoefficient x a • extend K (rawBasis x B) := by
  simp only [packet, input, map_sum, action_single]

/-- Both sides are evaluated on an actual representative: the term is zero outside
the precision of the jet. -/
theorem stratum_rawBasis (J : Factors N K ι W) (x : TautologicalStratum g S)
    (a : S → W) (B : OrderedBoundary S) :
    J.stratumCoefficient x a • extend K (rawBasis x B) =
      if x.codimension ≤ N then (∑ c, J.colored x.out.1 c a) • extend K (onStratum x B)
      else 0 := by
  let P := x.out
  have hg := P.2
  have hx : TautologicalStratum.mk P.1 hg = x := Quotient.out_eq x
  change _ = if x.codimension ≤ N then (∑ c, J.colored P.1 c a) • _ else 0
  generalize hP : P = Q at hg hx ⊢
  subst x
  change (if Q.1.codimension ≤ N then J.coefficient Q.1 a else 0) • _ =
    if Q.1.codimension ≤ N then _ else _
  split_ifs with hd
  · have h := coefficient_rawBasis J Q.1 a B
    obtain ⟨H, hgen⟩ := Q
    subst g
    exact h
  · rw [zero_smul]

open Classical in
/-- The bounded graph packet written with unrestricted colour sums and one
normalized refinement per input stratum. -/
theorem packet_colored (J : Factors N K ι W) (g : ℕ) (a : S → W) (B : OrderedBoundary S) :
    packet J g a B = ∑ x ∈ TautologicalStratum.boundedStrata S g N,
      (∑ c, J.colored x.out.1 c a) • extend K (onStratum x B) := by
  rw [packet_raw]
  apply Finset.sum_congr rfl
  intro x hx
  rw [stratum_rawBasis, if_pos (TautologicalStratum.codimension_le_of_mem_boundedStrata S g N x hx)]

section Novikov
open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
variable {Λ : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] {D : EffectiveCurveMonoid Λ}
  {E : ℕ} [DecidableEq ι] {η δ : ι → NovikovSeries D K}
  {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- All vertex, leg, edge and translation factors are multiplied in the retained
energy quotient before taking any curve coefficient. -/
def movingPacket (c : Certified D E N η δ R T) (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) : MarkedClass S →₀ Coefficients D K E :=
  packet (factors c) g a B

omit [DecidableEq Λ] in
/-- A rational combinatorial multiplicity is constant in curve degree. -/
theorem coeffAt_rational_mul (β : {b // b ∈ D.bounded E}) (c : Coefficients D K E) (r : ℚ) :
    coeffAt β (c * algebraMap ℚ (Coefficients D K E) r) = coeffAt β c * algebraMap ℚ K r := by
  classical
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective c
  change coeffAt β (project D E f * project D E (NovikovSeries.C D (algebraMap ℚ K r))) = _
  rw [mul_comm, ← map_mul, coeffAt_project]
  change NovikovSeries.coeff D β.val (NovikovSeries.monomial D 0 (algebraMap ℚ K r) * f) =
    coeffAt β (project D E f) * algebraMap ℚ K r
  rw [NovikovSeries.coeff_monomial_zero_mul, coeffAt_project, mul_comm]
  rfl

open Classical in
/-- Extract one full effective curve class from the completed packet. Each coloured
graph is multiplied in the Novikov ring, including the moving marked states. -/
theorem curve_coefficient (c : Certified D E N η δ R T) (g : ℕ) (a : S → ι → NovikovSeries D K)
    (B : OrderedBoundary S) (β : {b // b ∈ D.bounded E}) (q : MarkedClass S) :
    coeffAt β (movingPacket c g a B q) = ∑ x ∈ TautologicalStratum.boundedStrata S g N,
      (∑ colors, coeffAt β ((factors c).colored x.out.1 colors a)) *
        algebraMap ℚ K (onStratum x B q) := by
  classical
  rw [movingPacket, packet_colored, Finsupp.finsetSum_apply]
  change coeffAtLinear β (∑ x ∈ _, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  change coeffAt β ((∑ colors, (factors c).colored x.out.1 colors a) *
    algebraMap ℚ (Coefficients D K E) (onStratum x B q)) = _
  rw [coeffAt_rational_mul]
  apply congrArg (· * _)
  exact map_sum (coeffAtLinear β) _ _

end Novikov
end AxiomaticGW.GKM.GiventalRefinementPacket
