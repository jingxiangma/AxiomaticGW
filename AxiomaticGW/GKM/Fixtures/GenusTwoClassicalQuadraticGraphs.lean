/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticFrame
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalDivisor
public import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliEdge
public import AxiomaticGW.GKM.Fixtures.HodgeKappaCorolla
public import AxiomaticGW.GKM.Fixtures.HodgeBoundarySquareCertificate

/-! # The one-marked genus-two classical graph weights in codimension two

The seventeen labeled decorated strata are evaluated from the genus and kappa
insertions at every vertex, the external inverse loop, the two ordered powers
on each internal edge, and the decorated automorphism group. The comparison
uses the original full-stable admcycles monomial frame.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuadratic
open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open AdmcyclesHodgeStrataCandidates
open HodgeBoundarySquareRows (columns half)
open PowerSeries TensorProduct
noncomputable section

/-- Genus, powers of κ₁ and κ₂ at each vertex, the external ψ exponent,
both flag exponents at each edge, and the decorated automorphism order. -/
structure Decorations where
  /-- The genus and the powers of κ₁ and κ₂ at each vertex, in vertex order. -/
  vertices : List (ℕ × ℕ × ℕ)
  /-- The ψ exponent at the external marking. -/
  marking : ℕ
  /-- The ordered ψ exponents of the two flags of each edge, in edge order. -/
  flags : List (ℕ × ℕ)
  /-- The order of the decorated graph automorphism group. -/
  symmetry : ℕ
deriving DecidableEq

/-- Extract the decorations and symmetry used in the quadratic weight. -/
def decorations (G : DecoratedStableGraph (Fin 1)) : Decorations :=
  ⟨List.ofFn (fun v ↦ (G.graph.genus v, G.kappaPower v 1, G.kappaPower v 2)),
    G.legPsiPower 0, List.ofFn (fun e ↦ (G.halfEdgePsiPower e 0, G.halfEdgePsiPower e 1)),
    G.automorphismCount⟩

/-- The integer decorations and exact graph orders in the held boundary-square frame. -/
def profiles : Fin 17 → Decorations :=
  ![⟨[(2, 0, 1)], 0, [], 1⟩,
    ⟨[(2, 2, 0)], 0, [], 1⟩,
    ⟨[(2, 1, 0)], 1, [], 1⟩,
    ⟨[(2, 0, 0)], 2, [], 1⟩,
    ⟨[(1, 0, 0), (1, 1, 0)], 0, [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (1, 0, 0)], 1, [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (1, 0, 0)], 0, [(0, 1)], 1⟩,
    ⟨[(1, 0, 0), (0, 0, 0), (1, 0, 0)], 0, [(0, 0), (0, 0)], 2⟩,
    ⟨[(1, 1, 0), (1, 0, 0)], 0, [(0, 0)], 1⟩,
    ⟨[(1, 0, 0), (1, 0, 0)], 0, [(1, 0)], 1⟩,
    ⟨[(1, 1, 0)], 0, [(0, 0)], 2⟩,
    ⟨[(1, 0, 0)], 0, [(1, 0)], 1⟩,
    ⟨[(1, 0, 0)], 1, [(0, 0)], 2⟩,
    ⟨[(0, 0, 0), (1, 0, 0)], 0, [(0, 0), (0, 0)], 2⟩,
    ⟨[(0, 0, 0), (1, 0, 0)], 0, [(0, 0), (0, 0)], 2⟩,
    ⟨[(0, 0, 0), (1, 0, 0)], 0, [(0, 0), (0, 0)], 2⟩,
    ⟨[(0, 0, 0)], 0, [(0, 0), (0, 0)], 8⟩]

/-- In particular the double loop has order eight. Decorating one branch
of a single loop breaks its branch-exchange automorphism. -/
theorem profiles_checked : ∀ j, decorations (representative j) = profiles j := by
  simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

/-- The three possible external inverse-loop coefficients through codimension two. -/
def leg (b : Coefficient) : ℕ → Coefficient
  | 0 => 1
  | 1 => -b
  | 2 => b ^ 2 / 2
  | _ => 0

/-- The edge itself has codimension one, leaving at most one incident ψ. -/
def flag (e b : Coefficient) : ℕ × ℕ → Coefficient
  | (0, 0) => e * b
  | (0, 1) | (1, 0) => -(e * b ^ 2 / 2)
  | _ => 0

variable (X : SurfaceTarget) (i : Index X)

theorem leg_native (p : Fin 3) :
    leg (EllipticClassicalDiagonal.diagonal X i) p.val =
      coeff p.val (evalNegHom (ClassicalBernoulliLoop.entry X i)) := by
  fin_cases p
  all_goals norm_num [leg, evalNegHom, coeff_rescale, ClassicalBernoulliLoop.linear_entry,
    ClassicalBernoulliLoop.quadratic_entry, coeff_zero_eq_constantCoeff_apply,
    ClassicalBernoulliLoop.constant_entry]

theorem flag_native (p q : ℕ) (hpq : p + q ≤ 1) :
    flag ((request X).euler i) (EllipticClassicalDiagonal.diagonal X i) (p, q) =
      coeff q (coeff p (ClassicalBernoulliLoop.bivector X i)) := by
  have h := ClassicalBernoulliLoop.first_flags X i
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by omega
  · rw [ClassicalBernoulliLoop.constant_bivector, EllipticClassicalDiagonal.edge, mul_comm]
    rfl
  · exact h.1.symm
  · exact (h.2.trans h.1).symm

/-- Kappa coefficients from the unordered two-mark translation, after the κ₂
piece from the double pushforward cancels the cubic one-mark translation. -/
def translation (b : Coefficient) : ℕ × ℕ → Coefficient
  | (0, 0) => 1
  | (1, 0) => b
  | (2, 0) => b ^ 2 / 2
  | _ => 0

/-- Before realization the two forgotten markings contribute κ₁² + κ₂.
The second summand is canceled by the actual cubic Bernoulli translation. -/
theorem translation_cancellation {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V) :
    (coeff 2 (ClassicalBernoulliLoop.translation X i)^2 / 2) ⊗ₜ[ℚ]
        ev (CorollaForgetful.push 2 (Fin 1) HodgeDegreeOneRealization.stable
          (Finsupp.single 1 1) 1) +
      (coeff 3 (ClassicalBernoulliLoop.translation X i)) ⊗ₜ[ℚ] ev (StrataModule.basis
        (TautologicalStratum.kappaGenerator 2 (Fin 1) HodgeDegreeOneRealization.stable 2)) =
      translation (EllipticClassicalDiagonal.diagonal X i) (2, 0) ⊗ₜ[ℚ]
        ev (StrataModule.basis rawGraph21) := by
  rw [HodgeKappaCorolla.actual_two_term_push, map_add, TensorProduct.tmul_add,
    (ClassicalBernoulliLoop.translation_coefficients X i).2.2,
    ClassicalBernoulliLoop.cubic_translation, TensorProduct.neg_tmul, add_neg_cancel_right]
  rfl

/-- Product of all canonical TFT vertices, unit translations, leg and flags,
divided once by the decorated graph symmetry. -/
def weight (e b a : Coefficient) (G : Decorations) : Coefficient :=
  a * (G.vertices.map (fun v ↦ e⁻¹ * e ^ v.1 * translation b v.2)).prod *
    leg b G.marking * (G.flags.map (flag e b)).prod / (G.symmetry : Coefficient)

set_option maxHeartbeats 1500000 in
-- Simplify the seventeen distinct products of vertex and flag factors.
/-- The PPZ weight of every decoded graph before summation. -/
theorem weight_eq (e b a : Coefficient) (he : e ≠ 0) (j : Fin 17) :
    weight e b a (decorations (representative j)) =
      (half j : Coefficient) * (144 * e * b^2 * a) := by
  rw [profiles_checked]
  fin_cases j <;> norm_num [weight, profiles, half, translation, leg, flag, he] <;>
    field_simp <;> ring

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The seventeen classical PPZ graph terms at a fixed point. -/
def graph (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ j, (weight ((request X).euler i) (EllipticClassicalDiagonal.diagonal X i) (a i)
    (decorations (representative j))) ⊗ₜ[ℚ] ev (StrataModule.basis
      (TautologicalStratum.mk (representative j) (genus j)))

/-- The complete graph polynomial in the held frame equals the sixteen original
terms of the second Hodge packet already over the free strata module. -/
theorem graph_eq_packet (a : Index X → Coefficient) :
    graph X i ev a =
      (144 * (request X).euler i * EllipticClassicalDiagonal.diagonal X i ^ 2 * a i) ⊗ₜ[ℚ]
        ev raw02Degree2 := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  rw [← HodgeBoundarySquareCertificate.interpret_half, RelationCertificate.interpret_apply,
    map_sum, TensorProduct.tmul_sum, graph]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_eq _ _ _ he, columns_eq, map_smul]
  have scalar (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z :=
    ratCast_smul_eq ℚ Coefficient q z
  rw [← scalar]
  exact TensorProduct.smul_tmul (R := ℚ) (half j) _ (ev (StrataModule.basis (columns j)))

private theorem flag_swap (e b : Coefficient) (p q : ℕ) :
    flag e b (p, q) = flag e b (q, p) := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> rfl

/-- The same contraction is obtained after any relabeling of vertices, edges,
or flags preserving the decorated graph with its external label. -/
theorem weight_iso (e b a : Coefficient) {G H : DecoratedStableGraph (Fin 1)}
    (f : G.Iso H) : weight e b a (decorations G) = weight e b a (decorations H) := by
  simp only [weight, decorations, List.map_ofFn, List.prod_ofFn, Function.comp_apply,
    ← f.legPsiPower_comm, f.automorphismCount_eq]
  have hv := Fintype.prod_equiv f.graphIso.vertexEquiv
    (fun v ↦ e⁻¹ * e ^ G.graph.genus v * translation b (G.kappaPower v 1, G.kappaPower v 2))
    (fun v ↦ e⁻¹ * e ^ H.graph.genus v * translation b (H.kappaPower v 1, H.kappaPower v 2))
    (fun v ↦ by rw [f.graphIso.genus_comm, f.kappaPower_comm, f.kappaPower_comm])
  have hf : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    decide +kernel
  have hn := Fintype.prod_equiv f.graphIso.edgeEquiv
    (fun s ↦ flag e b (G.halfEdgePsiPower s 0, G.halfEdgePsiPower s 1))
    (fun s ↦ flag e b (H.halfEdgePsiPower s 0, H.halfEdgePsiPower s 1)) (fun s ↦ by
      rw [← f.halfEdgePsiPower_comm s 0, ← f.halfEdgePsiPower_comm s 1]
      rcases hf (f.graphIso.branchEquiv s) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      exact flag_swap _ _ _ _)
  rw [hv, hn]

/-- The quadratic contraction descends to the existing quotient of decorated graphs. -/
def stratumWeight (e b a : Coefficient) (s : TautologicalStratum 2 (Fin 1)) : Coefficient :=
  Quotient.liftOn s (fun G ↦ weight e b a (decorations G.1))
    (fun _ _ ⟨f⟩ ↦ weight_iso e b a f)

/-- The seventeen-term reconstruction is genuinely the sum over every isomorphism class
of codimension-two decorated stable graphs on the one-marked genus-two curve. -/
theorem sum_over_strata (a : Index X → Coefficient) :
    (∑ s ∈ (TautologicalStratum.boundedStrata (Fin 1) 2 2).filter (fun s ↦ s.codimension = 2),
      (stratumWeight ((request X).euler i) (EllipticClassicalDiagonal.diagonal X i) (a i) s)
        ⊗ₜ[ℚ] ev (StrataModule.basis s)) = graph X i ev a := by
  rw [← complete_frame, Finset.sum_image (fun j _ k _ hjk ↦ columns_injective hjk), graph]
  apply Finset.sum_congr rfl
  intro j _
  rw [← columns_eq]
  rfl

end
end AxiomaticGW.GKM.GenusTwoClassicalQuadratic
