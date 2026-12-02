/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicCertificate
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicTranslation

/-! # The 49 native genus-two cubic graph columns

At a fixed point each graph has a product of its actual vertex, leg and two-flag
factors. The fractional weight divides once by the decorated automorphism group.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalCubic
open EquivariantCoefficients EquivariantCalibrationReplay PowerSeries TensorProduct
open GenusTwoClassicalCubicRows AdmcyclesHodgeStrataCandidates RelationCertificate
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal tangent)
noncomputable section

/-- Extract the vertex, marking, flag and symmetry data used in the cubic weight. -/
def profile (G : DecoratedStableGraph (Fin 1)) : Profile :=
  ⟨List.ofFn (fun v ↦ (G.graph.genus v, G.kappaPower v 1, G.kappaPower v 2, G.kappaPower v 3)),
    G.legPsiPower 0, List.ofFn (fun e ↦ (G.halfEdgePsiPower e 0, G.halfEdgePsiPower e 1)),
    G.automorphismCount⟩

theorem profiles_checked : ∀ j, profile (representative j) = profiles j := by
  simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

theorem genus (j : Fin 49) : (representative j).graph.totalGenus = 2 := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 4000 in
theorem columns_eq (j : Fin 49) : TautologicalStratum.mk (representative j) (genus j) =
    columns j := by fin_cases j <;> rfl

/-- Unit translations through degree three give the exponential of b κ₁ + c κ₃. -/
def vertex (b c : Coefficient) : ℕ × ℕ × ℕ → Coefficient
  | (0, 0, 0) => 1
  | (1, 0, 0) => b
  | (2, 0, 0) => b^2/2
  | (3, 0, 0) => b^3/6
  | (0, 0, 1) => c
  | _ => 0

/-- Coefficients of the external inverse loop through ψ-degree three. -/
def leg (b c : Coefficient) : ℕ → Coefficient
  | 0 => 1
  | 1 => -b
  | 2 => b^2/2
  | 3 => -(b^3/6 + c)
  | _ => 0

/-- Edge bivector coefficients for ordered flag powers of total ψ-degree at most two. -/
def flag (e b c : Coefficient) : ℕ × ℕ → Coefficient
  | (0,0) => e*b
  | (0,1) | (1,0) => -(e*b^2/2)
  | (0,2) | (2,0) => e*(b^3/6+c)
  | (1,1) => e*(b^3/3-c)
  | _ => 0

variable (X : SurfaceTarget) (i : Index X)

theorem leg_native (p : Fin 4) : leg (diagonal X i) (cubicLog X i) p =
    coeff p.val (evalNegHom (ClassicalBernoulliLoop.entry X i)) := by
  fin_cases p
  all_goals norm_num [leg, evalNegHom, coeff_rescale, cubic_entry,
    ClassicalBernoulliLoop.linear_entry, ClassicalBernoulliLoop.quadratic_entry,
    coeff_zero_eq_constantCoeff_apply, ClassicalBernoulliLoop.constant_entry]

theorem flag_native (p q : ℕ) (hpq : p + q ≤ 2) :
    flag ((request X).euler i) (diagonal X i) (cubicLog X i) (p,q) =
      coeff q (coeff p (ClassicalBernoulliLoop.bivector X i)) := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (p = 0 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨
      (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
  · rw [ClassicalBernoulliLoop.constant_bivector, EllipticClassicalDiagonal.edge, flag, mul_comm]
  · exact (ClassicalBernoulliLoop.first_flags X i).1.symm
  · exact ((ClassicalBernoulliLoop.first_flags X i).2.trans
      (ClassicalBernoulliLoop.first_flags X i).1).symm
  · exact (square_flags X i).1.symm
  · exact ((square_flags X i).2.trans (square_flags X i).1).symm
  · exact (mixed_flags X i).symm

/-- The fixed-point input times the vertex, leg and edge factors divided by the
decorated automorphism order. -/
def weight (e b c a : Coefficient) (G : Profile) : Coefficient :=
  a * (G.vertices.map (fun v ↦ e⁻¹ * e^v.1 * vertex b c v.2)).prod *
    leg b c G.marking * (G.flags.map (flag e b c)).prod / G.symmetry

set_option maxHeartbeats 2200000 in
-- Each of the 49 raw vertices, flags and automorphism orders has been decoded above.
theorem weight_eq (e b c a : Coefficient) (he : e ≠ 0) (j : Fin 49) :
    weight e b c a (profile (representative j)) =
      e*a*b^3*(triple j : Coefficient) + e*a*c*(cubic j : Coefficient) := by
  rw [profiles_checked]
  fin_cases j <;> norm_num [weight, profiles, triple, cubic, vertex, flag, leg, he] <;>
    field_simp <;> ring

private theorem scalar (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z :=
  ratCast_smul_eq ℚ Coefficient q z

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The 49 weighted cubic strata at fixed point `i`, evaluated by `ev`. -/
def graph (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ j, weight ((request X).euler i) (diagonal X i) (cubicLog X i) (a i)
    (profile (representative j)) ⊗ₜ[ℚ] ev (StrataModule.basis
      (TautologicalStratum.mk (representative j) (genus j)))

/-- The entire original graph sum, before imposing relations, splits into the
two independently evaluated PPZ polynomials. -/
theorem graph_split (a : Index X → Coefficient) :
    graph X i ev a =
      ((request X).euler i * a i * diagonal X i ^ 3) ⊗ₜ[ℚ] ev (interpret columns triple) +
      ((request X).euler i * a i * cubicLog X i) ⊗ₜ[ℚ] ev (interpret columns cubic) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  simp only [graph, weight_eq _ _ _ _ he, columns_eq, interpret_apply, map_sum, map_smul,
    TensorProduct.tmul_sum, TensorProduct.add_tmul, Finset.sum_add_distrib,
    ← TensorProduct.smul_tmul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1
  · rw [scalar, mul_comm]
  · rw [scalar, mul_comm]

/-- The cubic graph class after the source relations, with the two tangent characters
kept symbolic and with arbitrary input in the fixed-point basis. -/
theorem graph_tangent (a : Index X → Coefficient)
    (hw : ∀ j, cubicWitness.weights j ≠ 0 → ev (interpret columns (rows j)) = 0) :
    graph X i ev a =
      (-(a i * ((tangent X i 0)⁻¹ + (tangent X i 1)⁻¹))) ⊗ₜ[ℚ] ev raw12Degree3 := by
  rw [graph_split, triple_packet, map_smul, cubic_packet ev hw,
    ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul,
    scalar, scalar]
  congr 1
  push_cast
  linear_combination a i * cubic_character X i

end
end AxiomaticGW.GKM.GenusTwoClassicalCubic
