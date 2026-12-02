/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticRows
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticTranslation
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalCubicGraphs

/-! # The 92 native genus-two quartic graph columns

At a fixed point each graph has a product of its actual vertex, leg and two-flag
factors. The fractional weight divides once by the decorated automorphism group.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuartic
open EquivariantCoefficients EquivariantCalibrationReplay PowerSeries TensorProduct
open GenusTwoClassicalQuarticRows AdmcyclesHodgeStrataCandidates RelationCertificate
open BlowupQuantumIdempotents (Index)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoClassicalCubic (cubicLog)
noncomputable section

set_option maxRecDepth 6000

/-- Extract the vertex, marking, flag and symmetry data used in the quartic weight. -/
def profile (G : DecoratedStableGraph (Fin 1)) : Profile :=
  ⟨List.ofFn (fun v ↦ (G.graph.genus v, G.kappaPower v 1, G.kappaPower v 2,
    G.kappaPower v 3, G.kappaPower v 4)),
    G.legPsiPower 0, List.ofFn (fun e ↦ (G.halfEdgePsiPower e 0, G.halfEdgePsiPower e 1)),
    G.automorphismCount⟩

theorem profiles_checked : ∀ j, profile (representative j) = profiles j := by
  simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
  decide +kernel

theorem genus (j : Fin 92) : (representative j).graph.totalGenus = 2 := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 9000 in
theorem columns_eq (j : Fin 92) : TautologicalStratum.mk (representative j) (genus j) =
    columns j := by fin_cases j <;> rfl

/-- The kappa powers at a single vertex, after forgetting all unit translations. -/
def vertex (b c : Coefficient) : ℕ × ℕ × ℕ × ℕ → Coefficient
  | (0, 0, 0, 0) => 1
  | (1, 0, 0, 0) => b
  | (2, 0, 0, 0) => b^2/2
  | (3, 0, 0, 0) => b^3/6
  | (0, 0, 1, 0) => c
  | (4, 0, 0, 0) => b^4/24
  | (1, 0, 1, 0) => b*c
  | _ => 0

/-- Coefficients of the external inverse loop through ψ-degree four. -/
def leg (b c : Coefficient) (p : ℕ) : Coefficient :=
  if p = 4 then b^4/24+b*c else GenusTwoClassicalCubic.leg b c p

/-- Edge bivector coefficients for ordered flag powers of total ψ-degree at most three. -/
def flag (e b c : Coefficient) (p : ℕ × ℕ) : Coefficient :=
  match p with
  | (0, 3) | (3, 0) => -(e*(b^4/24+b*c))
  | (1, 2) | (2, 1) => -(e*b^4/8)
  | _ => GenusTwoClassicalCubic.flag e b c p

variable (X : SurfaceTarget) (i : Index X)

theorem leg_native (p : Fin 5) : leg (diagonal X i) (cubicLog X i) p =
    coeff p.val (evalNegHom (ClassicalBernoulliLoop.entry X i)) := by
  by_cases h : p.val = 4
  · rw [leg, if_pos h, h]
    change _ = coeff 4 (rescale (-1 : Coefficient) _)
    rw [coeff_rescale, quartic_entry]
    ring
  · rw [leg, if_neg h]
    exact GenusTwoClassicalCubic.leg_native X i ⟨p.val, by omega⟩

theorem flag_native (p q : ℕ) (hpq : p + q ≤ 3) :
    flag ((request X).euler i) (diagonal X i) (cubicLog X i) (p,q) =
      coeff q (coeff p (ClassicalBernoulliLoop.bivector X i)) := by
  by_cases h : p+q ≤ 2
  · have old := GenusTwoClassicalCubic.flag_native X i p q h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (p=0 ∧ q=0) ∨ (p=0 ∧ q=1) ∨ (p=1 ∧ q=0) ∨
        (p=0 ∧ q=2) ∨ (p=2 ∧ q=0) ∨ (p=1 ∧ q=1) := by omega
    all_goals exact old
  · obtain ⟨ha, hb, hc, hd⟩ := cubic_flags X i
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ :
        (p=0 ∧ q=3) ∨ (p=3 ∧ q=0) ∨ (p=1 ∧ q=2) ∨ (p=2 ∧ q=1) := by omega
    · exact ha.symm
    · exact (hb.trans ha).symm
    · exact hc.symm
    · exact (hd.trans hc).symm

/-- The fixed-point input times the vertex, leg and edge factors divided by the
decorated automorphism order. -/
def weight (e b c a : Coefficient) (G : Profile) : Coefficient :=
  a * (G.vertices.map (fun v ↦ e⁻¹ * e^v.1 * vertex b c v.2)).prod *
    leg b c G.marking * (G.flags.map (flag e b c)).prod / G.symmetry

set_option maxHeartbeats 4200000 in
-- Each of the 92 raw vertices, flags and automorphism orders has been decoded above.
theorem weight_eq (e b c a : Coefficient) (he : e ≠ 0) (j : Fin 92) :
    weight e b c a (profile (representative j)) =
      e*a*b^4*(fourth j : Coefficient) + e*a*(b*c)*(mixed j : Coefficient) := by
  rw [profiles_checked]
  fin_cases j <;> norm_num [weight, profiles, fourth, mixed, vertex, flag, leg,
    GenusTwoClassicalCubic.flag, GenusTwoClassicalCubic.leg, he] <;>
    field_simp <;> ring

private theorem scalar (q : ℚ) (z : Coefficient) : q • z = (q : Coefficient) * z :=
  ratCast_smul_eq ℚ Coefficient q z

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (ev : StrataModule 2 (Fin 1) →ₗ[ℚ] V)

/-- The 92 weighted quartic strata at fixed point `i`, evaluated by `ev`. -/
def graph (a : Index X → Coefficient) : Coefficient ⊗[ℚ] V :=
  ∑ j, weight ((request X).euler i) (diagonal X i) (cubicLog X i) (a i)
    (profile (representative j)) ⊗ₜ[ℚ] ev (StrataModule.basis
      (TautologicalStratum.mk (representative j) (genus j)))

/-- The entire original graph sum, before imposing relations, splits into the
two independently evaluated PPZ polynomials. -/
theorem graph_split (a : Index X → Coefficient) :
    graph X i ev a =
      ((request X).euler i * a i * diagonal X i ^ 4) ⊗ₜ[ℚ] ev (interpret columns fourth) +
      ((request X).euler i * a i * (diagonal X i*cubicLog X i)) ⊗ₜ[ℚ]
        ev (interpret columns mixed) := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  simp only [graph, weight_eq _ _ _ _ he, columns_eq, interpret_apply, map_sum, map_smul,
    TensorProduct.tmul_sum, TensorProduct.add_tmul, Finset.sum_add_distrib,
    ← TensorProduct.smul_tmul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> congr 1
  · rw [scalar, mul_comm]
  · rw [scalar, mul_comm]

end
end AxiomaticGW.GKM.GenusTwoClassicalQuartic
