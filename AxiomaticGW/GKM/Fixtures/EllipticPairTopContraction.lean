/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContractionData
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopVolumes

/-! # Contracting the full two-marked elliptic graph in degree two

The nineteen representatives have either one or two vertices. Evaluating
their ordered incidences before summing colors keeps the non-diagonal
contribution of a loop joined by a bridge distinct from two parallel edges.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairTopContraction

open GiventalGraphAction EllipticPairTopFrame EquivariantCoefficients

/-- The rational mass is the raw geometric volume in units of 1/24. -/
theorem mass_eq (j : Fin 19) :
    algebraMap ℚ Coefficient (mass j) = 24 * EllipticPairTopVolumes.volume j := by
  fin_cases j <;> norm_num [mass, EllipticPairTopVolumes.volume]

private def scale : Fin 19 → ℕ :=
  ![1, 3, 2, 2, 1, 1, 1, 12, 12, 12, 24, 1, 1, 0, 0, 0, 0, 12, 12]

set_option maxRecDepth 12000 in
private theorem scale_eq (j : Fin 19) :
    mass j * ((representative j).automorphismCount : ℚ)⁻¹ = scale j := by
  fin_cases j <;> decide +kernel

variable {K ι W : Type*} [CommRing K] (J : Factors 2 K ι W) (a : Fin 2 → W)

-- Expose the products on these small graphs without unfolding the
-- implementation of Fintype enumeration at a dependent vertex count.
private def product : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 1
  | 1, f => f 0
  | 2, f => f 0 * f 1
  | _ + 3, f => ∏ i, f i

private theorem product_eq {n : ℕ} (f : Fin n → K) : product f = ∏ i, f i := by
  match n with
  | 0 => rw [product, Finset.univ_eq_empty, Finset.prod_empty]
  | 1 => rw [product, Fin.prod_univ_one]
  | 2 => rw [product, Fin.prod_univ_two]
  | _ + 3 => rfl

private def colors {n : ℕ} (i j : ι) (v : Fin n) : ι := if v.val = 0 then i else j

private def term (G : DecoratedStableGraph (Fin 2)) (i j : ι) : K :=
  let c := colors (n := G.graph.vertexCount) i j
  product (fun v ↦ J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
  product (fun s ↦ J.leg (G.legPsiPower s) (c (G.graph.legVertex s)) (a s)) *
  product (fun e ↦ J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
    (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1)))

private theorem term_eq (G : DecoratedStableGraph (Fin 2)) (i j : ι) :
    J.colored G (colors i j) a = term J a G i j := by
  simp only [term, product_eq, Factors.colored]

private def oneVertex (i : ι) : Fin 11 → K :=
  let x := fun k ↦ J.leg k i (a 0)
  let y := fun k ↦ J.leg k i (a 1)
  let v := J.vertex i 1
  let u := J.vertex i 0
  ![v (kappaPower 2 1) * (x 0 * y 0) * 1,
    v (kappaPower 1 2) * (x 0 * y 0) * 1,
    v (kappaPower 1 1) * (x 1 * y 0) * 1,
    v (kappaPower 1 1) * (x 0 * y 1) * 1,
    v 0 * (x 2 * y 0) * 1,
    v 0 * (x 0 * y 2) * 1,
    v 0 * (x 1 * y 1) * 1,
    u (kappaPower 1 1) * (x 0 * y 0) * J.edge 0 0 i i,
    u 0 * (x 1 * y 0) * J.edge 0 0 i i,
    u 0 * (x 0 * y 1) * J.edge 0 0 i i,
    u 0 * (x 0 * y 0) * J.edge 1 0 i i]

private def twoVertices (i j : ι) : Fin 8 → K :=
  let x := fun k ↦ J.leg k j (a 0)
  let y := fun k ↦ J.leg k j (a 1)
  let v := J.vertex i 1
  let u := J.vertex j 0
  ![v (kappaPower 1 1) * u 0 * (x 0 * y 0) * J.edge 0 0 i j,
    v 0 * u 0 * (x 0 * y 0) * J.edge 1 0 i j,
    v 0 * u (kappaPower 1 1) * (x 0 * y 0) * J.edge 0 0 i j,
    v 0 * u 0 * (x 0 * y 0) * J.edge 0 1 i j,
    v 0 * u 0 * (x 1 * y 0) * J.edge 0 0 i j,
    v 0 * u 0 * (x 0 * y 1) * J.edge 0 0 i j,
    J.vertex i 0 0 * u 0 * (x 0 * y 0) * (J.edge 0 0 i j * J.edge 0 0 i i),
    J.vertex i 0 0 * u 0 * (J.leg 0 i (a 0) * y 0) * (J.edge 0 0 i j * J.edge 0 0 i j)]

private theorem term_one (r : Fin 11) (i : ι) :
    term J a (representative (r.castAdd 8)) i i = oneVertex J a i r := by
  fin_cases r <;> rfl

private theorem term_two (r : Fin 8) (i j : ι) :
    term J a (representative (r.natAdd 11)) i j = twoVertices J a i j r := by
  fin_cases r <;> rfl

private theorem kappa_eq (j : ℕ+) (m : ℕ) : kappaPower j m = Finsupp.single j m := by
  have h : ∀ i : ℕ+, j.val < i.val → (Finsupp.single j m : ℕ+ →₀ ℕ) i = 0 :=
    fun _ hi ↦ Finsupp.single_eq_of_ne (ne_of_gt hi)
  simpa only [kappaPower, Finsupp.single_apply] using
    DecoratedStableGraph.kappaVector_truncate _ _ h

private theorem group_one (i : ι) :
    ∑ r : Fin 11, (scale (r.castAdd 8) : K) * oneVertex J a i r =
      smooth J a i + loop J a i := by
  have hs (r : Fin 11) :
      scale (r.castAdd 8) = ![1, 3, 2, 2, 1, 1, 1, 12, 12, 12, 24] r := by
    fin_cases r <;> rfl
  simp only [hs, oneVertex, smooth, loop, kappa_eq]
  norm_num [Fin.sum_univ_succ]
  ring

private theorem group_two (i j : ι) :
    ∑ r : Fin 8, (scale (r.natAdd 11) : K) * twoVertices J a i j r =
      bridge J a i j + nodes J a i j := by
  have hs (r : Fin 8) : scale (r.natAdd 11) = ![1, 1, 0, 0, 0, 0, 12, 12] r := by
    fin_cases r <;> rfl
  simp only [hs, twoVertices, bridge, nodes, kappa_eq, J.swap 0 0 (by decide) j i]
  norm_num [Fin.sum_univ_succ]
  ring

variable [Fintype ι]

private theorem sum_one {n : ℕ} (hn : n = 1) (f : (Fin n → ι) → K) :
    ∑ c, f c = ∑ i, f (colors i i) := by
  subst n
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro c
  apply congrArg f
  funext v
  fin_cases v
  rfl

private theorem sum_two {n : ℕ} (hn : n = 2) (f : (Fin n → ι) → K) :
    ∑ c, f c = ∑ i, ∑ j, f (colors i j) := by
  subst n
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (finTwoArrowEquiv ι)
  intro c
  apply congrArg f
  funext v
  fin_cases v <;> rfl

variable [Algebra ℚ K]

private theorem weighted (r : Fin 19) :
    algebraMap ℚ K (mass r) * J.stratumCoefficient (columns r) a =
      ∑ c, (scale r : K) * J.colored (representative r) c a := by
  have hd := columns_codimension r
  rw [← columns_eq, TautologicalStratum.codimension_mk] at hd
  rw [← columns_eq]
  change _ * (if (representative r).codimension ≤ 2 then
    J.coefficient (representative r) a else 0) = _
  rw [if_pos hd.le, Factors.coefficient, ← mul_assoc, ← map_mul, scale_eq,
    map_natCast, Finset.mul_sum]

/-- The complete top integral in units of 1/24. Both one-vertex sectors
use one freely summed color, and each remaining sector uses two. -/
theorem contract :
    ∑ r, algebraMap ℚ K (mass r) * J.stratumCoefficient (columns r) a =
      ∑ i, (smooth J a i + loop J a i + ∑ j, (bridge J a i j + nodes J a i j)) := by
  have h₁ (r : Fin 11) : (representative (r.castAdd 8)).graph.vertexCount = 1 := by
    fin_cases r <;> rfl
  have h₂ (r : Fin 8) : (representative (r.natAdd 11)).graph.vertexCount = 2 := by
    fin_cases r <;> rfl
  rw [Fin.sum_univ_add (a := 11) (b := 8), Finset.sum_add_distrib]
  congr 1
  · simp only [weighted, sum_one (h₁ _), term_eq, term_one]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ group_one J a _
  · simp only [weighted, sum_two (h₂ _), term_eq, term_two]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ group_two J a i _

end AxiomaticGW.GKM.EllipticPairTopContraction
