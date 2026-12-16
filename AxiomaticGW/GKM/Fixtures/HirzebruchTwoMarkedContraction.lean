/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuadraticGraphs
public import AxiomaticGW.GKM.GiventalGraphSum

/-! # Ordered color sums for the seventeen quadratic marked columns

Keep the two ends of each edge in the order of the actual representative.
The trivalent rational bridge requires three independent vertex colors.
In the last three two-vertex columns the position of the marking distinguishes
the two loop-and-bridge graphs from each other and from the parallel pair.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedContraction

open GiventalGraphAction
open GenusTwoClassicalQuadratic (representative columns_eq columns_codimension profiles
  profiles_checked decorations kappaTwoVector)
open HodgeBoundarySquareRows (columns)
open DecoratedStableGraph (kappaVector)

variable {K ι W : Type*} [CommRing K]

/-- Products of up to three factors in the canonical evaluation order. -/
def product : {n : ℕ} → (Fin n → K) → K
  | 0, _ => 1
  | 1, f => f 0
  | 2, f => f 0 * f 1
  | 3, f => f 0 * (f 1 * f 2)
  | _ + 4, f => ∏ i, f i

private theorem product_eq {n : ℕ} (f : Fin n → K) : product f = ∏ i, f i := by
  match n with
  | 0 => rw [product, Finset.univ_eq_empty, Finset.prod_empty]
  | 1 => rw [product, Fin.prod_univ_one]
  | 2 => rw [product, Fin.prod_univ_two]
  | 3 => rw [product, Fin.prod_univ_three, mul_assoc]
  | _ + 4 => rfl

/-- Assignment of three colors, restricted to the actual vertex set. -/
def color {n : ℕ} (i j k : ι) (v : Fin n) : ι :=
  if v.val = 0 then i else if v.val = 1 then j else k

/-- The factors for a single ordered assignment on a one-marked graph. -/
def term (J : Factors 3 K ι W) (a : W)
    (G : DecoratedStableGraph (Fin 1)) (i j k : ι) : K :=
  let c := color (n := G.graph.vertexCount) i j k
  product (fun v ↦ J.vertex (c v) (G.graph.genus v) (G.kappaPower v)) *
    J.leg (G.legPsiPower 0) (c (G.graph.legVertex 0)) a *
    product (fun e ↦ J.edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1)
      (c (G.graph.endpoint e 0)) (c (G.graph.endpoint e 1)))

private def vector (m : ℕ) := kappaVector 4 ![m, 0, 0, 0]

private theorem vector_eq (m : ℕ) : vector m = Finsupp.single 1 m := by
  have h : (fun j : Fin 4 ↦ (Finsupp.single 1 m : ℕ+ →₀ ℕ)
      (DecoratedStableGraph.kappaIndex 4 j)) = ![m, 0, 0, 0] := by
    funext j
    fin_cases j
    · exact Finsupp.single_eq_same
    all_goals exact Finsupp.single_eq_of_ne (by decide)
  rw [vector, ← h]
  apply DecoratedStableGraph.kappaVector_truncate
  intro k hk
  exact Finsupp.single_eq_of_ne (by rintro rfl; exact (by decide : ¬4 < (1 : ℕ+).val) hk)

/-- The polynomial for a single assignment, before graph symmetries. -/
def monomial (v : ι → ℕ → (ℕ+ →₀ ℕ) → K) (l : ℕ → ι → K) (e : ℕ → ℕ → ι → ι → K)
    (κ : ℕ → (ℕ+ →₀ ℕ)) (κ₂ : ℕ+ →₀ ℕ) (i j k : ι) : Fin 17 → K :=
  ![v i 2 κ₂ * l 0 i * 1,
    v i 2 (κ 2) * l 0 i * 1,
    v i 2 (κ 1) * l 1 i * 1,
    v i 2 (κ 0) * l 2 i * 1,
    v i 1 (κ 0) * v j 1 (κ 1) * l 0 j * e 0 0 i j,
    v i 1 (κ 0) * v j 1 (κ 0) * l 1 j * e 0 0 i j,
    v i 1 (κ 0) * v j 1 (κ 0) * l 0 j * e 0 1 i j,
    v i 1 (κ 0) * (v j 0 (κ 0) * v k 1 (κ 0)) * l 0 j * (e 0 0 i j * e 0 0 j k),
    v i 1 (κ 1) * v j 1 (κ 0) * l 0 j * e 0 0 i j,
    v i 1 (κ 0) * v j 1 (κ 0) * l 0 j * e 1 0 i j,
    v i 1 (κ 1) * l 0 i * e 0 0 i i,
    v i 1 (κ 0) * l 0 i * e 1 0 i i,
    v i 1 (κ 0) * l 1 i * e 0 0 i i,
    v i 0 (κ 0) * v j 1 (κ 0) * l 0 i * (e 0 0 i j * e 0 0 i j),
    v i 0 (κ 0) * v j 1 (κ 0) * l 0 j * (e 0 0 i i * e 0 0 i j),
    v i 0 (κ 0) * v j 1 (κ 0) * l 0 i * (e 0 0 i i * e 0 0 i j),
    v i 0 (κ 0) * l 0 i * (e 0 0 i i * e 0 0 i i)]

variable (J : Factors 3 K ι W) (a : W)

private theorem term_eq (i j k : ι) (d : Fin 17) :
    term J a (representative d) i j k =
      monomial J.vertex (fun n t ↦ J.leg n t a) J.edge (Finsupp.single 1)
        (Finsupp.single 2 1) i j k d := by
  rw [← funext vector_eq, kappaTwoVector]
  simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
  fin_cases d <;> rfl

/-- The number of independent vertex colors in each raw column. -/
def count : Fin 17 → ℕ := ![1, 1, 1, 1, 2, 2, 2, 3, 2, 2, 1, 1, 1, 2, 2, 2, 1]

private theorem count_eq (d : Fin 17) : (representative d).graph.vertexCount = count d := by
  fin_cases d <;> rfl

private theorem count_bound (d : Fin 17) : count d = 1 ∨ count d = 2 ∨ count d = 3 := by
  fin_cases d <;> decide

variable [Fintype ι]

/-- Sum only the actual vertex colors. Repeated arguments in the smaller
graphs fill positions that their incidence maps never use. -/
def colorSum (n : ℕ) (f : ι → ι → ι → K) : K :=
  if n = 1 then ∑ i, f i i i else if n = 2 then ∑ i, ∑ j, f i j j
  else ∑ i, ∑ j, ∑ k, f i j k

private theorem sum_eq {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) (f : (Fin n → ι) → K) :
    ∑ c, f c = colorSum n (fun i j k ↦ f (color i j k)) := by
  rcases hn with rfl | rfl | rfl
  · rw [colorSum, if_pos rfl]
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
    intro c
    apply congrArg f
    funext v
    fin_cases v
    rfl
  · rw [colorSum, if_neg (by decide), if_pos rfl, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (finTwoArrowEquiv ι)
    intro c
    apply congrArg f
    funext v
    fin_cases v <;> rfl
  · rw [colorSum, if_neg (by decide), if_neg (by decide), ← Fintype.sum_prod_type']
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (((Fin.consEquiv (fun _ : Fin 3 ↦ ι)).symm.trans
      (Equiv.prodCongr (Equiv.refl ι) (finTwoArrowEquiv ι))).trans
      (Equiv.prodAssoc ι ι ι).symm)
    intro c
    apply congrArg f
    funext v
    fin_cases v <;> rfl

variable [Algebra ℚ K]

/-- Color a representative with at most three vertices. The ordered sum
uses the automorphism order of the entire decorated graph. -/
theorem ordered (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (hd : G.codimension ≤ 3)
    (hc : G.graph.vertexCount = 1 ∨ G.graph.vertexCount = 2 ∨ G.graph.vertexCount = 3) :
    J.stratumCoefficient (TautologicalStratum.mk G hg) (fun _ ↦ a) =
      algebraMap ℚ K (G.automorphismCount : ℚ)⁻¹ *
        colorSum G.graph.vertexCount (term J a G) := by
  change (if G.codimension ≤ 3 then J.coefficient G (fun _ ↦ a) else 0) = _
  rw [if_pos hd, Factors.coefficient, sum_eq hc]
  congr 2
  funext i j k
  simp only [term, product_eq, Factors.colored, Fin.prod_univ_one]

/-- Contract the raw columns with their original decorated group orders. -/
theorem contract (d : Fin 17) :
    J.stratumCoefficient (columns d) (fun _ ↦ a) =
      algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ *
        colorSum (count d) (fun i j k ↦ monomial J.vertex (fun n t ↦ J.leg n t a)
          J.edge (Finsupp.single 1) (Finsupp.single 2 1) i j k d) := by
  have hd := columns_codimension d
  rw [← columns_eq, TautologicalStratum.codimension_mk] at hd
  have hsym : (representative d).automorphismCount = (profiles d).symmetry :=
    congrArg GenusTwoClassicalQuadratic.Decorations.symmetry (profiles_checked d)
  have hc := count_bound d
  rw [← count_eq] at hc
  rw [← columns_eq, ordered J a _ _ (by omega) hc, hsym, count_eq]
  exact congrArg (fun f ↦ algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ * colorSum (count d) f)
    (by funext i j k; exact term_eq J a i j k d)

end AxiomaticGW.GKM.HirzebruchTwoMarkedContraction
