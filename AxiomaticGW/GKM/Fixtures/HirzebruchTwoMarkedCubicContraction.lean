/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedContraction
public import AxiomaticGW.GKM.Fixtures.MarkedCubicColumns

/-! # Ordered contractions for the forty-nine marked cubic columns

Each vertex records its color, genus and the exponents of κ₁, κ₂ and κ₃.
The incidences are checked against decorated representatives before taking
the symmetry quotient. A repeated edge retains both ordered flag pairs.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedCubicContraction

open GiventalGraphAction
open HirzebruchTwoMarkedContraction (term colorSum ordered)
open GenusTwoClassicalCubic (columns_eq profiles_checked)
open GenusTwoClassicalCubicRows (representative columns profiles Profile)
open MarkedCubicFrame (columns_codimension)

variable {K ι W : Type*} [CommRing K]

/-- Ordered vertex, marking and edge product for each stratum. -/
def monomial (v : ι → ℕ → ℕ → ℕ → ℕ → K) (l : ℕ → ι → K) (e : ℕ → ℕ → ι → ι → K)
    (i j k : ι) : Fin 49 → K :=
  ![v i 2 0 0 1 * l 0 i * 1,
    v i 2 1 1 0 * l 0 i * 1,
    v i 2 3 0 0 * l 0 i * 1,
    v i 2 0 1 0 * l 1 i * 1,
    v i 2 2 0 0 * l 1 i * 1,
    v i 2 1 0 0 * l 2 i * 1,
    v i 2 0 0 0 * l 3 i * 1,
    v i 1 1 0 0 * v j 1 1 0 0 * l 0 j * e 0 0 i j,
    v i 1 1 0 0 * v j 1 0 0 0 * l 1 j * e 0 0 i j,
    v i 1 1 0 0 * v j 1 0 0 0 * l 0 j * e 0 1 i j,
    v i 1 0 0 0 * v j 1 0 1 0 * l 0 j * e 0 0 i j,
    v i 1 0 0 0 * v j 1 2 0 0 * l 0 j * e 0 0 i j,
    v i 1 0 0 0 * v j 1 1 0 0 * l 0 j * e 1 0 i j,
    v i 1 0 0 0 * v j 1 1 0 0 * l 1 j * e 0 0 i j,
    v i 1 0 0 0 * v j 1 1 0 0 * l 0 j * e 0 1 i j,
    v i 1 0 0 0 * v j 1 0 0 0 * l 1 j * e 1 0 i j,
    v i 1 0 0 0 * v j 1 0 0 0 * l 0 j * e 1 1 i j,
    v i 1 0 0 0 * v j 1 0 0 0 * l 2 j * e 0 0 i j,
    v i 1 0 0 0 * v j 1 0 0 0 * l 1 j * e 0 1 i j,
    v i 1 0 0 0 * v j 1 0 0 0 * l 0 j * e 0 2 i j,
    v i 1 1 0 0 * (v j 0 0 0 0 * v k 1 0 0 0) * l 0 j * (e 0 0 i j * e 0 0 j k),
    v i 1 0 0 0 * (v j 0 0 0 0 * v k 1 0 0 0) * l 0 j * (e 1 0 i j * e 0 0 j k),
    v i 1 0 1 0 * l 0 i * e 0 0 i i,
    v i 1 2 0 0 * l 0 i * e 0 0 i i,
    v i 1 1 0 0 * l 0 i * e 1 0 i i,
    v i 1 1 0 0 * l 1 i * e 0 0 i i,
    v i 1 0 0 0 * l 0 i * e 2 0 i i,
    v i 1 0 0 0 * l 0 i * e 1 1 i i,
    v i 1 0 0 0 * l 1 i * e 1 0 i i,
    v i 1 0 0 0 * l 2 i * e 0 0 i i,
    v i 0 0 0 0 * v j 1 1 0 0 * l 0 i * (e 0 0 i j * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 0 i * (e 0 1 i j * e 0 0 i j),
    v i 0 0 0 0 * v j 1 1 0 0 * l 0 j * (e 0 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 1 j * (e 0 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 0 j * (e 0 0 i i * e 0 1 i j),
    v i 0 1 0 0 * v j 1 0 0 0 * l 0 i * (e 0 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 1 0 0 * l 0 i * (e 0 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 0 i * (e 1 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 1 i * (e 0 0 i i * e 0 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 0 i * (e 0 0 i i * e 1 0 i j),
    v i 0 0 0 0 * v j 1 0 0 0 * l 0 i * (e 0 0 i i * e 0 1 i j),
    v i 0 0 0 0 * (v j 0 0 0 0 * v k 1 0 0 0) * l 0 i * (e 0 0 i j * (e 0 0 i j * e 0 0 j k)),
    v i 0 0 0 0 * (v j 0 0 0 0 * v k 1 0 0 0) * l 0 j * (e 0 0 i i * (e 0 0 i j * e 0 0 j k)),
    v i 0 1 0 0 * l 0 i * (e 0 0 i i * e 0 0 i i),
    v i 0 0 0 0 * l 0 i * (e 1 0 i i * e 0 0 i i),
    v i 0 0 0 0 * l 1 i * (e 0 0 i i * e 0 0 i i),
    v i 0 0 0 0 * v j 0 0 0 0 * l 0 i * (e 0 0 j j * (e 0 0 i j * e 0 0 i j)),
    v i 0 0 0 0 * v j 0 0 0 0 * l 0 j * (e 0 0 j j * (e 0 0 i i * e 0 0 i j)),
    v i 0 0 0 0 * v j 0 0 0 0 * l 0 j * (e 0 0 i j * (e 0 0 i j * e 0 0 i j))]

/-- Vertex count before coloring the representative. -/
def count : Fin 49 → ℕ :=
  ![1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1,
    1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2]

set_option maxRecDepth 4000 in
private theorem count_eq (d : Fin 49) : (representative d).graph.vertexCount = count d := by
  fin_cases d <;> rfl

theorem count_bound (d : Fin 49) : count d = 1 ∨ count d = 2 ∨ count d = 3 := by
  fin_cases d <;> decide

variable (J : Factors 3 K ι W) (a : W)

/-- The unused fourth κ coordinate is zero in every degree-three column. -/
def vertex (i : ι) (g m n p : ℕ) : K :=
  J.vertex i g (DecoratedStableGraph.kappaVector 4 ![m, n, p, 0])

set_option maxRecDepth 4000 in
private theorem term_eq (i j k : ι) (d : Fin 49) :
    term J a (representative d) i j k =
      monomial (vertex J) (fun n t ↦ J.leg n t a) J.edge i j k d := by
  simp only [representative, DecoratedStableGraph.toDecoration_eq_mk]
  fin_cases d <;> rfl

variable [Fintype ι] [Algebra ℚ K]

/-- Evaluation for arbitrary factors, including nonconstant Novikov coefficients.
No diagonal assumption on the loop or the insertion is needed. -/
theorem contract (d : Fin 49) :
    J.stratumCoefficient (columns d) (fun _ ↦ a) =
      algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ *
        colorSum (count d) (fun i j k ↦
          monomial (vertex J) (fun n t ↦ J.leg n t a) J.edge i j k d) := by
  have hd := columns_codimension d
  rw [← columns_eq, TautologicalStratum.codimension_mk] at hd
  have hsym : (representative d).automorphismCount = (profiles d).symmetry :=
    congrArg Profile.symmetry (profiles_checked d)
  have hc := count_bound d
  rw [← count_eq] at hc
  rw [← columns_eq, ordered J a _ _ hd.le hc, hsym, count_eq]
  exact congrArg (fun f ↦ algebraMap ℚ K ((profiles d).symmetry : ℚ)⁻¹ * colorSum (count d) f)
    (by funext i j k; exact term_eq J a i j k d)

end AxiomaticGW.GKM.HirzebruchTwoMarkedCubicContraction
