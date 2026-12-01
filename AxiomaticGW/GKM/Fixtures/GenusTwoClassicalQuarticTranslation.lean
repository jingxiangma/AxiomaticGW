/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.ForgottenCotangentProducts
public import AxiomaticGW.GKM.Fixtures.GenusTwoClassicalQuarticFlags

/-! # All ordered markings for the quartic unit translation at any stable vertex -/

@[expose] public section
namespace AxiomaticGW.GKM.GenusTwoClassicalQuartic
open EquivariantCoefficients PowerSeries ForgottenCotangentProducts
open GenusTwoClassicalCubic (cubicLog)
open EllipticClassicalDiagonal (diagonal)
open BlowupQuantumIdempotents (Index)

/-- Ordered index sequences, where i means one marking with ψ exponent i+1. -/
def markingOrders : List (List ℕ) :=
  [[4], [1,3], [3,1], [2,2], [1,1,2], [1,2,1], [2,1,1], [1,1,1,1]]

/-- Every possible positive indexing of four appears, including the mixed orders. -/
theorem orders_complete (t : List ℕ) (hp : ∀ a ∈ t, 0 < a) (hd : t.sum = 4) :
    t ∈ markingOrders := by
  rcases t with _ | ⟨a, t⟩
  · simp only [List.sum_nil] at hd; omega
  rcases t with _ | ⟨b, t⟩
  · simp_all [markingOrders]
  rcases t with _ | ⟨c, t⟩
  · simp at hp hd
    simp [markingOrders]
    omega
  rcases t with _ | ⟨d, t⟩
  · simp only [List.sum_cons, List.sum_nil, add_zero] at hd
    simp at hp
    simp [markingOrders]
    omega
  rcases t with _ | ⟨e,t⟩
  · simp at hp hd
    simp [markingOrders]
    omega
  · simp at hp hd
    omega

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (K : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : PsiBoundaryExpansion.TailCompatible K F N)
    (H : PsiBoundaryExpansion.TailForgetCompatible C) (X : SurfaceTarget) (i : Index X)

/-- Sum all eight marked expressions with their original inverse-loop coefficients,
dividing each sequence by the factorial of its number of forgotten markings. -/
noncomputable def translations (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : S → ℕ) :=
  (markingOrders.map fun t ↦
    ((t.map fun k ↦ coeff (k+1) (ClassicalBernoulliLoop.translation X i)).prod /
      (t.length.factorial : Coefficient)) • push U P g S h d t).sum

include Q hK H in
/-- Every stable vertex has quartic coefficient b⁴κ₁⁴/24 + bc κ₁κ₃.
The κ₄, κ₂², and κ₁²κ₂ terms cancel after the actual geometric pushes. -/
theorem translated_vertex (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (d : S → ℕ) :
    translations U P X i g S h d = P.monomial g S h d *
      ((diagonal X i ^ 4 / 24) • (P.kappa U g S h 1 ^ 4) +
       (diagonal X i * cubicLog X i) • (P.kappa U g S h 1 * P.kappa U g S h 3)) := by
  let b := diagonal X i
  let c := cubicLog X i
  let f := b^4/24
  let m := b*c/2
  have ha : -(b^4/24+b*c) = -(f+m+m) := by dsimp [f,m]; ring
  have hb : b*(b^3/6+c)/2 = f+f+m := by dsimp [f,m]; ring
  have hb' : (b^3/6+c)*b/2 = f+f+m := by dsimp [f,m]; ring
  have hc : -(b^2/2)*-(b^2/2)/2 = f+f+f := by dsimp [f]; ring
  have hd : b*(b*-(b^2/2))/6 = -(f+f) := by dsimp [f]; ring
  have hd' : b*(-(b^2/2)*b)/6 = -(f+f) := by dsimp [f]; ring
  have hd'' : -(b^2/2)*(b*b)/6 = -(f+f) := by dsimp [f]; ring
  have he : b*(b*(b*b))/24 = f := by dsimp [f]; ring
  have hm : b*c = m+m := by dsimp [m]; ring
  simp only [translations, markingOrders, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero, Nat.reduceMul,
    Nat.cast_ofNat, Nat.cast_one, div_one,
    (ClassicalBernoulliLoop.translation_coefficients X i).2.2,
    ClassicalBernoulliLoop.cubic_translation,
    GenusTwoClassicalCubic.quartic_translation, quintic_translation, push_eq U F N P K Q hK H,
    ← show b = diagonal X i from rfl, ← show c = cubicLog X i from rfl]
  rw [ha, hb, hb', hc, hd, hd', hd'', he, hm]
  change _ = P.monomial g S h d * (f • _ + (m+m) • _)
  simp [terms, merge, polynomial, value, Algebra.smul_def]
  ring

end AxiomaticGW.GKM.GenusTwoClassicalQuartic
