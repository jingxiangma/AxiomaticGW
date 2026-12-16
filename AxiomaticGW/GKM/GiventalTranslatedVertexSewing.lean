/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalTranslationFactorial

/-!
# Separating sewing of the factorial-weighted translated vertex

Sum the actual iterated forgetful pushforwards for a fixed number of new markings.
After restriction to a separating boundary the two components carry independently
translated vertices. Old cotangent powers stay on their original markings.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalTranslatedVertexSewing
open ForgottenCotangentProducts PsiBoundaryExpansion GiventalTranslationSplitting
open scoped TensorProduct

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The input sum of a fixed translation layer. The mark with index `j` carries the
coefficient of the translation at power `j+2` and the forgetful exponent `j+1`. -/
def weighted {V : Type*} [AddCommMonoid V] [Module K V] (d m : ℕ) (t : ℕ → K)
    (f : List ℕ → V) : V :=
  algebraMap ℚ K (m.factorial : ℚ)⁻¹ • ∑ x : Fin m → Fin d,
    (∏ j, t ((x j).val + 2)) • f (List.ofFn (fun j ↦ (x j).val + 1))

private theorem weighted_map {V W : Type*} [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (L : V →ₗ[K] W) (d m : ℕ) (t : ℕ → K) (f : List ℕ → V) :
    L (weighted d m t f) = weighted d m t (fun l ↦ L (f l)) := by
  simp only [weighted, map_smul, map_sum]

private theorem weighted_tensor {A E : Type*} [CommRing A] [CommRing E] [Algebra K A] [Algebra K E]
    (d m : ℕ) (t : ℕ → K) (f : List ℕ → A) (g : List ℕ → E) :
    weighted d m t (fun l ↦ ((placements l).map (fun p ↦ f p.1 ⊗ₜ[K] g p.2)).sum) =
      ∑ ij ∈ Finset.antidiagonal m, weighted d ij.1 t f ⊗ₜ[K] weighted d ij.2 t g := by
  classical
  let V := A ⊗[K] E
  letI : Algebra ℚ V := ((algebraMap K V).comp (algebraMap ℚ K)).toAlgebra
  have rational (x : ℚ) : algebraMap ℚ V x = algebraMap K V (algebraMap ℚ K x) := rfl
  have hw := GiventalTranslationFactorial.weighted_placements m (fun x : Fin d ↦ x.val + 1)
    (fun x ↦ algebraMap K V (t (x.val + 2))) (fun l r ↦ (f l ⊗ₜ[K] g r : V))
  simp only [rational, ← map_prod, ← map_mul, ← Algebra.smul_def] at hw
  rw [show weighted d m t (fun l ↦ ((placements l).map (fun p ↦ f p.1 ⊗ₜ[K] g p.2)).sum) =
    _ from hw]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [weighted, TensorProduct.smul_tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_mul]
  rw [Finset.sum_comm]

universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R] {C : StableCurveCohomology R}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I) (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) (Kψ : PsiForgetFormula P)
    (Q : ForgetfulSquareCompatibility U F) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (B : GluingForgetfulCompatibility F N)
    (J : ForgetfulSeparatingComposition U F)

/-- One geometric vertex layer, formed from the original labelled forgetful pushforwards. -/
def vertex (d m : ℕ) (t : ℕ → R) (g : ℕ) (S : Type) [Fintype S] (s : StableArity g S)
    (p : S → ℕ) : C.H g S :=
  weighted d m t (push U P g S s p)

include F N Kψ Q hK H B J in
/-- Restrict a full geometric layer against any class pushed from the separating boundary.
Each matching pair of component layers has its own factorial and its old cotangent powers.
The sum uses all ordered decompositions of the original number of forgotten marks. -/
theorem separating (d m : ℕ) (t : ℕ → R) {g h : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity g (Option S)) (q : StableArity h (Option T)) (p : S ⊕ T → ℕ)
    (z : C.H g (Option S) ⊗[R] C.H h (Option T)) :
    vertex U P d m t (g + h) (S ⊕ T) (s.separating q) p * F.push g h S T s q z =
      F.push g h S T s q
        ((∑ ij ∈ Finset.antidiagonal m,
          vertex U P d ij.1 t g _ s (PsiClasses.separatingLeftPowers p) ⊗ₜ[R]
            vertex U P d ij.2 t h _ q (PsiClasses.separatingRightPowers p)) * z) := by
  let X := push U P (g + h) (S ⊕ T) (s.separating q) p
  let L := push U P g (Option S) s (PsiClasses.separatingLeftPowers p)
  let E := push U P h (Option T) q (PsiClasses.separatingRightPowers p)
  let test := LinearMap.mulRight R (F.push g h S T s q z)
  let glue := (F.push g h S T s q).comp (LinearMap.mulRight R z)
  change test (weighted d m t X) =
    glue (∑ ij ∈ Finset.antidiagonal m, weighted d ij.1 t L ⊗ₜ[R] weighted d ij.2 t E)
  rw [weighted_map, ← weighted_tensor d m t L E, weighted_map]
  apply congrArg (weighted d m t)
  funext l
  exact separating_placements U F N P Kψ Q hK H B J s q p l z

end AxiomaticGW.GKM.GiventalTranslatedVertexSewing
