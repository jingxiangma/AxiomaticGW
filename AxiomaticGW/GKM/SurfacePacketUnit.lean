/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketNormalization
public import AxiomaticGW.GKM.GiventalNovikovRestriction
public import AxiomaticGW.GKM.GiventalFourPointUnit

/-! # The genus-zero flat unit in the original surface basis

States and the quantum projectors may vary with the effective class. The checked
frame identifies its unit with the sum of projectors in the finite-energy ring.
This suffices to forget that marking in the whole four-point class, with the
other three insertions expressed in their original basis.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix GiventalNovikovEdge
open TautologicalStratum GiventalNovikovGraphAction

universe v
variable {B ι : Type*} {K : Type v} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Algebra ℚ K] [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h u : ι → NovikovSeries D K} {P Q eta : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    {C : StableCurveCohomology K}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

private theorem gram_pair {A I : Type*} [CommRing A] [Fintype I] [DecidableEq I]
    (p : Matrix I I A) (d x y : I → A) :
    (∑ k, d k * ((p *ᵥ x) k * (p *ᵥ y) k)) = x ⬝ᵥ ((pᵀ * diagonal d * p) *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro k _
  rw [mulVec_diagonal]
  ring

/-- The three-point class of the submitted unit and two arbitrary moving surface
states is the requested coefficient of their pairing in the original surface metric. -/
theorem surface_threePoint_unit (Z₃ : StrataRealization C 0 (Fin 3))
    (a b : ι → NovikovSeries D K) :
    F.surfaceClass J β hβ 0 Z₃ ![u,a,b] = (a ⬝ᵥ (eta *ᵥ b)) β •
      Z₃.map (StrataModule.basis (fundamental 0 _ StableArity.zero_fin_three)) := by
  rw [surfaceClass, threePoint]
  apply congrArg (· • _)
  apply (GiventalNovikovJet.quotient_eq_iff D E _ _).mp _ β hβ
  change project D E _ = project D E _
  have hu (i : ι) := congrFun ((F.restrict_project u).trans F.unit_eq) i
  change ∀ i, project D E ((P *ᵥ u) i) = 1 at hu
  simp only [Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
    map_sum, map_mul, hu, one_mul]
  let π := project (K := K) D E
  have mv (m : Matrix ι ι (NovikovSeries D K)) (x : ι → NovikovSeries D K) (k : ι) :
      π ((m *ᵥ x) k) = (m.map π *ᵥ (fun j ↦ π (x j))) k := by
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  change (∑ i, π (g i) * (π ((P *ᵥ a) i) * π ((P *ᵥ b) i))) = π (a ⬝ᵥ (eta *ᵥ b))
  simp_rw [mv P]
  rw [gram_pair, F.metric_eq]
  simp only [dotProduct, map_sum, map_mul, mv]
  rfl

/-- At every stable arity relabelling the surface insertions commutes with the
class computed by the moving frame, including all Novikov convolutions. -/
theorem surfaceClass_relabel {S S' : Type} [Fintype S] [Fintype S'] {genus : ℕ}
    (Z : StrataRealization C genus S) (Z' : StrataRealization C genus S')
    (h : StableArity genus S) (h' : StableArity genus S') (e : S ≃ S')
    (hZ : Z.RelabelCompatible Z' h h' e) (a : S' → ι → NovikovSeries D K) :
    C.rename genus S S' h h' e (F.surfaceClass J β hβ genus Z (a ∘ e)) =
      F.surfaceClass J β hβ genus Z' a :=
  (factors J).graphClass_relabel (coeffAt ⟨β,hβ⟩) Z Z' h h' e hZ (fun s ↦ P *ᵥ a s)

variable (hn : 1 ≤ N)
    (Z : StrataRealization C 0 (Fin 4)) (Z₃ : StrataRealization C 0 (Fin 3))
    (hz : Z.map (StrataModule.basis (fundamental 0 (Fin 4) WDVV.stableArity)) = 1)
    (h₃ : Z₃.map (StrataModule.basis (fundamental 0 _ StableArity.zero_fin_three)) = 1)
    (hdiv : ∃ z : C.H 0 (Fin 4),
      Z.map (StrataModule.basis (kappaGenerator 0 (Fin 4) WDVV.stableArity 1)) = z ∧
      (∀ s, Z.map (StrataModule.basis
        (oneVertex 0 (Fin 4) WDVV.stableArity 0 (Pi.single s 1))) = z) ∧
      ∀ t, Z.map (StrataModule.basis (WDVV.columns t)) = z)
include hn hz h₃ hdiv

/-- Inserting the submitted surface unit gives the forgetful pullback of the
three-point surface class. The divisor realization input follows from
`GiventalFourPointUnit.divisors` under the geometric gluing and forgetful laws. -/
theorem surface_fourPoint_unit (a : Fin 3 → ι → NovikovSeries D K) :
    F.surfaceClass J β hβ 0 Z (Fin.cons u a) =
      C.rename 0 _ (Fin 4) StableArity.zero_fin_three.option WDVV.stableArity
        (finSuccEquiv 3).symm (C.forget 0 (Fin 3) StableArity.zero_fin_three
          (F.surfaceClass J β hβ 0 Z₃ a)) := by
  let a' : Fin 4 → ι → NovikovSeries D K := Fin.cons 1 (fun s ↦ P *ᵥ a s)
  have hu (i : ι) : project D E ((P *ᵥ u) i) = project D E 1 := by
    rw [map_one]; exact congrFun ((F.restrict_project u).trans F.unit_eq) i
  have hs (s : Fin 4) (i : ι) (b : B) (hb : b ∈ D.bounded E) :
      (P *ᵥ (Fin.cons u a : Fin 4 → ι → NovikovSeries D K) s) i b = a' s i b := by
    refine Fin.cases ?_ (fun _ ↦ rfl) s
    exact (GiventalNovikovJet.quotient_eq_iff D E _ _).mp (hu i) b hb
  change GiventalNovikovGraphAction.graphClass J β hβ 0 Z _ = _
  exact (GiventalNovikovRestriction.graphClass_restrict (Nat.le_refl E) J β hβ 0 Z _ a' hs).trans
    (GiventalFourPointUnit.flat_unit J hn β hβ a' (Fin.cons_zero ..) Z Z₃ hz h₃ hdiv)

omit hdiv in
/-- A geometric entry point for the surface packet. Compatibility of the realized
cotangent classes, a forgotten marking and the three labelled separating gluings
supplies all four-point divisor identifications. -/
theorem surface_fourPoint_unit_of_geometry {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {G : SeparatingPushforward C I}
    (sq : ForgetfulSquareCompatibility U G) (M : NonseparatingPushforward C I)
    (ψ : PsiClasses C) (Kψ : PsiForgetFormula ψ)
    (hψ : PsiBoundaryExpansion.TailCompatible Kψ G M)
    (H : PsiBoundaryExpansion.TailForgetCompatible C)
    (Z₅ : StrataRealization C 0 (Option (Fin 4)))
    (A : StrataRealization C 0 (Option (Fin 2))) (W : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hp : Z.LegPsiCompatible ψ WDVV.stableArity)
    (hk : Z.KappaForgetfulCompatible Z₅ U WDVV.stableArity 1)
    (hnew : Z₅.LegPsiCompatible ψ WDVV.stableArity.option)
    (h₅ : Z₅.map (StrataModule.basis (fundamental _ _ WDVV.stableArity.option)) = 1)
    (hA : A.map (StrataModule.basis (fundamental _ _ StableArity.zero_option_fin_two)) = 1)
    (hsep : A.SeparatingCompatible A W G StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two)
    (hlabel : ∀ t, W.RelabelCompatible Z (StableArity.separating StableArity.zero_option_fin_two
      StableArity.zero_option_fin_two) WDVV.stableArity (WDVV.labels t))
    (a : Fin 3 → ι → NovikovSeries D K) :
    F.surfaceClass J β hβ 0 Z (Fin.cons u a) =
      C.rename 0 _ (Fin 4) StableArity.zero_fin_three.option WDVV.stableArity
        (finSuccEquiv 3).symm (C.forget 0 (Fin 3) StableArity.zero_fin_three
          (F.surfaceClass J β hβ 0 Z₃ a)) :=
  F.surface_fourPoint_unit J β hβ hn Z Z₃ hz h₃
    ⟨_, GiventalFourPointUnit.divisors sq M ψ Kψ hψ H Z Z₅ A W hz hp hk hnew h₅ hA
      hsep hlabel⟩ a

/-- Choose any four original marking labels and any of them for the unit.
The equivalence `e` sends zero to the unit and orders the three retained markings. -/
theorem surface_fourPoint_unit_relabel {S : Type} [Fintype S] (hS : StableArity 0 S)
    (e : Fin 4 ≃ S) (Z' : StrataRealization C 0 S)
    (hZ : Z.RelabelCompatible Z' WDVV.stableArity hS e) (a : S → ι → NovikovSeries D K)
    (hu : a (e 0) = u) :
    F.surfaceClass J β hβ 0 Z' a =
      C.rename 0 _ S StableArity.zero_fin_three.option hS ((finSuccEquiv 3).symm.trans e)
        (C.forget 0 (Fin 3) StableArity.zero_fin_three
          (F.surfaceClass J β hβ 0 Z₃ (fun s ↦ a (e s.succ)))) := by
  have hat : a ∘ e = Fin.cons u (fun s ↦ a (e s.succ)) :=
    funext fun s ↦ Fin.cases hu (fun _ ↦ rfl) s
  rw [← F.surfaceClass_relabel J β hβ Z Z' WDVV.stableArity hS e hZ, hat,
    F.surface_fourPoint_unit J β hβ hn Z Z₃ hz h₃ hdiv, C.rename_trans]
  rfl

/-- With two units the whole four-point class recovers the full moving metric
pairing of the other two original states, in the specified effective class. -/
theorem surface_fourPoint_pairing (a b : ι → NovikovSeries D K) :
    F.surfaceClass J β hβ 0 Z (Fin.cons u ![u,a,b]) =
      (a ⬝ᵥ (eta *ᵥ b)) β • (1 : C.H 0 (Fin 4)) := by
  rw [F.surface_fourPoint_unit J β hβ hn Z Z₃ hz h₃ hdiv,
    F.surface_threePoint_unit J β hβ, h₃, map_smul, map_one, map_smul, map_one]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
