/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutLower
public import AxiomaticGW.GKM.GiventalEllipticHandleContraction

/-! # The complete diagonal contraction on the genus-two handle cut

The two labels keep their original order. All three coefficients below
degree two include the moving inverse metric before coefficient extraction.
The remaining term belongs to degree two and is evaluated by `integrate_top`.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticTwoFrame TautologicalStratum
open GiventalGenusTwoHandle (flagsStable)
open GiventalGenusTwoHandleMoments (line flag_psi flag_kappa)
open StrataModule (basis)

local notation "S" => Option (Option (Fin 0))
local notation "t" => flagsStable (Fin 0)
local notation "δ" => GiventalGenusTwoHandleMoments.tail
open EllipticPairTopFrame (columns columns_codimension complete_frame columns_injective)
open GiventalEllipticHandleContraction (inputs)
open GiventalBoundaryPrecision (map_sum_at)
open GiventalGraphAction (Factors)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (c : Certified D E n g h R T) (hn : 2 ≤ n)

attribute [local instance] GiventalNovikovEdge.rationalAlgebra
local notation "π" => project D E
local notation "e" i:arg => (fun _ : Fin 2 ↦ Pi.single i (1 : NovikovSeries D K))

variable (β : B) (hb : β ∈ D.bounded E) {C : StableCurveCohomology K}
local notation "ρ" => C.rename 1 _ _ stable t labels
local notation "J" => GiventalGraphAction.Factors.truncate (factors c) hn
local notation "out" => coeffAtLinear (D := D) (K := K) (Subtype.mk β hb)

variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : GiventalGenusTwoHandleMoments.Geometry G.forget G.sep G.irr G.psi)
    (Y : StrataRealization C 1 S)
    (hr : Z.RelabelCompatible Y stable t labels) (a : Fin 0 → ι → NovikovSeries D K)

/-- Both flags receive the same idempotent in the diagonal metric contraction. -/
def cut : C.H 1 S :=
  ∑ i, (factors c).graphClass (fun x ↦ coeffAt ⟨β, hb⟩ (π (h i) * x)) 1 Y (inputs i a)

include L hr in
private theorem color (i : ι) :
    (factors c).graphClass (fun x ↦ out (π (h i) * x)) 1 Y (inputs i a) =
    out (π (h i)) • (1 : C.H 1 S) +
      out (π (h i) * (2 * (∑ j, π (R 1 i j)) + 10 * π (R 1 i i))) • line G.irr +
      out (π (h i) * ((∑ j, π (R 1 i j)) - 2 * π (R 1 i i) +
        (∑ j, π (R 1 j i)))) • δ G.sep +
      ∑ r, out (π (h i) * (J).stratumCoefficient (columns r) (e i)) •
        ρ (Z.map (basis (columns r))) := by
  have aligned : inputs i a ∘ labels = (e i) := by
    funext r
    fin_cases r <;> rfl
  rw [← Factors.graphClass_relabel _ _ Z Y stable t labels hr, aligned]
  have eq := map_sum_at (factors c) hn (fun x ↦ out (π (h i) * x)) Z (e i)
    (ρ).toLinearMap (by
      intro d hd x hx
      rw [C.eq_zero_of_dimension_lt 1 _ stable d x hx ((by decide :
        StableArity.dimension 1 (Fin 2) = 2) ▸ hd), map_zero])
  have low : (boundedStrata (Fin 2) 1 2).filter (fun x ↦ x.codimension ≠ 2) =
      boundedStrata (Fin 2) 1 1 := by
    ext x
    rw [Finset.mem_filter, mem_boundedStrata, mem_boundedStrata]
    omega
  rw [show Classical.decEq (Fin 2) = (inferInstance : DecidableEq (Fin 2)) from
    Subsingleton.elim _ _] at eq
  simp only [AlgEquiv.toLinearMap_apply] at eq
  rw [eq, ← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ x.codimension = 2),
    low, ← complete_frame, Finset.sum_image (fun _ _ _ _ h ↦ columns_injective h),
    add_comm, lower c hn β hb G L]
  apply congrArg₂ (· + ·) rfl
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Factors.truncate_stratumCoefficient _ hn _ (columns_codimension r).le]

include L hr in
/-- Decomposition of the full moving handle cut in the elliptic frame.
The degree-two remainder is the sum of all nineteen geometric columns. -/
theorem expansion :
    cut c β hb Y a =
    coeffAt ⟨β, hb⟩ (∑ i, π (h i)) • (1 : C.H 1 S) +
      coeffAt ⟨β, hb⟩ (∑ i, π (h i) *
        (2 * (∑ j, π (R 1 i j)) + 10 * π (R 1 i i))) • line G.irr +
      coeffAt ⟨β, hb⟩ (∑ i, π (h i) * ((∑ j, π (R 1 i j)) - 2 * π (R 1 i i) +
        (∑ j, π (R 1 j i)))) • δ G.sep + top c hn β hb Z := by
  change (∑ i, (factors c).graphClass (fun x ↦ out (π (h i) * x)) 1 Y (inputs i a)) =
    out (∑ i, π (h i)) • (1 : C.H 1 S) +
      out (∑ i, π (h i) * (2 * (∑ j, π (R 1 i j)) + 10 * π (R 1 i i))) • line G.irr +
      out (∑ i, π (h i) * ((∑ j, π (R 1 i j)) - 2 * π (R 1 i i) +
        (∑ j, π (R 1 j i)))) • δ G.sep + top c hn β hb Z
  simp only [color c hn β hb G L Y hr a, Finset.sum_add_distrib, map_sum, Finset.sum_smul]
  rfl

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
