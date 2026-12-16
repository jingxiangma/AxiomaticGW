/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleCutGeometry
public import AxiomaticGW.GKM.GiventalActionTensor
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopFrame
public import AxiomaticGW.GKM.Fixtures.EllipticPairTopContractionData
import AxiomaticGW.GKM.GiventalRefinementPacket

/-! # Top class in the moving elliptic contraction of an unmarked handle

The ordered labels are restored on all nineteen generators. The metric
enters before extracting any Novikov coefficient. The numerical comparison
uses 24 times integration on both sides.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalEllipticTwoFrame TautologicalStratum
open GiventalGenusTwoHandle (flagsStable)
open StrataModule (basis)

local notation "S" => Option (Option (Fin 0))
local notation "t" => flagsStable (Fin 0)
open EllipticPairTopFrame (columns columns_codimension)
open EllipticPairTopContraction (mass)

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

variable (Z : StrataRealization C 1 (Fin 2))

/-- The complete degree-two contraction on the original ordered branches. -/
def top : C.H 1 S :=
  ∑ i, ∑ r, coeffAt ⟨β, hb⟩ (π (h i) * (J).stratumCoefficient (columns r) (e i)) •
    ρ (Z.map (basis (columns r)))

/-- The raw top sum stays in the homogeneous degree-two piece. -/
theorem top_degree : top c hn β hb Z ∈ (C.H 1 S).degree 2 := by
  refine ((C.H 1 S).degree 2).sum_mem fun i _ ↦ ((C.H 1 S).degree 2).sum_mem fun r _ ↦ ?_
  apply Submodule.smul_mem
  apply C.rename_degree
  simpa only [columns_codimension] using Z.map_basis_degree (columns r)

/-- Geometric interpretation of the nineteen raw masses, before dividing
by the graph symmetries already present in the coefficients. -/
def Volumes (I : StableCurveIntegration C) : Prop :=
  ∀ r, 24 * I.integrate 1 _ stable (Z.map (basis (columns r))) = algebraMap ℚ K (mass r)

/-- Exact comparison to the quadratic trace of the nineteen graph coefficients. -/
theorem integrate_top (I : StableCurveIntegration C) (vol : Volumes Z I) :
    24 * I.integrate 1 _ t (top c hn β hb Z) =
      coeffAt ⟨β, hb⟩ (∑ i, π (h i) * ∑ r, algebraMap ℚ (Coefficients D K E) (mass r) *
        (J).stratumCoefficient (columns r) (e i)) := by
  change _ = out (∑ i, π (h i) * ∑ r, algebraMap ℚ (Coefficients D K E) (mass r) *
    (J).stratumCoefficient (columns r) (e i))
  simp only [top, map_sum, map_smul, I.integrate_rename, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  let x := (J).stratumCoefficient (columns r) (e i)
  change 24 * (coeffAt ⟨β, hb⟩ (π (h i) * x) * _) = coeffAt ⟨β, hb⟩
    (π (h i) * (algebraMap ℚ (Coefficients D K E) (mass r) * x))
  rw [mul_comm (algebraMap ℚ _ _) x, ← mul_assoc (π (h i)),
    GiventalRefinementPacket.coeffAt_rational_mul, ← vol r, mul_left_comm]

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
