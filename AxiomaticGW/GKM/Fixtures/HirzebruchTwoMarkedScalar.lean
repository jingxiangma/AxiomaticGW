/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.GenusTwoLocalizationClass
public import AxiomaticGW.GKM.GiventalNovikovTopological
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor

/-! # The one-marked genus-two fundamental coefficient at twice the exceptional class

The connected degree-zero projection leaves the undecorated vertex. Its two
handles cancel one metric factor, leaving the moving inverse metric times
the moving insertion. The product includes their two exceptional coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedScalar

open EquivariantCoefficients HirzebruchTwoWindow Matrix
open GiventalNovikovGraphAction GiventalNovikovEdge

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "Series" => NovikovSeries D Coefficient
local notation "Mat" => Matrix (Fin 4) (Fin 4) Series
local notation "st" => GenusTwoLocalizationClass.stable 1

/-- The three ordered splittings of the double class in the column of a flat basis state. -/
def entry (P : Mat) (h : Fin 4 → Series) (j : Fin 4) : Coefficient :=
  ∑ i, (h i 0 * P i j β + h i ε * P i j ε + h i β * P i j 0)

private theorem double_product (v w : Series) :
    NovikovSeries.coeff D β (v * w) = v 0 * w β + v ε * w ε + v β * w 0 := by
  rw [NovikovSeries.coeff_mul, double_splittings, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
  rfl

variable {g h u : Fin 4 → Series} {P Q η : Mat} {N : ℕ}
    {R : ℕ → Mat} {T : ℕ → Fin 4 → Series}
    (jet : GiventalNovikovJet.Certified D 2 N g h R T)
    (frame : GiventalNovikovFrame.Certified D 2 g P Q η u)
    {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 2 (Fin 1)) (D₀ : ConnectedDegreeZero C)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental 2 (Fin 1) st)) = 1)

include hfund

/-- The scalar of the full packet on any constant surface state uses only the
inverse metric and the restriction matrix. No positive loop order is needed. -/
theorem scalar (a : Fin 4 → Coefficient) :
    D₀.scalar 2 (Fin 1) st (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a)) =
      ∑ j, entry P h j * a j := by
  rw [frame.flatTensor_apply, scalar_surfaceClass_eq_topological jet frame β double_mem 2 st
    Z D₀ hfund, ← frame.restrict_project]
  let v := fun j ↦ NovikovSeries.C D (a j)
  change coeffAt ⟨β, double_mem⟩ ((FixedPointAlgebra.algebra jet.inverseMetricUnit).correlator
    2 (Fin 1) (fun _ i ↦ project D 2 ((P *ᵥ v) i))) = _
  simp only [FixedPointTFT.correlator_eq, Fin.prod_univ_one, pow_two, Units.inv_mul_cancel_left]
  change coeffAt ⟨β, double_mem⟩ (∑ i, project D 2 (h i) * project D 2 ((P *ᵥ v) i)) = _
  simp only [← map_mul, ← map_sum, coeffAt_project]
  change NovikovSeries.coeff D β (∑ i, h i * ∑ j, P i j * NovikovSeries.monomial D 0 (a j)) = _
  simp only [Finset.mul_sum, ← mul_assoc, map_sum, NovikovSeries.coeff_mul_monomial_zero,
    double_product, entry, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Four checks in the order unit, hyperplane, exceptional divisor, point
identify the fundamental coefficient on every flat state of the submitted packet. -/
theorem scalar_of_entries (he : ∀ j, entry P h j = ![-1, 0, -3 * (x + y), 0] j)
    (a : Fin 4 → Coefficient) :
    D₀.scalar 2 (Fin 1) st (frame.flatTensor jet β double_mem 2 Z (fun _ ↦ a)) =
      -a 0 - 3 * (x + y) * a 2 := by
  rw [scalar jet frame Z D₀ hfund]
  simp only [he, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    neg_mul, one_mul, zero_mul, add_zero, sub_eq_add_neg]

end AxiomaticGW.GKM.HirzebruchTwoMarkedScalar
