/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairHodge
public import AxiomaticGW.GKM.Fixtures.EllipticPairQuadraticTrace

/-! # The unweighted integral of the primitive elliptic fan

With both old powers zero, a top term at Hodge degree `h` has smoothing
power `arity − h` and multiplicity one. The empty end and the stable
rational end both contribute negatively. Combining all four placements
therefore gives a product of the differences of the two restrictions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairPrimaryIntegral

open EquivariantCoefficients EllipticPairCover EllipticPairFan EllipticPairHodge
open EllipticPairStabilization (stable multiplicity multiplicity_ne_zero_iff)
open EllipticPairCalibration (orientations addresses_eq)
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open GenusOnePsi (stableArity)

private theorem block (f : Factors) (ha : f.first = 0) (hb : f.second = 0)
    (h : ℕ) (hh : h ≤ 1) :
    ((exponents f h).map fun t ↦
      scale f * hodge f t.1 / f.weight ^ (t.2 + 1) *
        ((multiplicity f.retained f.first f.second t.1 t.2 : Coefficient) / 24)).sum =
      scale f * hodge f h / f.weight ^ (arity f - h + 1) / 24 := by
  have hold : old f = 0 := by simp only [old, ha, hb, ite_self, zero_add]
  have hn : 1 ≤ arity f := by unfold arity; omega
  have htop : multiplicity f.retained 0 0 h (arity f - h) = 1 := by
    unfold arity
    generalize f.retained = r
    rcases r with ⟨_ | _, _ | _⟩ <;> interval_cases h <;> decide
  simp only [exponents, hold, zero_add, List.map_map, Function.comp_apply, ha, hb,
    ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [Finset.sum_eq_single_of_mem (arity f - h) (Finset.mem_range.mpr (by omega)), htop,
    Nat.cast_one, ← mul_div_assoc, mul_one]
  intro k _ hk
  have hz : multiplicity f.retained 0 0 h k = 0 := by
    by_contra he
    have hsum := ((multiplicity_ne_zero_iff _ _ _ _ _).mp he).2.2
    simp only [ite_self, zero_add] at hsum
    unfold arity at hk
    omega
  rw [hz, Nat.cast_zero, zero_div, mul_zero]

private theorem primary_row (f : Factors) (ha : f.first = 0) (hb : f.second = 0)
    (hw : f.weight ≠ 0) :
    rowIntegral (f, expansion f) =
      (if f.retained.1 = f.retained.2 then -1 else 1) * f.edge * f.insertion *
        (f.euler / f.weight ^ 3 - f.tangentSum / f.weight ^ 2) / 24 := by
  have hr : rationalDegree f = 0 := by
    simp only [rationalDegree, ha, hb, zero_add, ite_self]
  simp only [rowIntegral, evaluate, expansion, profiles, if_pos hr, List.map_append,
    List.sum_append, List.map_map, Function.comp_def, smul_eq_mul]
  rw [block f ha hb 0 (by decide), block f ha hb 1 (by decide)]
  simp only [scale, hodge, arity, ha, hb, pow_zero, Nat.one_ne_zero, ↓reduceIte]
  generalize f.retained = r
  rcases r with ⟨_ | _, _ | _⟩ <;>
    norm_num [Bool.toNat] <;> field_simp <;> ring

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeCohFT.HodgeChernPolynomial C) (L : EllipticPairVolumes.Geometry U F N P)
    (hL : (H.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0)
    (d : Direction X) (j l : Index X)

/-- The four labelled placements reduce to one signed wall contribution. -/
theorem row_sum :
    ((addresses X d).map (fun z ↦ rowIntegral (row X d j l 0 0 z))).sum =
      ((orientations X d).map (EllipticPairQuadraticTrace.wall X d
        ((request X).restrictions.col j) ((request X).restrictions.col l))).sum := by
  rw [addresses_eq]
  induction orientations X d with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    congr 1
    have eval (r : Bool × Bool) := primary_row (factors X d j l 0 0 (z.1, z.2, r)) rfl rfl
      (weight_ne X d j l 0 0 _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, row, eval]
    simp only [EllipticPairQuadraticTrace.wall, factors, elliptic, opposite, Matrix.col_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    ring

include L hL in
/-- Integrate the unweighted primitive primary via the complete stabilized expansion,
retaining the outgoing smoothing sign at each choice of elliptic endpoint. -/
theorem integral :
    I.integrate 1 _ stable (classValue X U F P H d j l 0 0) =
      ((orientations X d).map (EllipticPairQuadraticTrace.wall X d
        ((request X).restrictions.col j) ((request X).restrictions.col l))).sum := by
  have h := integrate_rows U F N P L ((addresses X d).map (row X d j l 0 0))
  simp only [List.map_map, Function.comp_def] at h
  rw [← class_eq X U F N P H L hL d j l 0 0, h, row_sum]

end AxiomaticGW.GKM.EllipticPairPrimaryIntegral
