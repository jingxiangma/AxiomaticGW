/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorProjection
public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.GiventalUnitBoundary
public import AxiomaticGW.GKM.GiventalUnitTranslation

/-! # Projection of a finite graph action to one primitive curve

Keep the constant term and the coefficient of a single generator as a dual
number throughout the graph calculation. The original energy window can
contain decomposable curves. The projection commutes with all factors and
rational weights, so reading the tangent component of the final graph gives
the desired class without an assumption on those other coefficients.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open GiventalGraphAction Matrix
open GiventalNovikovEdge (Coefficients rationalAlgebra)
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Direction Index)

variable (X : SurfaceTarget) (K : Type*) [CommRing K] (d : Direction X)
    {E N : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g h : ι → NovikovSeries X.effective K}
    {R : ℕ → Matrix ι ι (NovikovSeries X.effective K)}
    {T : ℕ → ι → NovikovSeries X.effective K}
    (jet : GiventalNovikovJet.Certified X.effective E N g h R T)

local notation "π" => project X K d hb
local notation "ε" => extract X K d

include hb jet in
/-- The extracted norm, inverse norm and loop satisfy both metric laws.
In particular, interchanging the two projected flags is valid. -/
theorem laws :
    GiventalMetricEdge.Laws N (fun i ↦ ε (g i)) (fun i ↦ ε (h i))
      (fun n ↦ (R n).map ε) := by
  have L := GiventalNovikovEdge.laws jet
  constructor
  · intro i
    simpa only [map_mul, map_one, project_mk] using congrArg π (L.reciprocal i)
  · intro n i j
    simpa only [map_sum, map_mul, map_pow, map_neg, map_one, apply_ite π, map_zero,
      Matrix.map_apply, project_mk] using congrArg π (L.symplectic n i j)

variable [Algebra ℚ K]

/-- Rational weights on the original truncated graph action. -/
local instance : Algebra ℚ (Coefficients X.effective K E) :=
  rationalAlgebra X.effective K E

/-- Evaluate the signed adjoint legs, vertex translations and two-flag edges
directly in dual numbers, allowing the two components of each marking to vary. -/
def factors : Factors N (DualNumber K) ι (ι → DualNumber K) where
  vertex i genus κ := ε (g i) * ε (h i) ^ genus * translation (fun n j ↦ ε (T n j)) i κ
  leg p i a := ∑ j, ε (h i) * ((-1)^p * ε (R p j i)) * ε (g j) * a j
  edge := GiventalMetricEdge.edge (fun i ↦ ε (g i)) (fun i ↦ ε (h i))
    (fun n ↦ (R n).map ε)
  swap := GiventalMetricEdge.flag_symmetry (laws X K d hb jet)

local notation "J" => GiventalNovikovGraphAction.factors jet
local notation "Jε" => factors X K d hb jet

private theorem project_vertex (i : ι) (genus : ℕ) (κ : ℕ+ →₀ ℕ) :
    π ((J).vertex i genus κ) = (Jε).vertex i genus κ := by
  simp only [GiventalNovikovGraphAction.factors, factors, translation, map_sum, map_prod,
    map_mul, map_pow, map_natCast, project_rational, project_mk]

private theorem project_leg (p : ℕ) (i : ι) (a : ι → NovikovSeries X.effective K) :
    π ((J).leg p i a) = (Jε).leg p i (fun j ↦ ε (a j)) := by
  simp only [GiventalNovikovGraphAction.factors, factors, GiventalNovikovEdge.inverseLeg,
    map_sum, map_mul, map_pow, map_neg, map_one, project_mk]

private theorem project_edge (p q : ℕ) (i j : ι) :
    π ((J).edge p q i j) = (Jε).edge p q i j := by
  simp only [GiventalNovikovGraphAction.factors, factors, GiventalNovikovEdge.edge,
    GiventalMetricEdge.edge, GiventalMetricEdge.numerator, Matrix.map_apply,
    map_sum, map_sub, map_pow, map_mul, map_neg, map_one, apply_ite π, map_zero, project_mk]

variable {S : Type} [Fintype S]

/-- Projection commutes with the full colouring sum, including automorphisms. -/
theorem project_coefficient (G : DecoratedStableGraph S) (a : S → ι → NovikovSeries X.effective K) :
    π ((J).coefficient G a) = (Jε).coefficient G (fun s i ↦ ε (a s i)) := by
  simp only [Factors.coefficient, Factors.colored, map_mul, map_sum, map_prod,
    project_rational, project_vertex, project_leg, project_edge]

/-- The equality descends to the isomorphism class and respects the order cutoff. -/
theorem project_stratumCoefficient {genus : ℕ} (x : TautologicalStratum genus S)
    (a : S → ι → NovikovSeries X.effective K) :
    π ((J).stratumCoefficient x a) = (Jε).stratumCoefficient x (fun s i ↦ ε (a s i)) := by
  induction x using Quotient.inductionOn with
  | h G =>
    change π (if G.1.codimension ≤ N then _ else 0) = (if G.1.codimension ≤ N then _ else 0)
    split
    · exact project_coefficient X K d hb jet G.1 a
    · exact map_zero _

/-- Every realized class at this generator is obtained by taking the tangent
component of the dual-number graph sum. No stable-dimension cutoff is needed. -/
theorem graphClass {C : StableCurveCohomology K} (genus : ℕ) (Z : StrataRealization C genus S)
    (a : S → ι → NovikovSeries X.effective K) :
    GiventalNovikovGraphAction.graphClass jet (generator X d) hb genus Z a =
      (Jε).graphClass TrivSqZeroExt.snd genus Z (fun s i ↦ ε (a s i)) := by
  classical
  unfold GiventalNovikovGraphAction.graphClass Factors.graphClass
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← project_stratumCoefficient X K d hb jet x a, snd_project]

omit [Algebra ℚ K] in
include hb jet in
/-- The extracted quadratic translation is the row sum of the linear loop. -/
theorem translation_two (hn : 1 ≤ N) (i : ι) :
    ε (T 2 i) = ∑ j, ε (R 1 i j) := by
  simpa only [map_sum, project_mk] using
    congrArg π (GiventalUnitBoundary.translation_two jet hn i)

include hb jet in
/-- The cubic translation retains the matrix-square correction. Multiplication
uses both ordered splittings of the generator, including its zero summand. -/
theorem translation_three (hn : 2 ≤ N) (i : ι) :
    ε (T 3 i) = ∑ j, ((R 2).map ε - (R 1).map ε * (R 1).map ε) i j := by
  let φ := GiventalNovikovEdge.project (K := K) X.effective E
  have zero (j : ι) : φ (T 0 j) = 0 := by
    rw [← map_zero φ]
    exact (GiventalNovikovJet.quotient_eq_iff X.effective E _ _).mpr (jet.translation_zero j)
  have first (j : ι) : φ (T 1 j) = 0 := by
    simpa only [GiventalNovikovGraphAction.leg_zero, Pi.one_apply, map_one, if_true,
      add_eq_right] using GiventalUnitTranslation.unit_leg jet 0 (Nat.zero_le _) j
  have identity (j : ι) : φ (R 0 i j) = if i = j then 1 else 0 :=
    (congrFun (congrFun (GiventalNovikovEdge.normalized jet) i) j).trans (Matrix.one_apply ..)
  have eq : φ (∑ a ∈ Finset.range 4, ∑ j, R a i j * T (3 - a) j) =
      φ (∑ j, R 2 i j) := by
    apply (GiventalNovikovJet.quotient_eq_iff X.effective E _ _).mpr
    intro β hβ
    change NovikovSeries.coeff X.effective β (∑ a ∈ Finset.range 4, ∑ j, R a i j * T (3 - a) j) =
      NovikovSeries.coeff X.effective β (∑ j, R 2 i j)
    simp only [map_sum]
    have h := jet.flatUnit ⟨3, by omega⟩ β hβ i
    change GiventalNovikovJet.translationCoeff X.effective R T 3 β i =
      GiventalNovikovJet.translationRhs X.effective R 3 β i at h
    simpa only [GiventalNovikovJet.translationCoeff, GiventalNovikovJet.productCoeff_eq,
      GiventalNovikovJet.translationRhs, Nat.reduceEqDiff, false_and, if_false, sub_zero,
      NovikovSeries.coeff_apply] using h
  simp only [map_sum, map_mul] at eq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub,
    zero_add, zero, first, mul_zero, Finset.sum_const_zero, add_zero, identity,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at eq
  have h := congrArg π eq
  simp only [φ, map_add, map_sum, map_mul, project_mk, translation_two X K d hb jet (by omega)] at h
  rw [eq_sub_iff_add_eq.mpr h]
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.mul_apply, Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j ↦ ε (R 1 i k) * ε (R 1 k j))]

open EquivariantCoefficients

/-- Use the restriction of scalars through the chosen rational algebra.
This fixes the module structure when the base is a localization. -/
abbrev dualAlgebra : Algebra ℚ (DualNumber K) := inferInstance

/-- Use the rational action of the projection for toric insertions. -/
local instance : Algebra ℚ (DualNumber Coefficient) := dualAlgebra Coefficient

/-- In the two-marked elliptic calculation, flat basis states become the
two columns of the *projected moving* frame, with both components retained. -/
theorem packetClass {C : StableCurveCohomology Coefficient}
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (frame : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E N g h R T)
    (Z : StrataRealization C 1 (Fin 2)) (j l : Index X) :
    EllipticPairHodge.packetClass X frame jet Z (generator X d) hb
        ![Pi.single j 1, Pi.single l 1] =
      (factors X Coefficient d hb jet).graphClass TrivSqZeroExt.snd 1 Z
        ![(P.map (extract X Coefficient d)).col j,
          (P.map (extract X Coefficient d)).col l] := by
  rw [EllipticPairHodge.packetClass, GiventalNovikovFrame.Certified.surfaceClass,
    graphClass X _ d hb jet]
  have hs (k : Index X) :
      (fun i ↦ NovikovSeries.C X.effective
        ((Pi.single k 1 : Index X → Coefficient) i)) =
        Pi.single k (1 : NovikovSeries X.effective Coefficient) := by
    funext i
    simp only [Pi.single_apply, apply_ite (NovikovSeries.C X.effective), map_one, map_zero]
  congr 1
  funext s i
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one,
    hs, mulVec_single_one, col_apply, Matrix.map_apply]

end AxiomaticGW.GKM.GeneratorProjection
