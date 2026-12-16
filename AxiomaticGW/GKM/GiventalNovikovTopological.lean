/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalThreePoint
public import AxiomaticGW.GKM.GiventalNovikovFrame
public import AxiomaticGW.GKM.FixedPointTFT
public import AxiomaticGW.CohFT.Topological
public import AxiomaticGW.Tautological.StrataRealizationDegree

/-! # The degree-zero part of a finite Novikov graph action

The only degree-zero graph is the unadorned one-vertex graph. Its scalar,
before curve extraction, agrees with the correlator of the moving diagonal
Frobenius algebra. This identifies an entire topological CohFT at every stable
arity, including the unit and both sewings over the finite Novikov quotient. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors
open TautologicalStratum
variable {K L ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι] {N : ℕ}
    {S : Type} [Fintype S]

variable [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L}

/-- Projection after a homogeneous realization retains just the fundamental coefficient
when the fundamental class is normalized to one. -/
theorem scalar_graphClass (J : Factors N K ι W) (out : K → L) (genus : ℕ)
    (st : StableArity genus S) (Z : StrataRealization C genus S) (D : ConnectedDegreeZero C)
    (hfund : Z.map (StrataModule.basis (fundamental genus S st)) = 1) (a : S → W) :
    D.scalar genus S st (J.graphClass out genus Z a) =
      out (J.stratumCoefficient (fundamental genus S st) a) := by
  classical
  unfold graphClass
  rw [map_sum, Finset.sum_eq_single (fundamental genus S st)]
  · rw [map_smul, hfund, map_one, smul_eq_mul, mul_one]
  · intro x hx hne
    have hd : x.codimension ≠ 0 := fun h ↦ hne (eq_fundamental_of_codimension_zero st x h.le)
    rw [map_smul, D.scalar_eq_zero_of_mem_degree st hd (Z.map_basis_degree x), smul_zero]
  · intro hx
    exact (hx ((@mem_boundedStrata S _ (Classical.decEq _) _ _ _).mpr
      ((fundamental_codimension ..).trans_le (Nat.zero_le _)))).elim

end AxiomaticGW.GKM.GiventalGraphAction.Factors

namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open GiventalNovikovJet GiventalNovikovEdge
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {S : Type} [Fintype S]
local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The moving inverse metric entries are units of the energy quotient. Their diagonal
Frobenius algebra supplies a topological CohFT with its unit and sewing theorems. -/
def topological (c : Certified D E N g h R T) :
    TopologicalCohFT (Coefficients D K E) (ι → Coefficients D K E) :=
  (FixedPointAlgebra.algebra c.inverseMetricUnit).toTopologicalCohFT

/-- This equality is in the Novikov quotient, so sewing retains every ordered curve split. -/
theorem fundamental_eq_topological (c : Certified D E N g h R T) (genus : ℕ)
    (st : StableArity genus S) (a : S → ι → NovikovSeries D K) :
    (factors c).stratumCoefficient (TautologicalStratum.fundamental genus S st) a =
      (topological c).omega genus S st (fun s i ↦ project D E (a s i)) := by
  rw [GiventalGraphAction.Factors.fundamental_coefficient]
  change _ = (FixedPointAlgebra.algebra c.inverseMetricUnit).correlator genus S _
  rw [FixedPointTFT.correlator_eq]
  simp only [leg_zero]
  apply Finset.sum_congr rfl
  intro i _
  change (project D E (g i) * project D E (h i) ^ genus *
    GiventalGraphAction.translation _ i 0) * _ = (project D E (g i) * project D E (h i) ^ genus) * _
  rw [GiventalGraphAction.translation_zero, mul_one]

/-- The connected degree-zero scalar of any normalized realization is the requested full
curve coefficient of the moving topological theory. -/
theorem scalar_graphClass_eq_topological (c : Certified D E N g h R T) (β : B)
    (hβ : β ∈ D.bounded E) (genus : ℕ) (st : StableArity genus S)
    {C : StableCurveCohomology K} (Z : StrataRealization C genus S) (D₀ : ConnectedDegreeZero C)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental genus S st)) = 1)
    (a : S → ι → NovikovSeries D K) :
    D₀.scalar genus S st (graphClass c β hβ genus Z a) =
      coeffAt ⟨β,hβ⟩ ((topological c).omega genus S st (fun s i ↦ project D E (a s i))) := by
  rw [graphClass, GiventalGraphAction.Factors.scalar_graphClass _ _ _ st Z D₀ hfund,
    fundamental_eq_topological]

/-- With insertions in the original surface basis, the scalar uses the proven moving
basis equivalence, retaining all products of their Novikov coefficients. -/
theorem scalar_surfaceClass_eq_topological (c : Certified D E N g h R T)
    {P Q eta : Matrix ι ι (NovikovSeries D K)} {u : ι → NovikovSeries D K}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (β : B) (hβ : β ∈ D.bounded E) (genus : ℕ) (st : StableArity genus S)
    {C : StableCurveCohomology K} (Z : StrataRealization C genus S) (D₀ : ConnectedDegreeZero C)
    (hfund : Z.map (StrataModule.basis (TautologicalStratum.fundamental genus S st)) = 1)
    (a : S → ι → NovikovSeries D K) :
    D₀.scalar genus S st (F.surfaceClass c β hβ genus Z a) =
      coeffAt ⟨β,hβ⟩ ((topological c).omega genus S st
        (fun s ↦ F.basisEquiv (fun i ↦ project D E (a s i)))) := by
  rw [GiventalNovikovFrame.Certified.surfaceClass,
    scalar_graphClass_eq_topological _ _ _ _ st Z D₀ hfund]
  simp_rw [← F.restrict_project]

end AxiomaticGW.GKM.GiventalNovikovGraphAction
