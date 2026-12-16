/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorGraphAgreement
public import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket
public import AxiomaticGW.GKM.Fixtures.PrimitiveQuadraticTransport

/-! # Quadratic calibration at an individual Mori generator

The constant and one generator of a bounded packet can be compared with the
native first-order algebra without setting the remaining coefficients to
zero. In particular, an F₁ packet containing the ruling also retains twice
the exceptional curve. The latter has its own coefficient tests.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients FirstOrderFixedPoints SemisimpleCalibration
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open PrimitiveQuadraticLoop (quadratic)
open PrimitiveElliptic (linearMatrix)

variable (X : SurfaceTarget) (d : Direction X)

local notation "ε" => extract X Coefficient d
local notation "ρ" =>
  TrivSqZeroExt.map (LinearMap.proj d : (Direction X → Coefficient) →ₗ[Coefficient] Coefficient)
local notation "F" => presentation X

/-- Match the inputs of the graph action through order two at one generator.
Certification of the full frame and jet is a separate requirement. The
translated unit is then determined by the two loop coefficients. -/
structure Native
    (g h : Index X → NovikovSeries X.effective Coefficient)
    (P : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient))
    (R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)) : Prop where
  metric (i : Index X) : ε (g i) = ρ (norm (F).request.euler (F).pairs (F).weights i)
  reciprocal (i : Index X) :
    ε (h i) = ρ (inverseNorm (F).request.euler (F).pairs (F).weights i)
  basis : P.map ε = (PrimitiveNovikovWindow.forward X).map ρ
  linear : (R 1).map ε = (linearMatrix X 0).map ρ
  second : (R 2).map ε = (quadratic X).map ρ

/-- Transport by the input column's Bernoulli coefficient, in any primitive
direction. The last term vanishes on the diagonal. -/
theorem quadratic_entry (i j : Index X) :
    (quadratic X i j).snd d =
      (linearMatrix X 0 i j).snd d * EllipticClassicalDiagonal.diagonal X j +
      (linearMatrix X 0 i j).snd d / gap X d i j := by
  rw [PrimitiveElliptic.linear_coefficient, Pi.zero_apply]
  by_cases hij : i = j
  · subst j
    rw [PrimitiveQuadraticLoop.quadratic_coefficient, PrimitiveTaylorTranslation.offDiagonal,
      if_pos rfl, PrimitiveElliptic.linear_diagonal, Pi.zero_apply, zero_div]
  · have h := PrimitiveQuadraticTransport.recurrence X d i j hij
    rw [← sub_eq_iff_eq_add', eq_div_iff (gap_ne_zero X d i j hij), mul_comm]
    exact h

local notation "V" => NovikovSeries X.effective Coefficient

/-- At a retained generator, any two certified extensions of the native data
yield the same surface class through stable dimension two. Other curve
coefficients and the two truncation energies may differ. -/
theorem surfaceClass_agree {E B : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    (hb' : generator X d ∈ X.effective.bounded B)
    {g h u g' h' u' : Index X → V}
    {P Q η P' Q' η' : Matrix (Index X) (Index X) V}
    {R R' : ℕ → Matrix (Index X) (Index X) V}
    {T T' : ℕ → Index X → V}
    (frame : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (native : Native X d g h P R)
    (frame' : GiventalNovikovFrame.Certified X.effective B g' P' Q' η' u')
    (jet' : GiventalNovikovJet.Certified X.effective B 2 g' h' R' T')
    (native' : Native X d g' h' P' R')
    {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S] {genus : ℕ}
    (st : StableArity genus S) (hd : StableArity.dimension genus S ≤ 2)
    (Z : StrataRealization C genus S) (a : S → Index X → V) :
    frame.surfaceClass jet (generator X d) hb genus Z a =
      frame'.surfaceClass jet' (generator X d) hb' genus Z a := by
  unfold GiventalNovikovFrame.Certified.surfaceClass
  refine graphClass_agree_two X Coefficient d hb hb' jet jet' st hd
    (fun i ↦ (native.metric i).trans (native'.metric i).symm)
    (fun i ↦ (native.reciprocal i).trans (native'.reciprocal i).symm)
    (native.linear.trans native'.linear.symm) (native.second.trans native'.second.symm)
    Z _ _ ?_
  intro s i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hP := native.basis.trans native'.basis.symm
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg (· * ε (a s j)) (congrFun (congrFun hP i) j)

end AxiomaticGW.GKM.GeneratorProjection
