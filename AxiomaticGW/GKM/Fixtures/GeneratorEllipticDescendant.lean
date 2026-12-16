/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticHigher
public import AxiomaticGW.GKM.Fixtures.GeneratorProjection
public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails

/-! # A one-marked elliptic descendant at any retained Mori generator

Only one positive rational tail can occur. In stable dimension one the
only surviving powers on the main component are zero and one. Both terms
are computed in the submitted packet, including its curve-zero tensor.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Direction Index)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)

variable (X : SurfaceTarget) (d : Direction X)
    {E : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)

/-- At order zero the marking stays on the main component. A positive
transfer consumes the full generator in its two-point operator. -/
def ellipticTerm (a : Index X → Coefficient) : ℕ → C.H 1 (Fin 1)
  | 0 => f.surfaceClass jet (generator X d) hb 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective (a i))
  | k + 1 => f.surfaceClass jet 0 (zero_mem_window X) 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective (calibration X (k+1) (generator X d) a i))

/-- The class before integration, including both adjacent calibration orders. -/
def ellipticClass (a : Index X → Coefficient) : ℕ → C.H 1 (Fin 1)
  | 0 => ellipticTerm X d hb f jet Z a 0
  | n + 1 => ellipticTerm X d hb f jet Z a n * ψ.psi 1 _ stableArity 0 +
      ellipticTerm X d hb f jet Z a (n+1)

/-- The full bounded reduction at this generator gives the integral of
the two surviving terms, for arbitrary powers and flat insertions. -/
theorem integrate_elliptic (I : StableCurveIntegration C) (a : Index X → Coefficient) (n : ℕ) :
    I.integrate 1 _ stableArity (ellipticClass X d hb f jet Z ψ a n) =
      PacketDescendant.descendant f jet stableArity Z ψ I (calibration X) (by decide)
        (generator X d) hb (fun _ ↦ n) (fun _ ↦ a) := by
  have h₀ := zero_mem_window X (E := E)
  have hs := PrimitiveElliptic.tail_splittings (X := X) d
  match n with
  | 0 =>
    simp only [ellipticClass, ellipticTerm, PacketDescendant.descendant, Finset.univ_unique,
      Fin.default_eq_zero, Finset.toList_singleton, CurveClassCohFT.reduceWith,
      CurveClassCohFT.transferPower, dif_pos hb, PacketDescendant.ancestor, Pi.zero_def,
      PsiClasses.monomial_zero, mul_one]
  | 1 =>
    rw [← Pi.one_def (ι := Fin 1) (M := fun _ ↦ ℕ),
      PacketDescendant.primitive_one _ _ _ _ _ _ _ _ _ hb h₀ hs, ellipticClass, map_add]
    simp only [ellipticTerm, PacketDescendant.ancestor, PsiClasses.monomial, Fin.prod_univ_one,
      Pi.one_apply, Pi.zero_apply, pow_one, pow_zero, mul_one]
  | m + 2 =>
    rw [PacketDescendant.primitive_high _ _ _ _ _ _ _ _ hb h₀ hs, ellipticClass, map_add]
    simp only [ellipticTerm, PacketDescendant.ancestor, PsiClasses.monomial, Fin.prod_univ_one,
      pow_one, pow_zero, mul_one]

end AxiomaticGW.GKM.GeneratorProjection
