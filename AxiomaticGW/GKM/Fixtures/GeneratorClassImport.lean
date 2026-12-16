/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorCalibrationTails
public import AxiomaticGW.GKM.Fixtures.GeneratorProjection
public import AxiomaticGW.GKM.PacketClassImport

/-! # Descendant reduction from a curve-class CohFT at one Mori generator

The two relevant primary tensors are compared before integration, in the
surface basis. Rational tails can only use the entire generator, even when
other positive classes occur at the same or lower energy. The comparison
uses no grading or virtual dimension law.
-/

public section
namespace AxiomaticGW.GKM.GeneratorProjection

open EquivariantCoefficients
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Index Direction)

variable (X : SurfaceTarget) (d : Direction X)

/-- An imported class family in the flat basis gives the packet descendant
if its two primary tensors match at this arity and its positive tail operators
match through the maximum requested power. No comparison at other curves is needed. -/
theorem reduce_eq {E n : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    {g h u : Index X → NovikovSeries X.effective Coefficient}
    {P Q η : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (f : GiventalNovikovFrame.Certified X.effective E g P Q η u)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    {C : StableCurveCohomology Coefficient} {genus : ℕ}
    {S : Type} [Fintype S] [DecidableEq S] (hs : StableArity genus S)
    (Z : StrataRealization C genus S) (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (hN : StableArity.dimension genus S ≤ n)
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hzero : F.omega genus S hs 0 = f.flatTensor jet 0 (zero_mem_window X) genus Z)
    (hgen : F.omega genus S hs (generator X d) = f.flatTensor jet (generator X d) hb genus Z)
    (m : ℕ) (hc : ∀ k, 0 < k → k ≤ m → cal k (generator X d) = calibration X k (generator X d))
    (powers : S → ℕ) (a : S → Index X → Coefficient) (hd : ∀ s, powers s ≤ m) :
    CurveClassCohFT.reduce X.effective F cal ψ I genus hs Finset.univ.toList
        (generator X d) powers 0 a =
      PacketDescendant.descendant f jet hs Z ψ I (calibration X) hN
        (generator X d) hb powers a := by
  have support (q : ↥(X.effective.splittings (generator X d))) :
      q.val.1 = 0 ∨ q.val.1 = generator X d := by
    obtain ⟨q, mem⟩ := q
    rw [← X.splittings_eq, OrdinarySmallQuantumGenerators.ordered_splittings,
      Finset.mem_insert, Finset.mem_singleton] at mem
    exact mem.imp (fun h ↦ congrArg Prod.fst h) (fun h ↦ congrArg Prod.fst h)
  refine PacketDescendant.reduce_eq f jet hs Z ψ I hN F cal (calibration X)
    (generator X d) hb ?_ m ?_ powers a hd
  · intro q
    rcases support q with h | h
    · simpa only [h] using hzero
    · simpa only [h] using hgen
  · intro k hp hk q hn
    rw [(support q).resolve_left hn]
    exact hc k hp hk

end AxiomaticGW.GKM.GeneratorProjection
