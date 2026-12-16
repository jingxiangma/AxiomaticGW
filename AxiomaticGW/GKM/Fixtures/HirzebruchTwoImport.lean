/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTails
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow
public import AxiomaticGW.GKM.PacketClassImport

/-! # Imported descendants at twice the exceptional class

Only the two positive summands at this class require measured tail
operators. The primary comparisons remain class-valued. The argument
works for any stable request covered by the jet and the three Taylor rows.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)}
    {R : ℕ → Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)}
    {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S] [DecidableEq S]
    {n genus : ℕ}

/-- Projection to either a classical, exceptional or twice exceptional
main component exhausts the effective splittings. -/
theorem double_support (q : ↥((D₁).splittings ![2, 0])) :
    q.val.1 = 0 ∨ q.val.1 = ![1, 0] ∨ q.val.1 = ![2, 0] := by
  obtain ⟨q, mem⟩ := q
  rw [double_splittings, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Compare a reduction of the imported family with the submitted packet
using the three primary tensors and the native lowered tables up to the
greatest requested power. The ruling does not occur. -/
theorem reduce_double
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 n g h R T)
    (F : FixedPointClassInput (accepted X) D₁ C)
    (s : StableArity genus S) (Z : StrataRealization C genus S)
    (ψ : PsiClasses C) (I : StableCurveIntegration C) (hd : StableArity.dimension genus S ≤ n)
    (cal : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (primary : ∀ b, b = 0 ∨ b = ![1, 0] ∨ b = ![2, 0] → ∀ hb : b ∈ (D₁).bounded 2,
      ∀ i : S → Fin 4, F.family.omega genus S s b (fun j ↦ (request X).restrictions.col (i j)) =
        f.flatTensor jet b hb genus Z (fun j ↦ Pi.single (i j) 1))
    (m : ℕ) (hm : m ≤ 3)
    (exceptional : ∀ k : Fin 3, k.val < m → ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) ![1, 0] (Pi.single j 1)) =
        paired X k 0 i j)
    (twice : ∀ k : Fin 3, k.val < m → ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) ![2, 0] (Pi.single j 1)) =
        doublePaired k i j)
    (powers : S → ℕ) (a : S → Fin 4 → Coefficient) (hp : ∀ j, powers j ≤ m) :
    CurveClassCohFT.reduce D₁ F.inBasis cal ψ I genus s Finset.univ.toList ![2, 0] powers 0 a =
      PacketDescendant.descendant f jet s Z ψ I calibration hd ![2, 0] double_mem powers a := by
  refine F.reduce_eq_packet f jet s Z ψ I hd cal calibration _ double_mem
    (fun q ↦ primary _ (double_support q) _) m ?_ powers a hp
  intro k hk q hn i j
  let t : Fin 3 := ⟨k, hk.trans_le hm⟩
  rcases (double_support q).resolve_left hn with h | h
  · rw [h, exceptional t hk i j, ← show generator X 0 = ![1, 0] by decide +kernel,
      calibration_generator, GeneratorProjection.calibration_lower,
      PrimitiveEllipticAllPowers.toric_native X 0 t]
  · rw [h, twice t hk i j, calibration_double_lower F t]

end AxiomaticGW.GKM.HirzebruchTwoWindow
