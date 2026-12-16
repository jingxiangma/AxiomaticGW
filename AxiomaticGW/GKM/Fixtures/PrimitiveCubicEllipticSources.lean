/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicAction
public import AxiomaticGW.GKM.Fixtures.EllipticPairProjector
import AxiomaticGW.Tautological.LegPsiRealization

/-! # The elliptic source moments of the marked primitive action

The two degree-zero projector classes identify the elliptic vertices of
the imported theory with the tangent Hodge theory. The ordered loop and
cotangent laws then compute both sides of the separating node. Only the
left component retains the original first cotangent power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticSources

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusOnePsi (stableArity)
open LoopSeparatingGysin (markedStable unmarkedStable)
open PrimitiveCubicAction (vertex)
open EllipticPairVolumes (moment)
open PrimitiveCubicSplit (single single_zero single_one single_excess pair_eq_single)

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    (F : CurveClassCohFT Coefficient (Index X → Coefficient) X.Curve X.effective C)
    (P : PsiClasses C) (I : StableCurveIntegration C)

/-- Geometric inputs for the elliptic components. The two comparisons are
at the level of classes on the source curves, before integration. -/
structure Geometry where
  /-- Forget a marking on the universal curve. -/
  forget : ForgetfulPushforward C I
  /-- Proper pushforward at a separating node. -/
  sep : SeparatingPushforward C I
  /-- Proper pushforward of an ordered loop. -/
  irr : NonseparatingPushforward C I
  /-- The cotangent, gluing and volume laws on the source curves. -/
  curves : EllipticPairVolumes.Geometry forget sep irr P
  /-- The Chern polynomial used in the surface tangent twist. -/
  chern : HodgeCohFT.HodgeChernPolynomial C
  /-- The first Hodge class is the cotangent on the one-marked elliptic curve. -/
  hodge : (chern.total 1 (Fin 1) stableArity).coeff 1 = P.psi 1 _ stableArity 0
  /-- At curve zero the two repeated inverse columns select the marked projector class. -/
  marked : ∀ i, vertex X F i markedStable =
    (SurfaceHodgeCohFT.theory X chern).omega 1 _ markedStable (fun _ ↦ Pi.single i 1)
  /-- The single inverse column selects the same projector on the unmarked side. -/
  unmarked : ∀ i, vertex X F i unmarkedStable =
    (SurfaceHodgeCohFT.theory X chern).omega 1 _ unmarkedStable (fun _ ↦ Pi.single i 1)

namespace Geometry

variable {X F P I} (G : Geometry X F P I)

-- The old power, when present, contributes exactly the extra dimension.
private theorem evaluate {A : Type} [Fintype A] [Nonempty A] (s : StableArity 1 A)
    (hc : Fintype.card A ≤ 2) (i : Index X) (k : ℕ) (hk : k ≤ 2)
    (d : A → ℕ) (hd : (∑ t, d t) + 1 = Fintype.card A + k) :
    I.integrate 1 _ s (P.monomial 1 _ s d *
      (SurfaceHodgeCohFT.theory X G.chern).omega 1 _ s (fun _ ↦ Pi.single i 1)) = single X i k := by
  have he := (accepted X).euler_ne_zero i
  rw [(accepted X).euler_eq] at he
  have h₀ := EllipticPairVolumes.integral G.forget G.sep G.irr P G.curves s d 0 (by omega)
  have h₁ := EllipticPairVolumes.integral G.forget G.sep G.irr P G.curves s d 1 (by omega)
  simp only [pow_zero, mul_one, pow_one, moment, show Fintype.card A ≠ 3 by omega,
    false_and, ↓reduceIte, add_zero, Nat.zero_le, le_refl, true_and,
    show (∑ t, d t) = Fintype.card A ↔ k = 1 by omega,
    show (∑ t, d t) + 1 = Fintype.card A ↔ k = 0 by omega] at h₀ h₁
  apply mul_left_cancel₀ he
  rw [← smul_eq_mul, ← map_smul, ← mul_smul_comm,
    EllipticPairProjector.numerator X G.curves G.chern G.hodge, mul_sub, mul_smul_comm,
    mul_smul_comm, mul_one, map_sub, map_smul, map_smul, h₀, h₁]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 by omega with rfl | rfl | rfl
  · rw [single_zero, EllipticClassicalDiagonal.diagonal]
    norm_num
    field_simp
  · rw [single_one]
    norm_num
  · rw [single_excess X i 2 le_rfl]
    norm_num

include G

/-- The old cotangent pairs the marked vertex with the native two-point source. -/
theorem left (i : Index X) (k : ℕ) (hk : k ≤ 2) :
    I.integrate 1 _ markedStable (P.psi 1 _ markedStable (some 0) *
      (P.psi 1 _ markedStable none ^ k * vertex X F i markedStable)) =
        PrimitiveCubicSplit.pair X i k := by
  rw [G.marked, pair_eq_single, ← mul_assoc, ← pow_one (P.psi 1 _ markedStable (some 0)),
    ← P.monomial_single, ← P.monomial_single, ← P.monomial_add]
  apply G.evaluate _ (by decide) i k hk
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
    Finset.mem_univ, if_true, Fintype.card_option, Fintype.card_fin]
  omega

/-- The unmarked vertex carries only the right node power. -/
theorem right (j : Index X) (k : ℕ) (hk : k ≤ 2) :
    I.integrate 1 _ unmarkedStable
      (P.psi 1 _ unmarkedStable none ^ k * vertex X F j unmarkedStable) =
      PrimitiveCubicSplit.single X j k := by
  rw [G.unmarked, ← P.monomial_single]
  apply G.evaluate _ (by decide) j k hk
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true, Fintype.card_option,
    Fintype.card_fin]
  omega

end Geometry

end AxiomaticGW.GKM.PrimitiveCubicEllipticSources
