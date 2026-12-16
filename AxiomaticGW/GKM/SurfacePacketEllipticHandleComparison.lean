/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticHandleComparison
public import AxiomaticGW.GKM.SurfacePacketNodalComparison

/-! # The remaining handle comparison for a finite elliptic GKM packet

Each smooth graph and the bare irreducible divisor agree before testing against
any insertion. The remaining terms keep their full moving Novikov coefficient. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open GiventalBoundaryType GiventalRefinementPacket GiventalRefinementHandleRealization
open GiventalNodeFactorization GiventalEllipticSelfPullback GiventalDivisorStrata
open PsiBoundaryExpansion

variable {Λ K ι : Type*} [AddCancelCommMonoid Λ] [DecidableEq Λ] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid Λ} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : Λ) (hb : β ∈ D.bounded E) {S : Type} [Fintype S]
    {C : StableCurveCohomology K} {I : StableCurveIntegration C}

open Classical in
/-- At every order and stable elliptic arity the full class discrepancy is supported
on the remaining nodal inputs. This uses no nondegeneracy of the intersection pairing. -/
theorem surface_elliptic_handle_remaining (U : ForgetfulPushforward C I) (ψ : PsiClasses C)
    {F : SeparatingPushforward C I} {N : NonseparatingPushforward C I}
    (Sq : ForgetfulSquareCompatibility U F) (Kψ : PsiForgetFormula ψ) (hK : TailCompatible Kψ F N)
    (H : TailForgetCompatible C) (G : GluingForgetfulCompatibility F N)
    (Z : ∀ l V, [Fintype V] → StrataRealization C l V)
    (hc : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).CorollaForgetfulCompatible (Z l (Option V)) U s)
    (hp : ∀ l (V : Type) [Fintype V] (s : StableArity l V), (Z l V).LegPsiCompatible ψ s)
    (h₁ : ∀ l (V : Type) [Fintype V] (s : StableArity l V),
      (Z l V).map (StrataModule.basis (TautologicalStratum.fundamental l V s)) = 1)
    (s : StableArity 1 S) (hz : (Z 0 (Option (Option S))).NonseparatingCompatible (Z 1 S) N s)
    (k : ℕ) (e : Old k ≃ S) (hsep : ∀ i, (labelled k e i).expression.Compatible Z F N)
    (a : S → ι → NovikovSeries D K) :
    let B := OrderedBoundary.handle s
    let L := realize (Z 0 (Option (Option S)))
    let d := StableArity.dimension 0 (Option (Option S))
    let xs := (frame.surfaceBoundaryInputs c β hb 1 d a).filter (fun x ↦ 0 < x.edgeCount)
    let loopInput := (loop (StableArity.double_option_iff.mpr s)).stratum
    C.nonseparating 0 S s (frame.surfaceClass c β hb 1 (Z 1 S) a) -
      L (frame.surfaceBoundaryCurve c β hb 1 a B) =
      ∑ x ∈ xs.erase loopInput, frame.surfaceTermWeight c β hb x a •
        (C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) -
          L (extend K (rawBasis x B))) := by
  dsimp only
  rw [frame.surface_handle_discrepancy]
  let f (x : TautologicalStratum 1 S) := frame.surfaceTermWeight c β hb x a •
    (C.nonseparating 0 S s ((Z 1 S).map (StrataModule.basis x)) -
      realize (Z 0 _) (extend K (rawBasis x (OrderedBoundary.handle s))))
  have smooth (κ : ℕ+ →₀ ℕ) (d : S → ℕ) : f (TautologicalStratum.oneVertex 1 S s κ d) = 0 := by
    dsimp only [f]
    rw [GiventalCorollaHandleRealization.elliptic_pullback_eq_realize U ψ N Sq Kψ hK H
      (Z 0) (hc 0) (hp 0) (h₁ 0) (Z 1) (hc 1) (hp 1) (h₁ 1) rfl s κ d, sub_self, smul_zero]
  have loopZero : f (loop (StableArity.double_option_iff.mpr s)).stratum = 0 := by
    dsimp only [f]
    rw [GiventalEllipticHandleComparison.realize_raw_loop s G ψ Kψ hK Z (hp 0 _ _) (h₁ 0 _ _)
      k e hsep,
      GiventalNonseparatingDivisors.elliptic_loop_stratum G s _ _ (h₁ 0 _ _) hz,
      GiventalNonseparatingDivisors.elliptic_irreducible G, sub_self, smul_zero]
  exact (sum_nodal s _ f smooth).trans (Finset.sum_erase _ loopZero).symm

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
