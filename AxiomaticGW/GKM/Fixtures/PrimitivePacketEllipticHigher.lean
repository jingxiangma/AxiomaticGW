/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticClass

/-! # Higher one-marked primitive descendants of the elliptic packet

At power `m + 2` the elliptic ancestor dimension leaves two adjacent rational
tail columns. Their main component is always the zero-curve graph, so the
class calculation also covers the fiber direction outside the first energy
window. Inside that window the same two terms compute the packet reduction.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM
open EquivariantCoefficients
open GenusOnePsi (stableArity)

namespace PacketDescendant
open CurveClassCohFT

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    {D : EffectiveCurveMonoid B} {E N : ℕ} {g h u : ι → NovikovSeries D Coefficient}
    {P Q eta : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    (F : GiventalNovikovFrame.Certified D E g P Q eta u)
    (J : GiventalNovikovJet.Certified D E N g h R T)
    {C : StableCurveCohomology Coefficient} (Z : StrataRealization C 1 (Fin 1))
    (psi : PsiClasses C) (I : StableCurveIntegration C)

/-- On the one-marked elliptic curve two transferred powers kill every
remaining term, regardless of the positive tail operator. -/
theorem primitive_high (cal : ℕ → B → Module.End Coefficient (ι → Coefficient))
    (hd : StableArity.dimension 1 (Fin 1) ≤ N) (b : B) (hb : b ∈ D.bounded E)
    (h0 : 0 ∈ D.bounded E) (hp : D.positiveTailSplittings b = {(0, b)})
    (m : ℕ) (a : ι → Coefficient) :
    descendant F J stableArity Z psi I cal hd b hb (fun _ ↦ m+2) (fun _ ↦ a) =
      ancestor F J stableArity Z psi I 0 h0 (fun _ ↦ 1) (fun _ ↦ cal (m+1) b a) +
        ancestor F J stableArity Z psi I 0 h0 (fun _ ↦ 0) (fun _ ↦ cal (m+2) b a) := by
  let A (c : B) (e : Fin 1 → ℕ) (v : Fin 1 → ι → Coefficient) :=
    if hc : c ∈ D.bounded E then ancestor F J stableArity Z psi I c hc e v else 0
  let run (k n : ℕ) := transferPower D cal 0 A k b (fun _ ↦ n) (fun _ ↦ a)
  have step (k n : ℕ) : run (k+1) n = run k (n+1) +
      ancestor F J stableArity Z psi I 0 h0 (fun _ ↦ n) (fun _ ↦ cal (k+1) b a) := by
    have upd {W : Type} (x y : W) : Function.update (fun _ : Fin 1 ↦ x) 0 y = fun _ ↦ y := by
      funext i
      rw [Subsingleton.elim i 0, Function.update_self]
    let tail (p : B × B) := A p.1 (fun _ ↦ n) (fun _ ↦ cal (k+1) p.2 a)
    have ht : (∑ p : ↥(D.positiveTailSplittings b), tail p.val) = tail (0, b) := by
      rw [Finset.sum_coe_sort, hp, Finset.sum_singleton]
    simp only [run, transferPower, upd]
    change _ + ∑ p : ↥(D.positiveTailSplittings b), tail p.val = _
    rw [ht]
    simp only [tail, A, dif_pos h0]
  have above (c : B) (hc : c ∈ D.bounded E) (n : ℕ) (hn : 1 < n) (v : ι → Coefficient) :
      ancestor F J stableArity Z psi I c hc (fun _ ↦ n) (fun _ ↦ v) = 0 := by
    have hz := C.eq_zero_of_dimension_lt 1 (Fin 1) stableArity n
      (psi.monomial 1 (Fin 1) stableArity (fun _ ↦ n))
      (by simpa only [Fin.sum_univ_one] using
        psi.monomial_degree 1 (Fin 1) stableArity (fun _ ↦ n)) hn
    rw [ancestor, hz, mul_zero, map_zero]
  have vanish (k n : ℕ) (hn : 1 < n) : run k n = 0 := by
    induction k generalizing n with
    | zero => simp only [run, transferPower, A, dif_pos hb, above b hb n hn]
    | succ k ih => rw [step, ih _ (Nat.lt_succ_of_lt hn), above 0 h0 n hn, add_zero]
  simp only [descendant, Finset.univ_unique, Fin.default_eq_zero, Finset.toList_singleton,
    reduceWith]
  change run (m+2) 0 = _
  rw [step, step, vanish m 2 (by decide), zero_add]

end PacketDescendant

namespace PrimitiveNovikovWindow
open EquivariantCalibrationReplay Matrix
open BlowupQuantumIdempotents (Index Direction)
open PrimitiveEllipticAllPowers (column value)

variable (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (P : PsiClasses C)
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : EllipticRealization Z P F N)

/-- The class for power `m + 2`. The cotangent belongs to the first, lower
column. Both columns are raised in the original surface basis before insertion. -/
def ellipticHigherClass : C.H 1 (Fin 1) :=
  (frame X).surfaceClass (certified X) 0
      (by rw [bounded_frame]; exact Finset.mem_insert_self ..) 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective (column X d m j i)) *
      P.psi 1 (Fin 1) stableArity 0 +
    (frame X).surfaceClass (certified X) 0
      (by rw [bounded_frame]; exact Finset.mem_insert_self ..) 1 Z
      (fun _ i ↦ NovikovSeries.C X.effective (column X d (m+1) j i))

include H in
/-- The fundamental coefficient is the trace of the higher column. The
cotangent coefficient combines the lower trace with the higher Hodge term. -/
theorem ellipticHigherClass_eq :
    ellipticHigherClass X d m j Z P = EllipticCoverStabilization.normal P
      (∑ i, ((request X).restrictions *ᵥ column X d (m+1) j) i)
      (24 * value X d m j) := by
  obtain ⟨hk, hp⟩ := H.divisors
  have hz : P.psi 1 (Fin 1) stableArity 0 * P.psi 1 (Fin 1) stableArity 0 = 0 :=
    C.eq_zero_of_dimension_lt 1 _ stableArity 2 _
      (SetLike.mul_mem_graded (P.psi_degree _ _ _ _) (P.psi_degree _ _ _ _)) (by decide)
  simp only [ellipticHigherClass, EllipticPacketClassical.surfaceClass_zero_eq_classValue X F N P
    _ Z H.fundamental H.kappa H.cotangent H.loop, NovikovSeries.coeff_C_zero,
    EllipticClassicalDiagonal.classValue_diagonal X F N P _ _ hk hp]
  rw [sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hz, smul_zero, sub_zero,
    sub_eq_add_neg, add_left_comm, ← neg_smul, ← add_smul, EllipticCoverStabilization.normal,
    value, EllipticClassicalReplay.primary, EllipticClassicalReplay.cotangent]
  congr 2
  ring

include H in
/-- The ordered elliptic loop fixes the volume of the single cotangent. -/
theorem EllipticRealization.integrate_psi :
    I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0) = 1 / 24 :=
  EllipticCoverStabilization.cotangent_volume P N H.divisors.2 H.volume

include H in
/-- Integrating the graph class recovers the two-column formula at arbitrary power. -/
theorem integrate_ellipticHigherClass :
    I.integrate 1 (Fin 1) stableArity (ellipticHigherClass X d m j Z P) = value X d m j := by
  rw [ellipticHigherClass_eq X d m j Z P F N H,
    EllipticCoverStabilization.integrate_normal P H.integrate_psi]
  ring

/-- For every primitive class in the first energy window, the same class
integrates to the actual packet descendant with its calibrated tail action. -/
theorem integrate_ellipticHigherClass_packet (d : Fin (count X)) (m : ℕ) (j : Index X)
    (hb : curve X d ∈ X.effective.bounded (bound X)) (Z : StrataRealization C 1 (Fin 1))
    (P : PsiClasses C) (I : StableCurveIntegration C) :
    I.integrate 1 (Fin 1) stableArity (ellipticHigherClass X (direction X d) m j Z P) =
      PacketDescendant.descendant (frame X) (certified X) stableArity Z P I
        (PrimitivePacketTails.calibration X) (by decide) (curve X d) hb (fun _ ↦ m+2)
        (fun _ ↦ Pi.single j 1) := by
  have h0 : 0 ∈ X.effective.bounded (bound X) := by
    rw [bounded_frame]
    exact Finset.mem_insert_self ..
  rw [PacketDescendant.primitive_high _ _ _ _ _ _ _ _ hb h0
      (PrimitiveElliptic.tail_splittings (direction X d)),
    ellipticHigherClass, map_add, PrimitivePacketTails.calibration_column,
    PrimitivePacketTails.calibration_column X (m+1)]
  simp only [PacketDescendant.ancestor, PsiClasses.monomial, Fin.prod_univ_one,
    pow_one, pow_zero, mul_one]

end PrimitiveNovikovWindow
end AxiomaticGW.GKM
