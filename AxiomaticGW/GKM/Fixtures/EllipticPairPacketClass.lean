/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.PacketPrimitivePair

/-! # Two-marked elliptic descendants before integration

At primitive degree only one marking can support a positive-degree tail.
The residual powers live on the same stable curve as the primary packet.
The classical comparison on ordered basis pairs extends to the attaching
states by multilinearity.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open HodgeCohFT (HodgeChernPolynomial)
open PrimitiveEllipticAllPowers (column)
open SmallQuantumGeneratorComparison (generator)
open EllipticPairIteration (calibrated)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {E n : ℕ}
    {g h unit : Index X → NovikovSeries X.effective Coefficient}
    {forward inverse eta : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}

section Packet

variable (frame : GiventalNovikovFrame.Certified X.effective E g forward inverse eta unit)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (Z : StrataRealization C 1 (Fin 2)) (P : PsiClasses C) (I : StableCurveIntegration C)

/-- The primitive two-marked expansion in cohomology. Its three terms are
the unaltered ancestor and the two sums with a single calibrated tail.
The jet must cover the dimension of the target stable-curve space. -/
def packetDescendantClass (h0 : 0 ∈ X.effective.bounded E)
    (_hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (a b : ℕ) (u v : Index X → Coefficient) : C.H 1 (Fin 2) :=
  calibrated P (packetClass X frame jet Z β hb ![u, v])
    (fun k ↦ packetClass X frame jet Z 0 h0 ![cal (k + 1) β u, v])
    (fun k ↦ packetClass X frame jet Z 0 h0 ![u, cal (k + 1) β v]) a b

/-- On a curve admitting only the whole positive tail, integration recovers
the existing finite descendant evaluator for arbitrary input states. -/
theorem integrate_packetDescendantClass (h0 : 0 ∈ X.effective.bounded E)
    (hd : StableArity.dimension 1 (Fin 2) ≤ n) (β : X.Curve) (hb : β ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hp : X.effective.positiveTailSplittings β = {(0, β)})
    (a b : ℕ) (u v : Index X → Coefficient) :
    I.integrate 1 _ stable (packetDescendantClass X frame jet Z P h0 hd β hb cal a b u v) =
      PacketDescendant.descendant frame jet stable Z P I cal hd β hb ![a, b] ![u, v] := by
  rw [PacketDescendant.primitive_pair frame jet stable Z P I cal hd β hb h0 hp,
    packetDescendantClass, calibrated, map_add, map_add, map_sum, map_sum]
  rfl

end Packet

variable {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (d : Direction X) (j l : Index X) (a b : ℕ)
    (frame : GiventalNovikovFrame.Certified X.effective E g forward inverse eta unit)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (Z : StrataRealization C 1 (Fin 2))
    (h0 : 0 ∈ X.effective.bounded E)

private theorem multiply_if_bounded (r s : ℕ) (A B : C.H 1 (Fin 2)) (h : r + s ≤ 2 → A = B) :
    A * P.monomial 1 _ stable ![r, s] = B * P.monomial 1 _ stable ![r, s] := by
  by_cases hr : r + s ≤ 2
  · rw [h hr]
  have hz := C.eq_zero_of_dimension_lt 1 _ stable _ _ (P.monomial_degree 1 _ stable ![r, s])
    (by simpa only [Fin.sum_univ_two, cons_val_zero, cons_val_one,
      show StableArity.dimension 1 (Fin 2) = 2 by decide] using lt_of_not_ge hr)
  rw [hz, mul_zero, mul_zero]

include L in
/-- The packet agrees with the stabilized Hodge fan as a class, at every
pair of descendant powers. Only calibration columns whose remaining powers
fit the dimension enter the comparison. -/
theorem packet_class
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (hβ : generator X d ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hprimary : a + b ≤ 2 →
      packetClass X frame jet Z (generator X d) hβ ![Pi.single j 1, Pi.single l 1] =
        classValue X U F P H d j l 0 0)
    (hzero : 0 < a + b → ∀ i : Fin 2 → Index X,
      packetClass X frame jet Z 0 h0 (fun s ↦ Pi.single (i s) 1) =
      (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun s ↦ (request X).restrictions.col (i s)))
    (hleft : ∀ k < a, a - 1 - k + b ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single j 1) = column X d k j)
    (hright : ∀ k < b, a + (b - 1 - k) ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single l 1) = column X d k l) :
    packetDescendantClass X frame jet Z P h0 hd (generator X d) hβ cal a b
      (Pi.single j 1) (Pi.single l 1) = classValue X U F P H d j l a b := by
  rw [packetDescendantClass, descendant X U F N P H L d j l a b, calibrated, calibrated]
  congr 1
  · congr 1
    · exact multiply_if_bounded P a b _ _ hprimary
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      apply multiply_if_bounded P (a - 1 - k) b
      intro ht
      rw [hleft k hk ht, packet_zero X H frame jet Z h0 (hzero (by omega)),
        mulVec_single_one, firstTail]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    apply multiply_if_bounded P a (b - 1 - k)
    intro ht
    rw [hright k hk ht, packet_zero X H frame jet Z h0 (hzero (by omega)),
      mulVec_single_one, secondTail]

end AxiomaticGW.GKM.EllipticPairHodge
