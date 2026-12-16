/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.EllipticPairFrame
public import AxiomaticGW.GKM.PacketPrimitivePair
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Six classical moments for a two-marked elliptic packet

Integrate the ancestor tensor against each labelled cotangent monomial
of total degree at most two. Agreement on the ordered basis extends to
all attaching states by multilinearity. These six scalar tests suffice
for the descendant number without determining the classical class.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.EllipticPairHodge

open EquivariantCoefficients EllipticPairStabilization EllipticPairVolumes
open EquivariantCalibrationReplay (request)
open BlowupQuantumIdempotents (Index Direction)
open HodgeCohFT (HodgeChernPolynomial)
open PrimitiveEllipticAllPowers (column)
open SmallQuantumGeneratorComparison (generator)
open Matrix

variable (X : SurfaceTarget) {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (U : ForgetfulPushforward C I)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (H : HodgeChernPolynomial C) (L : Geometry U F N P)
    (d : Direction X) (j l : Index X) (a b : ℕ)
    {E n : ℕ}
    {g h unit : Index X → NovikovSeries X.effective Coefficient}
    {forward inverse eta : Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {R : ℕ → Matrix (Index X) (Index X) (NovikovSeries X.effective Coefficient)}
    {T : ℕ → Index X → NovikovSeries X.effective Coefficient}
    (frame : GiventalNovikovFrame.Certified X.effective E g forward inverse eta unit)
    (jet : GiventalNovikovJet.Certified X.effective E n g h R T)
    (Z : StrataRealization C 1 (Fin 2))
    (h0 : 0 ∈ X.effective.bounded E)

/-- The ordered basis determines a single integrated classical moment on
arbitrary states, including both calibrated families of attaching states. -/
theorem packet_zero_moment (r s : ℕ)
    (hb : ∀ i : Fin 2 → Index X,
      I.integrate 1 _ stable (packetClass X frame jet Z 0 h0 (fun t ↦ Pi.single (i t) 1) *
        P.monomial 1 _ stable ![r, s]) =
      I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun t ↦ (request X).restrictions.col (i t)) * P.monomial 1 _ stable ![r, s]))
    (u v : Index X → Coefficient) :
    PacketDescendant.ancestor frame jet stable Z P I 0 h0 ![r, s] ![u, v] =
    I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      ![(request X).restrictions *ᵥ u, (request X).restrictions *ᵥ v] *
      P.monomial 1 _ stable ![r, s]) := by
  have eq : PacketDescendant.ancestorTensor (P := forward) jet stable Z P I 0 h0 ![r, s] =
      ((SurfaceHodgeCohFT.theory X H).ancestor P I 1 _ stable ![r, s]).compLinearMap
        (fun _ ↦ (request X).restrictions.mulVecLin) := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Index X))
    intro i
    simp only [Pi.basisFun_apply, PacketDescendant.ancestorTensor_apply frame,
      MultilinearMap.compLinearMap_apply, mulVecLin_apply, mulVec_single_one]
    exact hb i
  have inputs : (fun t : Fin 2 ↦ (request X).restrictions *ᵥ (![u, v] t)) =
      ![(request X).restrictions *ᵥ u, (request X).restrictions *ᵥ v] := by
    funext t
    fin_cases t <;> rfl
  rw [← PacketDescendant.ancestorTensor_apply frame, eq, MultilinearMap.compLinearMap_apply,
    CohFT.ancestor_apply]
  simp only [mulVecLin_apply, inputs]

private theorem above (r s : ℕ) (h : 2 < r + s) :
    P.monomial 1 _ stable ![r, s] = 0 := by
  apply C.eq_zero_of_dimension_lt 1 (Fin 2) stable _ _ (P.monomial_degree 1 _ stable ![r, s])
  simpa only [Fin.sum_univ_two, cons_val_zero, cons_val_one,
    show StableArity.dimension 1 (Fin 2) = 2 by decide] using h

private theorem above_left {r : ℕ} (h : 2 < r) (s : ℕ) :
    P.monomial 1 _ stable ![r, s] = 0 := above P r s (by omega)

private theorem above_right {s : ℕ} (h : 2 < s) (r : ℕ) :
    P.monomial 1 _ stable ![r, s] = 0 := above P r s (by omega)

private theorem integrate_if_bounded (r s : ℕ) (A B : C.H 1 (Fin 2))
    (h : r + s ≤ 2 → I.integrate 1 _ stable (A * P.monomial 1 _ stable ![r, s]) =
      I.integrate 1 _ stable (B * P.monomial 1 _ stable ![r, s])) :
    I.integrate 1 _ stable (A * P.monomial 1 _ stable ![r, s]) =
      I.integrate 1 _ stable (B * P.monomial 1 _ stable ![r, s]) := by
  by_cases he : r + s ≤ 2
  · exact h he
  rw [above P r s (lt_of_not_ge he), mul_zero, mul_zero]

include L in
/-- The unaffected marking bounds the total power from below. At most six
classical tests are needed for each ordered basis pair. When both original
powers are positive the bare integral is never tested. -/
theorem packet_tested
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (hβ : generator X d ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hprimary : a + b ≤ 2 →
      I.integrate 1 _ stable (packetClass X frame jet Z (generator X d) hβ
        ![Pi.single j 1, Pi.single l 1] * P.monomial 1 _ stable ![a, b]) =
      I.integrate 1 _ stable (classValue X U F P H d j l 0 0 * P.monomial 1 _ stable ![a, b]))
    (hzero : 0 < a + b → ∀ i : Fin 2 → Index X, ∀ r s : ℕ, min a b ≤ r + s → r + s ≤ 2 →
      I.integrate 1 _ stable (packetClass X frame jet Z 0 h0 (fun t ↦ Pi.single (i t) 1) *
        P.monomial 1 _ stable ![r, s]) =
      I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun t ↦ (request X).restrictions.col (i t)) * P.monomial 1 _ stable ![r, s]))
    (hleft : ∀ k < a, a - 1 - k + b ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single j 1) = column X d k j)
    (hright : ∀ k < b, a + (b - 1 - k) ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single l 1) = column X d k l) :
    PacketDescendant.descendant frame jet stable Z P I cal hd (generator X d) hβ
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 _ stable (classValue X U F P H d j l a b) := by
  rw [PacketDescendant.primitive_pair frame jet stable Z P I cal hd _ hβ h0
    (PrimitiveElliptic.tail_splittings d), descendant X U F N P H L d j l a b,
    EllipticPairIteration.calibrated, map_add, map_add, map_sum, map_sum]
  have moment (hp : 0 < a + b) (r s : ℕ) (hm : min a b ≤ r + s) (hr : r + s ≤ 2) :=
    packet_zero_moment X P H frame jet Z h0 r s (fun i ↦ hzero hp i r s hm hr)
  congr 1
  · congr 1
    · exact integrate_if_bounded P a b _ _ hprimary
    · apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      apply integrate_if_bounded P (a - 1 - k) b
      intro h
      rw [hleft k hk h]
      exact (moment (by omega) _ _ (by omega) h _ _).trans (by rw [mulVec_single_one]; rfl)
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    apply integrate_if_bounded P a (b - 1 - k)
    intro h
    rw [hright k hk h]
    exact (moment (by omega) _ _ (by omega) h _ _).trans (by rw [mulVec_single_one]; rfl)

include L in
/-- A class-level primary comparison supplies every bounded primary test. -/
theorem packet_moments
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (hβ : generator X d ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (hprimary : a + b ≤ 2 →
      packetClass X frame jet Z (generator X d) hβ ![Pi.single j 1, Pi.single l 1] =
        classValue X U F P H d j l 0 0)
    (hzero : 0 < a + b → ∀ i : Fin 2 → Index X, ∀ r s : ℕ, min a b ≤ r + s → r + s ≤ 2 →
      I.integrate 1 _ stable (packetClass X frame jet Z 0 h0 (fun t ↦ Pi.single (i t) 1) *
        P.monomial 1 _ stable ![r, s]) =
      I.integrate 1 _ stable ((SurfaceHodgeCohFT.theory X H).omega 1 _ stable
        (fun t ↦ (request X).restrictions.col (i t)) * P.monomial 1 _ stable ![r, s]))
    (hleft : ∀ k < a, a - 1 - k + b ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single j 1) = column X d k j)
    (hright : ∀ k < b, a + (b - 1 - k) ≤ 2 →
      cal (k + 1) (generator X d) (Pi.single l 1) = column X d k l) :
    PacketDescendant.descendant frame jet stable Z P I cal hd (generator X d) hβ
      ![a, b] ![Pi.single j 1, Pi.single l 1] =
    I.integrate 1 _ stable (classValue X U F P H d j l a b) := by
  refine packet_tested X U F N P H L d j l a b frame jet Z h0 hd hβ cal ?_ hzero hleft hright
  intro h
  rw [hprimary h]

/-- A single primitive tail cannot lower both powers. This vanishing holds
for any packet and any calibration, independently of geometric comparison. -/
theorem packet_zero_of_large (I : StableCurveIntegration C)
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (hβ : generator X d ∈ X.effective.bounded E)
    (cal : ℕ → X.Curve → Module.End Coefficient (Index X → Coefficient))
    (u v : Index X → Coefficient) (ha : 2 < a) (hb : 2 < b) :
    PacketDescendant.descendant frame jet stable Z P I cal hd (generator X d) hβ
      ![a, b] ![u, v] = 0 := by
  have h0 : 0 ∈ X.effective.bounded E :=
    (X.effective.mem_bounded _ _).mpr (by rw [map_zero]; exact Nat.zero_le _)
  rw [PacketDescendant.primitive_pair frame jet stable Z P I cal hd _ hβ h0
    (PrimitiveElliptic.tail_splittings d)]
  simp only [PacketDescendant.ancestor, above_left P ha, above_right P hb, mul_zero,
    map_zero, Finset.sum_const_zero, add_zero]

include L in
/-- The same bound kills the entire stabilized fan before integration. -/
theorem classValue_zero_of_large (ha : 2 < a) (hb : 2 < b) :
    classValue X U F P H d j l a b = 0 := by
  rw [descendant X U F N P H L d j l a b, EllipticPairIteration.calibrated]
  simp only [above_left P ha, above_right P hb, mul_zero, Finset.sum_const_zero, add_zero]

end AxiomaticGW.GKM.EllipticPairHodge
