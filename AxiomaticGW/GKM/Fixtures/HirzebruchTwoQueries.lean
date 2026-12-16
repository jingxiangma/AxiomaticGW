/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigherFan
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketEllipticGW

/-! # Ordinary specialization of the one-marked exceptional double

The four powers supported by the three measured attaching operators use
the same four restriction columns as the original unpruned unit loci.
Only the complete integral is specialized.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EllipticCoverStabilization
open SmallQuantumGeneratorComparison (state)
open GenusOnePsi (stableArity)

/-- Both the power and the basis label use zero-based indices. -/
def doubleQuery (m j : Fin 4) : SurfaceQuery .hirzebruchOne :=
  ⟨1, ![2, 0], [⟨state .hirzebruchOne j, m.val⟩]⟩

/-- The only nonzero ordinary entries are the second cotangent of the
exceptional divisor and the third cotangent of the unit. -/
def ordinaryValue (m j : Fin 4) : ℚ :=
  if m = 2 ∧ j = 2 then -1/16 else if m = 3 ∧ j = 0 then -7/96 else 0

/-- The exceptional insertion at power three retains a linear character
that is lost on taking the ordinary limit. -/
def equivariantValue (m j : Fin 4) : Coefficient :=
  if m = 3 ∧ j = 2 then (x+y)/96 else (ordinaryValue m j : Coefficient)

theorem ordinary_query (m j : Fin 4) :
    SurfaceGenusOne.queryValue? (doubleQuery m j) = some (ordinaryValue m j) := by
  fin_cases m <;> fin_cases j <;> decide +kernel

theorem equivariant_specializes (m j : Fin 4) :
    Specializes (equivariantValue m j) (ordinaryValue m j) := by
  unfold equivariantValue
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    have e : (x+y)/96 = embed
        ((MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.C (1/96)) := by
      rw [map_mul, map_add, embed_X_zero, embed_X_one, embed_C]
      norm_num
      ring
    rw [show ordinaryValue 3 2 = 0 by decide +kernel]
    simpa only [atZero, map_add, map_mul, MvPolynomial.eval₂Hom_X', Pi.zero_apply,
      zero_add, zero_mul] using specializes_of_eq_polynomial _ e
  · simpa only [embed_C, atZero, MvPolynomial.eval₂Hom_C, RingHom.id_apply] using
      specializes_of_eq_polynomial (MvPolynomial.C (ordinaryValue m j)) rfl

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)
    {S : SeparatingPushforward C I} (G : EllipticPairVolumes.Geometry U S N ψ)
    (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

/-- Each entry inserts its power at the original marking using the same
sixteen fixed loci and the same ordered flat restrictions. -/
def doubleLoci (a : Fin 4 → Coefficient) : Fin 4 → C.H 1 (Fin 1) :=
  ![fromRows U N ψ lead ins a, firstFromRows U ψ lead ins a,
    higherFromRows U ψ lead ins a 0, higherFromRows U ψ lead ins a 1]

include G hm hi in
/-- Integrate the full stabilized class in the four basis columns.
None of the individual contributions need be regular at the origin. -/
theorem integral_value
    (vol : I.integrate 1 (Fin 1) stableArity (ψ.psi 1 (Fin 1) stableArity 0) = 1 / 24)
    (m j : Fin 4) :
    I.integrate 1 (Fin 1) stableArity (doubleLoci U N ψ lead ins (Pi.single j 1) m) =
      equivariantValue m j := by
  have L := G.laws
  let H := TwoFlagLaws.ofGeometry G
  -- Simplification with decision reduces the closed Fin indices and singletons.
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases m with rfl | rfl | rfl | rfl
  · change I.integrate 1 _ stableArity (fromRows U N ψ lead ins (Pi.single j 1)) = _
    rw [fromRows_eq U N ψ lead ins hm hi,
      fan_zero U N ψ G, map_zero]
    simp +decide [equivariantValue, ordinaryValue]
  · change I.integrate 1 _ stableArity (firstFromRows U ψ lead ins (Pi.single j 1)) = _
    rw [firstFromRows_eq U ψ L H lead ins hm hi, map_smul,
      I.integrate_of_degree_ne 1 _ stableArity 0 1 SetLike.GradedOne.one_mem (by decide), smul_zero]
    simp +decide [equivariantValue, ordinaryValue]
  · change I.integrate 1 _ stableArity (higherFromRows U ψ lead ins (Pi.single j 1) 0) = _
    rw [secondFromRows_eq U ψ L H lead ins hm hi,
      integrate_normal ψ vol]
    fin_cases j <;> simp +decide [equivariantValue, ordinaryValue]
    norm_num
  · change I.integrate 1 _ stableArity (higherFromRows U ψ lead ins (Pi.single j 1) 1) = _
    rw [thirdFromRows_eq U ψ L H lead ins hm hi,
      integrate_normal ψ vol]
    fin_cases j <;> simp +decide [equivariantValue, ordinaryValue] <;>
      norm_num
    ring

end AxiomaticGW.GKM.HirzebruchTwoWindow
