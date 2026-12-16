/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHigher
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoImport
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoQueries

/-! # Class and integral comparison at the exceptional double

All four powers use the same input packet, native inventory and ordinary
basis. The comparison with a supplied CohFT tests the primary tensors on
the effective summands and the positive operators through the chosen power.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GenusOnePsi (stableArity)
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)
    {S : SeparatingPushforward C I} (G : EllipticPairVolumes.Geometry U S N ψ)
    (trace : ∀ j, doubleTrace P j = 0) (top : ∀ j, doublePsi P R j = 0)
    (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

/-- Transfer the original power in the packet before integrating. Index
three is the last power for which both positive curves have measured tails. -/
def doublePacket (a : Fin 4 → Coefficient) : Fin 4 → C.H 1 (Fin 1) :=
  ![f.flatTensor jet β double_mem 1 Z (fun _ ↦ a), firstClass f jet Z ψ a,
    higherClass f jet Z ψ a 0, higherClass f jet Z ψ a 1]

private theorem powers (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide +kernel

/-- The class uses precisely the powers and splitting convention of the
bounded packet recursion. This step does not depend on a localization formula. -/
theorem integrate_double (I : StableCurveIntegration C) (a : Fin 4 → Coefficient) (m : Fin 4) :
    I.integrate 1 (Fin 1) stableArity (doublePacket f jet Z ψ a m) =
      PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
        β double_mem (fun _ ↦ m.val) (fun _ ↦ a) := by
  rcases powers m with rfl | rfl | rfl | rfl
  · change I.integrate 1 _ stableArity (f.flatTensor jet β double_mem 1 Z (fun _ ↦ a)) =
      PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
        β double_mem 0 (fun _ ↦ a)
    simp only [PacketDescendant.descendant, Finset.univ_unique, Fin.default_eq_zero,
      Finset.toList_singleton, CurveClassCohFT.reduceWith, CurveClassCohFT.transferPower,
      dif_pos double_mem, PacketDescendant.ancestor, Pi.zero_def, PsiClasses.monomial_zero, mul_one,
      GiventalNovikovFrame.Certified.flatTensor_apply]
  · exact integrate_first f jet Z ψ I a
  · exact integrate_higher f jet Z ψ I a 0
  · exact integrate_higher f jet Z ψ I a 1

include native J G trace top hm hi

/-- Comparison of the full classes for arbitrary flat input, including
the fundamental terms missed by integration. -/
theorem double_comparison (a : Fin 4 → Coefficient) (m : Fin 4) :
    doublePacket f jet Z ψ a m = doubleLoci U N ψ lead ins a m := by
  let H := TwoFlagLaws.ofGeometry G
  rcases powers m with rfl | rfl | rfl | rfl
  · exact (double_agreement U N ψ G f jet Z J trace top a).trans
      (fromRows_eq U N ψ lead ins hm hi a).symm
  · exact (first_class f jet native Z ψ U N J trace a).trans
      (firstFromRows_eq U ψ G.laws H lead ins hm hi a).symm
  · exact (second_class f jet native Z ψ U N J a).trans
      (secondFromRows_eq U ψ G.laws H lead ins hm hi a).symm
  · exact (third_class f jet native Z ψ U N J a).trans
      (thirdFromRows_eq U ψ G.laws H lead ins hm hi a).symm

/-- Pair each exact packet result with the ordinary query at the same full
curve, labelled state and power. -/
theorem double_result (m j : Fin 4) :
    let result := PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
      β double_mem (fun _ ↦ m.val) (fun _ ↦ Pi.single j 1)
    result = equivariantValue m j ∧ Specializes result (ordinaryValue m j) ∧
      SurfaceGenusOne.queryValue? (doubleQuery m j) = some (ordinaryValue m j) := by
  dsimp only
  rw [← integrate_double f jet Z ψ I _ m,
    double_comparison f jet native Z ψ U N J G trace top lead ins hm hi,
    integral_value U N ψ G lead ins hm hi J.integrate_psi]
  exact ⟨rfl, equivariant_specializes m j, ordinary_query m j⟩

/-- On the entire splitting support the three imported primary tensors
coincide with the flat packet on all basis insertions. -/
theorem imported_double_primary (B : FixedPointClassInput (accepted X) D₁ C)
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity ![1, 0]
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity β
      (fun _ ↦ (request X).restrictions.col j) = fromRows U N ψ lead ins (Pi.single j 1))
    (b : SurfaceTarget.Curve X) (hb : b = 0 ∨ b = ![1, 0] ∨ b = β)
    (mem : b ∈ (D₁).bounded 2) (i : Fin 1 → Fin 4) :
    B.family.omega 1 _ stableArity b (fun j ↦ (request X).restrictions.col (i j)) =
      f.flatTensor jet b mem 1 Z (fun j ↦ Pi.single (i j) 1) := by
  have e : i = fun _ ↦ i 0 := funext fun k ↦ congrArg i (Subsingleton.elim k 0)
  rw [e]
  rcases hb with rfl | rfl | rfl
  · have h : generator X 0 ∈ (D₁).bounded 2 := by
      rw [show generator X 0 = ![1, 0] by decide +kernel]
      exact exceptional_mem
    rw [classical, f.flatTensor_apply,
      GeneratorProjection.elliptic_zero X 0 h f jet native Z ψ U N J,
      Matrix.mulVec_single_one]
  · exact (primitive (i 0)).trans (exceptional_primary f jet native Z ψ U N J _).symm
  · exact (localization (i 0)).trans
      (double_comparison f jet native Z ψ U N J G trace top lead ins hm hi _ 0).symm

include f jet in
/-- The geometric family is tested on the actual classical diagonal,
the exceptional coefficient and the full inventory. Only the paired
operators through the requested power enter the tail comparison. -/
theorem imported_double (B : FixedPointClassInput (accepted X) D₁ C)
    (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity ![1, 0]
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity β
      (fun _ ↦ (request X).restrictions.col j) = fromRows U N ψ lead ins (Pi.single j 1))
    (m : Fin 4)
    (exceptional : ∀ k : Fin 3, k.val < m.val → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) ![1, 0] (Pi.single j 1)) =
        paired X k 0 i j)
    (twice : ∀ k : Fin 3, k.val < m.val → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) β (Pi.single j 1)) =
        doublePaired k i j)
    (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D₁ B.inBasis cal ψ I 1 stableArity Finset.univ.toList β
      (fun _ ↦ m.val) 0 (fun _ ↦ a) =
      I.integrate 1 _ stableArity (doubleLoci U N ψ lead ins a m) := by
  rw [← double_comparison f jet native Z ψ U N J G trace top lead ins hm hi, integrate_double]
  refine reduce_double f jet B stableArity Z ψ I (by decide) cal ?_ m.val (by omega)
    exceptional twice _ _ (fun _ ↦ le_rfl)
  exact imported_double_primary f jet native Z ψ U N J G trace top lead ins hm hi B
    classical primitive localization

end AxiomaticGW.GKM.HirzebruchTwoWindow
