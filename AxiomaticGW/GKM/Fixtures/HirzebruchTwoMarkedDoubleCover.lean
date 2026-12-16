/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoci
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicCovers
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicOriented

/-! # The connected degree-two cover of the exceptional wall

Slots 0, 1 and 7 have a single moving component. Its flag character is
half the wall character. The full obstruction factor includes the midpoint
normal character, and the deck involution acts in all three slots.
The remaining chains and cycles belong to the two-simple-cover sector.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedDoubleCover

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request)
open HirzebruchTwoWindow (wallWeight transverse pointEuler pointEuler_near
  vertexConstant constantSource graphConstant wallFactor)
open HirzebruchTwoMarkedLoci (stabilized normalized)
open HirzebruchTwoMarkedSupport (incidence symmetry_eq symmetry)
open HirzebruchTwoMarkedSum (image)
open HirzebruchTwoMarkedFlags (pole pole_eq)
open GenusTwoLocalizationClass (stable)
open LoopSeparatingGysin (markedStable unmarkedStable separatingPush separatingTransport)
open PrimitiveCubicAction (vertex insertion)
open StableBridgeLocalization (bridge flag)
open Matrix
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "e" => StateSpaceCertificate.Request.euler (request X)
local notation "s₁" => stable 1
local notation "s₂" => StableArity.option (stable 1)
local notation "M" => (wallFactor 2 / 2)

/-- The elliptic component bearing the mark, or the genus-two component. -/
def near (r : Bool) : Fin 4 := if r then 3 else 1

/-- The opposite endpoint in the native frame. -/
def far (r : Bool) : Fin 4 := if r then 1 else 3

/-- The outgoing character on a two-sheeted cover. -/
def halfWeight (r : Bool) : Coefficientˣ :=
  Units.mk0 ((wallWeight r : Coefficient) / 2) (div_ne_zero (wallWeight r).ne_zero two_ne_zero)

private theorem point (i : Fin 4) : pointEuler i.val = e i := by
  rw [pointEuler, dif_pos i.isLt, SurfaceReplay.OneBlowup.accepted.euler_eq]
  rfl

private theorem near_eq (r : Bool) : e (near r) = (wallWeight r : Coefficient) * transverse r := by
  rw [← point, ← pointEuler_near]
  cases r <;> rfl

private theorem ne (i : Fin 4) : e i ≠ 0 := by
  have h := SurfaceReplay.OneBlowup.accepted.euler_ne_zero i
  rw [SurfaceReplay.OneBlowup.accepted.euler_eq] at h
  exact h

/-- The two unstable tips and the stable elliptic split have different
powers of the smoothing character before restoring the flag series. -/
theorem constants (r : Bool) :
    let p := near r
    let q := far r
    let z := (halfWeight r : Coefficient)
    graphConstant r (incidence r 0) = -M * e p ^ 2 ∧
    graphConstant r (incidence r 1) = M * e p ^ 2 / z ∧
    graphConstant r (incidence r 7) = M * e p * e q / (z * -z) := by
  dsimp only
  simp only [graphConstant, symmetry_eq]
  have h₁ : pointEuler 1 = e 1 := point 1
  have h₃ : pointEuler 3 = e 3 := point 3
  have h := (wallWeight r).ne_zero
  cases r <;>
    simp +decide only [incidence, ↓reduceIte, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.zipIdx_cons, List.zipIdx, zero_add, vertexConstant, h₁, h₃,
      Fin.isValue, Bool.decide_or, decide_true, decide_false, Bool.or_false, Bool.or_true,
      List.filter_cons_of_pos, List.filter_nil, List.length_cons, List.length_nil, pow_one,
      constantSource, Nat.cast_ofNat, Nat.add_one_sub_one, symmetry, near, far, neg_mul, one_div,
      halfWeight, Units.val_mk0, tsub_self, pow_zero, inv_div, mul_neg] <;>
    refine ⟨?_, ?_, ?_⟩
  all_goals field_simp [ne 1, ne 3]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (P : PsiClasses C)
    (S : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C)
    (r : Bool) (a : Fin 4 → Coefficient)

local notation "V" => vertex X F
local notation "Z" => halfWeight r
local notation "R" => SurfaceFrames.OneBlowup.request.restrictions
local notation "A" => (R *ᵥ a)
local notation "p" => near r
local notation "q" => far r
local notation "π" => U.push 2 _ s₁

/-- The three terms in one orientation with a single moving double cover.
The vector `a` is in the original flat surface basis. -/
def contribution : C.H 2 (Fin 1) :=
  ∑ i ∈ ({0, 1, 7} : Finset (Fin 15)), (graphConstant r (incidence r i) *
    ∑ j, R (image r i) j * a j) • stabilized U P S N F r i

variable (hp : vertex X F (near r) s₂ = C.forget 2 (Fin 1) s₁ (vertex X F (near r) s₁))

include hp in
private theorem forgotten :
    (graphConstant r (incidence r 0) * A p) • stabilized U P S N F r 0 =
    M • e p • A p • UnstableTailLocalization.unmarked P U s₁ Z (V p s₂) := by
  change _ • (normalized F r * π (pole P s₂ none Z)) = _
  rw [(constants r).1, normalized, ← near_eq, pole_eq, map_smul,
    UnstableTailLocalization.unmarked, hp, U.projection_formula, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul]
  congr 1
  field_simp [ne p]

private theorem carried :
    (graphConstant r (incidence r 1) * A q) • stabilized U P S N F r 1 =
    M • e p • A q • (V p s₁ * flag P s₁ 0 Z) := by
  change _ • (normalized F r * pole P s₁ 0 Z) = _
  rw [(constants r).2.1, normalized, ← near_eq, pole_eq, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul]
  congr 1
  field_simp [ne p, (Z).ne_zero]

private theorem elliptic :
    (graphConstant r (incidence r 7) * A p) • stabilized U P S N F r 7 =
    M • e p • (A p * e q) • separatingTransport C
      (bridge P S markedStable unmarkedStable Z (V p markedStable) (V q unmarkedStable)) := by
  change _ • separatingPush S
    ((V p markedStable * pole P markedStable none Z) ⊗ₜ[Coefficient]
      (V q unmarkedStable * pole P unmarkedStable none (-Z))) = _
  rw [(constants r).2.2, pole_eq, pole_eq, mul_smul_comm, mul_smul_comm,
    TensorProduct.smul_tmul_smul, map_smul, Units.val_neg]
  simp only [smul_smul]
  congr 1
  field_simp [(Z).ne_zero]

include hp in
/-- Exact class equality before integration. All three placements carry
the same deformation weight and one factor of the deck order. -/
theorem contribution_eq :
    contribution U P S N F r a =
      M • PrimitiveCubicCovers.loci X F P I U S A p q Z := by
  rw [contribution, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  change (graphConstant r (incidence r 0) * A p) • stabilized U P S N F r 0 +
    ((graphConstant r (incidence r 1) * A q) • stabilized U P S N F r 1 +
    (graphConstant r (incidence r 7) * A p) • stabilized U P S N F r 7) = _
  rw [forgotten U P S N F r a hp, carried U P S N F r a, elliptic U P S N F r a,
    PrimitiveCubicCovers.loci]
  simp only [smul_add]
  rw [add_left_comm, add_assoc]

include hp in
/-- The primitive endpoint expression with the double-cover deformation
and inverse half-character gives this sector through codimension three. -/
theorem through_three (hk : P.kappa U 2 _ s₁ 0 = 3) :
    contribution U P S N F r a -
      (M / (Z : Coefficient)) • PrimitiveCubicOriented.side X A (fun i ↦ V i s₁)
        (insertion X F P I U S A) p q Z ∈ (C.H 2 (Fin 1)).degree 4 := by
  rw [contribution_eq U P S N F r a hp]
  have h := PrimitiveCubicCovers.through_three X F P I U S A p q Z hp hk
  have h' := Submodule.smul_mem ((C.H 2 (Fin 1)).degree 4) (M / (Z : Coefficient)) h
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ (Z).ne_zero] at h'
  exact h'

end AxiomaticGW.GKM.HirzebruchTwoMarkedDoubleCover
