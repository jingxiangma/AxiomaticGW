/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.CurveClass
public import AxiomaticGW.GKM.GiventalNovikovPrecision

/-! # Coefficientwise CohFT laws through bounded energy and dimension

The dimension bound applies to the ambient moduli space, including the
new mark for the unit law. Normalization lives in dimension zero. The
separating sum retains every splitting of a curve in the energy window.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.CurveClassWindow

open GiventalNovikovJet (split_bounded)
open StableArity (dimension)

variable {R V B : Type} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B} {C : StableCurveCohomology R}
    {E : ℕ}

/-- The six laws of `CurveClassCohFT` on the retained coefficients and stable
arities of dimension at most `n`. No value at an excluded energy is required. -/
structure Laws (n : ℕ) (pairing : SymmetricPerfectPairing R V) (unit : V)
    (omega : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      (β : B) → β ∈ D.bounded E → MultilinearMap R (fun _ : S ↦ V) (C.H g S)) : Prop where
  /-- Simultaneous relabelling of markings and vectors. -/
  relabel : ∀ (g : ℕ) (S T : Type) [Fintype S] [Fintype T]
      (hS : StableArity g S) (hT : StableArity g T) (e : S ≃ T)
      (β : B) (hb : β ∈ D.bounded E) (_hd : dimension g S ≤ n),
    (C.rename g S T hS hT e).toLinearMap.compMultilinearMap
        ((omega g S hS β hb).domDomCongr e) = omega g T hT β hb
  /-- Pullback after adding a flat unit. -/
  unit_insert : ∀ (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S)
      (β : B) (hb : β ∈ D.bounded E) (_hd : dimension g (Option S) ≤ n) (a : S → V),
    omega g (Option S) h.option β hb (fun | none => unit | some s => a s) =
      C.forget g S h (omega g S h β hb a)
  /-- Nonseparating sewing preserves the curve class. -/
  nonseparating : ∀ (g : ℕ) (S : Type) [Fintype S] (h : StableArity (g + 1) S)
      (β : B) (hb : β ∈ D.bounded E) (_hd : dimension (g + 1) S ≤ n),
    pairing.selfContractTarget
        ((omega g (Option (Option S)) (StableArity.double_option_iff.mpr h) β hb).domDomCongr
          (doubleOptionEquiv S)) =
      (C.nonseparating g S h).toLinearMap.compMultilinearMap (omega (g + 1) S h β hb)
  /-- Separating sewing convolves all effective curve splittings. -/
  separating : ∀ (g₁ g₂ : ℕ) (S T : Type) [Fintype S] [Fintype T]
      (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
      (β : B) (hb : β ∈ D.bounded E) (_hd : dimension (g₁ + g₂) (S ⊕ T) ≤ n),
    (∑ q : ↥(D.splittings β), pairing.pairContractTarget
        (omega g₁ (Option S) h₁ q.val.1 (split_bounded hb q.val q.property).1)
        (omega g₂ (Option T) h₂ q.val.2 (split_bounded hb q.val q.property).2)) =
      (C.separating g₁ g₂ S T h₁ h₂).toLinearMap.compMultilinearMap
        (omega (g₁ + g₂) (S ⊕ T) (h₁.separating h₂) β hb)
  /-- At zero curve class the three-point tensor with unit is the metric. -/
  normalization_zero : ∀ a : Fin 2 → V,
    omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two 0
        ((D.mem_bounded E 0).mpr (by rw [map_zero]; exact Nat.zero_le _))
        (fun | none => unit | some i => a i) =
      algebraMap R (C.H 0 (Option (Fin 2))) (pairing.form (a 0) (a 1))
  /-- A nonzero retained coefficient of the three-point tensor with unit vanishes. -/
  normalization_nonzero : ∀ (β : B) (hb : β ∈ D.bounded E), β ≠ 0 → ∀ a : Fin 2 → V,
    omega 0 (Option (Fin 2)) StableArity.zero_option_fin_two β hb
        (fun | none => unit | some i => a i) = 0

/-- Restrict a full coefficientwise CohFT to any energy and dimension window. -/
theorem restrict (F : CurveClassCohFT R V B D C) (E n : ℕ) :
    Laws (D := D) (C := C) (E := E) n F.pairing F.unit
      (fun g S _ h β _ ↦ F.omega g S h β) where
  relabel := fun g S T _ _ hs ht e β _ _ ↦ F.relabel g S T hs ht e β
  unit_insert := fun g S _ h β _ _ ↦ F.unit_insert g S h β
  nonseparating := fun g S _ h β _ _ ↦ F.nonseparating g S h β
  separating := by
    intro l r S T _ _ hs ht β _ _
    have eq := F.separating l r S T hs ht β
    rw [← Finset.sum_coe_sort] at eq
    exact eq
  normalization_zero := F.normalization_zero
  normalization_nonzero := fun β _ ↦ F.normalization_nonzero β

/-- Recover the full CohFT when restrictions of one and the same family
satisfy the laws in every window. For each gluing use the energy of the
requested coefficient and the dimension of the ambient stable curve. -/
def ofWindows (pairing : SymmetricPerfectPairing R V) (unit : V)
    (omega : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      B → MultilinearMap R (fun _ : S ↦ V) (C.H g S))
    (H : ∀ E n, Laws (D := D) (C := C) (E := E) n pairing unit
      (fun g S _ h β _ ↦ omega g S h β)) : CurveClassCohFT R V B D C where
  pairing := pairing
  unit := unit
  omega := omega
  relabel := fun g S T _ _ hs ht e β ↦
    (H (D.energy β) (dimension g S)).relabel g S T hs ht e β
      ((D.mem_bounded _ _).mpr le_rfl) le_rfl
  unit_insert := fun g S _ h β ↦
    (H (D.energy β) (dimension g (Option S))).unit_insert g S h β
      ((D.mem_bounded _ _).mpr le_rfl) le_rfl
  nonseparating := fun g S _ h β ↦
    (H (D.energy β) (dimension (g + 1) S)).nonseparating g S h β
      ((D.mem_bounded _ _).mpr le_rfl) le_rfl
  separating := by
    intro l r S T _ _ hs ht β
    rw [← Finset.sum_coe_sort]
    exact (H (D.energy β) (dimension (l + r) (S ⊕ T))).separating l r S T hs ht β
      ((D.mem_bounded _ _).mpr le_rfl) le_rfl
  normalization_zero := (H 0 0).normalization_zero
  normalization_nonzero := fun β ↦
    (H (D.energy β) 0).normalization_nonzero β ((D.mem_bounded _ _).mpr le_rfl)

end AxiomaticGW.GKM.CurveClassWindow
