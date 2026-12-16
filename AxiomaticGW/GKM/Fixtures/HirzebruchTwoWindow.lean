/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassWindow
public import AxiomaticGW.Surfaces.CurveClasses

/-! # Separating gluing at twice the exceptional class on the first Hirzebruch surface

The energy-two window retains both the ruling and twice the exceptional curve.
Their full curve coordinates distinguish them. The separating law at the double
includes one contraction between two positive exceptional coefficients.
-/

public section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X

/-- The constant coefficient lies in the window. -/
theorem zero_mem : 0 ∈ (D₁).bounded 2 := by
  rw [← (X).bounded_eq]
  decide +kernel

/-- The exceptional class has energy one. -/
theorem exceptional_mem : ![1, 0] ∈ (D₁).bounded 2 := by
  rw [← (X).bounded_eq]
  decide +kernel

/-- The double exceptional class is retained at energy two. -/
theorem double_mem : ![2, 0] ∈ (D₁).bounded 2 := by
  rw [← (X).bounded_eq]
  decide +kernel

/-- The equal-energy ruling cannot occur on either side of this cut. -/
theorem double_splittings :
    (D₁).splittings ![2, 0] = {(0, ![2, 0]), (![1, 0], ![1, 0]), (![2, 0], 0)} := by
  rw [← (X).splittings_eq]
  decide +kernel

private theorem sum_double {M : Type*} [AddCommMonoid M]
    (f : ↥((D₁).splittings ![2, 0]) → M) :
    ∑ q, f q =
      f ⟨(0, ![2, 0]), ((D₁).mem_splittings ..).mpr (zero_add _)⟩ +
      f ⟨(![1, 0], ![1, 0]), ((D₁).mem_splittings ..).mpr (by decide)⟩ +
      f ⟨(![2, 0], 0), ((D₁).mem_splittings ..).mpr (add_zero _)⟩ := by
  have all : (Finset.univ : Finset ↥((D₁).splittings ![2, 0])) =
      {⟨(0, ![2, 0]), ((D₁).mem_splittings ..).mpr (zero_add _)⟩,
       ⟨(![1, 0], ![1, 0]), ((D₁).mem_splittings ..).mpr (by decide)⟩,
       ⟨(![2, 0], 0), ((D₁).mem_splittings ..).mpr (add_zero _)⟩} := by
    ext q
    obtain ⟨q, hm⟩ := q
    rw [double_splittings, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    exact hm
  rw [all, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

variable {R V : Type} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] {C : StableCurveCohomology R}
    {n : ℕ} {pairing : SymmetricPerfectPairing R V} {unit : V}
    {ω : (g : ℕ) → (S : Type) → [Fintype S] → StableArity g S →
      (β : (X).Curve) → β ∈ (D₁).bounded 2 → MultilinearMap R (fun _ : S ↦ V) (C.H g S)}

/-- The two exterior contractions and the single exceptional-exceptional term
give the full separating pullback at twice the exceptional curve. -/
theorem separating_double
    (laws : CurveClassWindow.Laws (D := D₁) (E := 2) (C := C) n pairing unit ω)
    {l r : ℕ} {S T : Type} [Fintype S] [Fintype T]
    (s : StableArity l (Option S)) (t : StableArity r (Option T))
    (hd : StableArity.dimension (l + r) (S ⊕ T) ≤ n) :
    pairing.pairContractTarget (ω l (Option S) s 0 zero_mem)
        (ω r (Option T) t ![2, 0] double_mem) +
      pairing.pairContractTarget (ω l (Option S) s ![1, 0] exceptional_mem)
        (ω r (Option T) t ![1, 0] exceptional_mem) +
      pairing.pairContractTarget (ω l (Option S) s ![2, 0] double_mem)
        (ω r (Option T) t 0 zero_mem) =
      (C.separating l r S T s t).toLinearMap.compMultilinearMap
        (ω (l + r) (S ⊕ T) (s.separating t) ![2, 0] double_mem) := by
  have h := laws.separating l r S T s t _ double_mem hd
  rw [sum_double] at h
  exact h

end AxiomaticGW.GKM.HirzebruchTwoWindow
