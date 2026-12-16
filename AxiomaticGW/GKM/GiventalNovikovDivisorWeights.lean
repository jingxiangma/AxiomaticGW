/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphNaturality
public import AxiomaticGW.GKM.GiventalNodeFactorization
public import AxiomaticGW.GKM.GiventalUnitBoundary
public import AxiomaticGW.GKM.SurfacePacketBoundary

/-! # Divisor weights of a finite moving-frame packet

Each formula first multiplies the metric, insertion and loop series and then
takes one full curve coefficient. The raw irreducible divisor always carries
the branch-swap factor. A separating divisor admits a vertex swap precisely
for equal genera with no exterior markings on either component.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified
open Matrix GiventalNovikovJet GiventalNovikovEdge GiventalNovikovGraphAction
open GiventalNodeFactorization GiventalUnitBoundary TautologicalStratum

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
    (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
    (β : B) (hb : β ∈ D.bounded E) (hn : 1 ≤ n)
    {S U V : Type} [Fintype S] [Fintype U] [Fintype V]

local instance divisorWeightAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

omit [DecidableEq B] [Algebra ℚ K] in
private theorem extract_eq {w : Coefficients D K E} {f : NovikovSeries D K}
    (he : w = project D E f) : coeffAt ⟨β, hb⟩ w = f β :=
  (congrArg (coeffAt ⟨β, hb⟩) he).trans (coeffAt_project _ f)

include hn

/-- A forgotten cotangent of power two acts by the submitted quadratic translation. -/
theorem surface_kappa_divisor_weight (g : ℕ) (st : StableArity g S)
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceTermWeight c β hb (oneVertex g S st (Finsupp.single 1 1) (fun _ ↦ 0)) a =
      (∑ i, m i * v i ^ g * T 2 i * ∏ s, (P *ᵥ a s) i) β := by
  have hd : GiventalGraphAction.kappaDegree (Finsupp.single 1 1) +
      ∑ _ : S, (0 : ℕ) ≤ n := by simpa [GiventalGraphAction.kappaDegree] using hn
  rw [surfaceTermWeight, corolla_coefficient _ _ _ _ _ hd]
  apply extract_eq
  simp only [leg_zero c]
  simp only [factors, translation_kappa_one, map_sum, map_prod, map_mul, map_pow]

/-- On the retained window the flat-unit equation replaces the forgotten insertion by
the row sum of the linear loop. This permits evaluation from the metric, frame and loop alone. -/
theorem surface_kappa_divisor_weight_of_loop (g : ℕ) (st : StableArity g S)
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceTermWeight c β hb (oneVertex g S st (Finsupp.single 1 1) (fun _ ↦ 0)) a =
      (∑ i, m i * v i ^ g * (∑ j, R 1 i j) * ∏ s, (P *ᵥ a s) i) β := by
  rw [frame.surface_kappa_divisor_weight c β hb hn]
  apply (quotient_eq_iff D E _ _).mp _ β hb
  change project D E _ = project D E _
  simp only [map_sum, map_mul, map_prod, map_pow, translation_two c hn]

/-- The original labelled cotangent acts by the negative first loop coefficient;
the other labelled insertions retain their moving coordinates. -/
theorem surface_psi_divisor_weight [DecidableEq S] (g : ℕ) (st : StableArity g S)
    (s : S) (a : S → ι → NovikovSeries D K) :
    frame.surfaceTermWeight c β hb (oneVertex g S st 0 (fun t ↦ if t = s then 1 else 0)) a =
      (∑ i, (m i * v i ^ g * ∏ t ∈ Finset.univ.erase s, (P *ᵥ a t) i) *
        -(∑ j, R 1 i j * (P *ᵥ a s) j)) β := by
  rw [surfaceTermWeight, old_psi_coefficient c hn]
  apply extract_eq
  simp only [leg_zero c, leg_one c hn]
  simp only [factors, GiventalGraphAction.translation_zero, mul_one,
    map_sum, map_prod, map_mul, map_pow, map_neg]

/-- The ordered self-gluing has a single colour and the inverse of its branch-swap order. -/
theorem surface_loop_divisor_weight (g : ℕ) (st : StableArity g (Option (Option S)))
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceTermWeight c β hb (loop st).stratum a =
      (∑ i, v i * R 1 i i * (m i * v i ^ g * ∏ s, (P *ᵥ a s) i)) β *
        algebraMap ℚ K (2 : ℚ)⁻¹ := by
  rw [surfaceTermWeight, loop_coefficient _ hn, mul_comm,
    GiventalRefinementPacket.coeffAt_rational_mul]
  apply congrArg (· * _)
  apply extract_eq
  simp only [leg_zero c, edge_eq_bivector, bivector]
  simp only [factors, GiventalGraphAction.translation_zero,
    mul_one, map_sum, map_prod, map_mul, map_pow]

/-- The separating orbit retains the full marking partition and its vertex-swap multiplicity.
The first index of the linear bivector is raised by the moving inverse metric. -/
theorem surface_separating_divisor_weight (g h : ℕ) (f : U ⊕ V ≃ S)
    (su : StableArity g (Option U)) (sv : StableArity h (Option V))
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceTermWeight c β hb ((bridge su sv).stratum.relabel f) a =
      (∑ i, ∑ j, v i * R 1 j i *
        (m i * v i ^ g * ∏ s : U, (P *ᵥ a (f (.inl s))) i) *
        (m j * v j ^ h * ∏ t : V, (P *ᵥ a (f (.inr t))) j)) β *
      algebraMap ℚ K ((if g = h ∧ Fintype.card U = 0 ∧ Fintype.card V = 0 then 2 else 1 : ℕ) :
        ℚ)⁻¹ := by
  rw [surfaceTermWeight, GiventalGraphAction.Factors.stratumCoefficient_relabel,
    bridge_coefficient _ hn, bridge_automorphisms, mul_comm,
    GiventalRefinementPacket.coeffAt_rational_mul]
  apply congrArg (· * _)
  apply extract_eq
  simp only [Function.comp_apply, leg_zero c, edge_eq_bivector, bivector]
  simp only [factors, GiventalGraphAction.translation_zero, mul_one, map_sum, map_prod,
    map_mul, map_pow]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
