/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMetricEdge
public import AxiomaticGW.GKM.GiventalNovikovPrecision

/-! # Two-flag sewing over a finite Novikov energy window

The quotient retains every effective-class coefficient through its energy bound.
All products of legs, inverse norms and edge coefficients multiply in that ring;
in particular positive classes may have nonzero nilpotent images.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalNovikovEdge

open Matrix PowerSeries GiventalNovikovJet
variable {B ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
variable (D : EffectiveCurveMonoid B)

/-- The coefficient ring for the whole graph at finite Novikov precision. -/
abbrev Coefficients (K : Type*) [CommRing K] (E : ℕ) :=
  NovikovSeries D K ⧸ energyIdeal (K := K) D E

/-- The coefficient algebra for rational automorphism factors and intersection numbers. -/
@[reducible] noncomputable def rationalAlgebra (K : Type*) [CommRing K] [Algebra ℚ K] (E : ℕ) :
    Algebra ℚ (Coefficients D K E) :=
  ((Ideal.Quotient.mk (energyIdeal (K := K) D E)).comp
    ((NovikovSeries.C D).comp (algebraMap ℚ K))).toAlgebra

variable {K : Type*} [CommRing K] (E : ℕ)

/-- Retain the exact coefficient classes through the given energy. -/
noncomputable def project : NovikovSeries D K →+* Coefficients D K E :=
  Ideal.Quotient.mk (energyIdeal (K := K) D E)

/-- The signed adjoint of the positive loop on one marked leg. -/
noncomputable def inverseLeg (g h : ι → NovikovSeries D K)
    (R : ℕ → Matrix ι ι (NovikovSeries D K)) (p : ℕ) (i j : ι) : Coefficients D K E :=
  project D E (h i) * ((-1)^p * project D E (R p j i)) * project D E (g j)

/-- Contract both ordered loop factors with the moving inverse metric. -/
noncomputable def edge (g h : ι → NovikovSeries D K) (R : ℕ → Matrix ι ι (NovikovSeries D K))
    (p q : ℕ) (i j : ι) : Coefficients D K E :=
  GiventalMetricEdge.edge (fun k ↦ project D E (g k)) (fun k ↦ project D E (h k))
    (fun n ↦ (R n).map (project D E)) p q i j

variable {D E} {N : ℕ} {g h : ι → NovikovSeries D K}
  {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

/-- The submitted symplecticity and reciprocity tests supply the general two-flag sewing laws
in the finite-energy quotient. -/
theorem laws (c : Certified D E N g h R T) :
    GiventalMetricEdge.Laws N (fun k ↦ project D E (g k)) (fun k ↦ project D E (h k))
      (fun n ↦ (R n).map (project D E)) := by
  refine ⟨fun i ↦ ?_, fun n i j ↦ ?_⟩
  · rw [mul_comm, ← map_mul]
    exact c.quotient_laws.1 i
  · let F := GiventalJet.Certified.matrixSeries R
    have hR : GiventalJet.matrixCoeff F = R := by funext d u v; exact coeff_mk _ _
    have hβ (β : B) (hb : β ∈ D.bounded E) := c.symplectic n β hb i j
    have H : project D E
        (∑ a ∈ Finset.range (n + 1), ∑ k,
          (-1 : NovikovSeries D K)^a * R a k i * g k * R (n - a) k j) =
        project D E (if n.val = 0 ∧ i = j then g i else 0) := by
      apply (quotient_eq_iff D E _ _).mpr
      intro β hb
      have hf := coeff_gram D g F n β i j
      rw [metric, GiventalJet.coeff_gram_diagonal, hR, hβ β hb] at hf
      by_cases hn : n.val = 0 ∧ i = j
      · simpa only [if_pos hn, NovikovSeries.coeff_apply] using hf
      · rw [if_neg hn]
        change _ = (0 : K)
        simpa only [if_neg hn, NovikovSeries.coeff_apply] using hf
    simpa only [Matrix.map_apply, map_sum, map_mul, map_pow, map_neg, map_one, apply_ite,
      map_zero] using H

/-- Exchanging the node flags and idempotent colours gives the same Novikov coefficient. -/
theorem flag_symmetry (c : Certified D E N g h R T) (p q : ℕ) (hd : p + q + 1 ≤ N) (i j : ι) :
    edge D E g h R p q i j = edge D E g h R q p j i :=
  GiventalMetricEdge.flag_symmetry (laws c) p q hd i j

/-- Multiplication by the flag sum recovers the moving inverse-metric numerator to the
submitted order, in the same nonreduced ring as the assembled graph. -/
theorem division (c : Certified D E N g h R T) (p q : ℕ) (hd : p + q ≤ N) (i j : ι) :
    coeff q (coeff p (GiventalMetricEdge.flagSum (Coefficients D K E) *
      PowerSeries.mk (fun a ↦ PowerSeries.mk (fun b ↦ edge D E g h R a b i j)))) =
      GiventalMetricEdge.numerator (fun k ↦ project D E (g k)) (fun k ↦ project D E (h k))
        (fun n ↦ (R n).map (project D E)) p q i j :=
  GiventalMetricEdge.division (laws c) p q hd i j

end AxiomaticGW.GKM.GiventalNovikovEdge
