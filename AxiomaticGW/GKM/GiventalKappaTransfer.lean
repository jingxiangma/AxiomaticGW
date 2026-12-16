/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalKappaCount
public import AxiomaticGW.Tautological.GraphEnumeration

/-! # Transferring a kappa insertion across a graph sum

The removal and insertion matrices are adjoint for the reciprocal
automorphism weights. Pair them against arbitrary coefficients and
stratum values, keeping the codimension bound on both sides.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalKappaTransfer

open TautologicalStratum (mk boundedStrata mem_boundedStrata)
open GiventalPrimitiveKappa (lower)
open GiventalKappaInsert (raise)

variable {S : Type} [Fintype S] {g : ℕ}
    {K M : Type*} [CommRing K] [Algebra ℚ K] [AddCommMonoid M] [Module K M]

local notation "Stratum" => TautologicalStratum g S

/-- Sum a test function on the smaller strata, once per admissible site. -/
def removal (r : ℕ+) (f : Stratum → K) (x : Stratum) : K :=
  let G := Quotient.out x
  ∑ v : {v // r ∈ (G.1.kappaPower v).support}, f (mk (lower G.1 v.val r) G.2)

private theorem degree_out (x : Stratum) : (Quotient.out x).1.codimension = x.codimension :=
  congrArg TautologicalStratum.codimension (Quotient.out_eq x)

private theorem collect {α ι : Type*} [DecidableEq α] [Fintype ι] (s : Finset α) (u : ι → α)
    (hu : ∀ i, u i ∈ s) (a : ℚ) (f : α → K) (z : α → M) :
    (∑ x ∈ s, (algebraMap ℚ K (a * ∑ i, if u i = x then (1 : ℚ) else 0) * f x) • z x) =
      ∑ i, (algebraMap ℚ K a * f (u i)) • z (u i) := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, apply_ite (algebraMap ℚ K), map_zero,
    ite_mul, zero_mul, ite_smul, zero_smul, Finset.sum_ite_eq, if_pos (hu i)]

/-- Move a supported removal from the coefficient to insertion in the
class. Both sides divide by the order of their own decorated graph. -/
theorem reindex [DecidableEq S] (N : ℕ) (r : ℕ+) (hr : r.val ≤ N)
    (f : Stratum → K) (z : Stratum → M) :
    (∑ x ∈ boundedStrata S g N,
      (algebraMap ℚ K ((Quotient.out x).1.automorphismCount : ℚ)⁻¹ * removal r f x) • z x) =
    ∑ y ∈ boundedStrata S g (N - r.val),
      (algebraMap ℚ K ((Quotient.out y).1.automorphismCount : ℚ)⁻¹ * f y) •
        ∑ w, z (mk (raise (Quotient.out y).1 w r) (Quotient.out y).2) := by
  classical
  let D := fun (x y : Stratum) ↦
    let G := Quotient.out x
    (G.1.automorphismCount : ℚ)⁻¹ *
      ∑ v : {v // r ∈ (G.1.kappaPower v).support},
        if mk (lower G.1 v.val r) G.2 = y then (1 : ℚ) else 0
  trans ∑ x ∈ boundedStrata S g N, ∑ y ∈ boundedStrata S g (N - r.val),
    (algebraMap ℚ K (D x y) * f y) • z x
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have h := (mem_boundedStrata _ _ _ x).mp hx
    let G := Quotient.out x
    let u := fun v : {v // r ∈ (G.1.kappaPower v).support} ↦ mk (lower G.1 v.val r) G.2
    have hu (v) : u v ∈ boundedStrata S g (N - r.val) := by
      rw [mem_boundedStrata]
      change (lower G.1 v.val r).codimension ≤ _
      have hg : G.1.codimension = x.codimension := degree_out x
      have hv := GiventalPrimitiveKappa.codimension G.1 v.val r v.property
      omega
    simp only [removal, Finset.mul_sum, Finset.sum_smul]
    exact (collect _ u hu (G.1.automorphismCount : ℚ)⁻¹ f (fun _ ↦ z x)).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  let H := Quotient.out y
  let u := fun w ↦ mk (raise H.1 w r) H.2
  have hu (w) : u w ∈ boundedStrata S g N := by
    have h := (mem_boundedStrata _ _ _ y).mp hy
    rw [mem_boundedStrata]
    change (raise H.1 w r).codimension ≤ _
    rw [GiventalKappaInsert.codimension]
    have hh : H.1.codimension = y.codimension := degree_out y
    omega
  rw [Finset.smul_sum]
  refine Eq.trans ?_ (collect _ u hu (H.1.automorphismCount : ℚ)⁻¹ (fun _ ↦ f y) z)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have e := GiventalKappaCount.duality (Quotient.out x).1 H.1 (Quotient.out x).2 H.2 r
  have hx : mk (Quotient.out x).1 (Quotient.out x).2 = x := Quotient.out_eq x
  have hh : mk H.1 H.2 = y := Quotient.out_eq y
  rw [hx, hh] at e
  change (algebraMap ℚ K (D x y) * f y) • z x = _
  rw [show D x y = _ from e]
  simp only [u, eq_comm]

/-- The positive indices up to the truncation order. -/
def index {N : ℕ} (m : Fin N) : ℕ+ := ⟨m.val + 1, Nat.succ_pos _⟩

omit [Algebra ℚ K] in
private theorem sum_support {N : ℕ} (G : DecoratedStableGraph S) (hd : G.codimension ≤ N)
    (v : Fin G.graph.vertexCount) (f : ℕ+ → K) :
    (∑ r ∈ (G.kappaPower v).support, f r) =
      ∑ m : Fin N, if index m ∈ (G.kappaPower v).support then f (index m) else 0 := by
  let pos := fun (r : ℕ+) (hr : r ∈ (G.kappaPower v).support) ↦
    (⟨r.val - 1, by
      have := GiventalPrimitiveKappa.codimension G v r hr
      have := r.pos
      omega⟩ : Fin N)
  have he (r : ℕ+) (hr) : index (pos r hr) = r := by
    apply PNat.eq
    exact Nat.sub_add_cancel r.pos
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' pos (fun m _ ↦ index m) ?_ ?_ he ?_ ?_
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he r hr).symm ▸ hr⟩
  · exact fun m hm ↦ (Finset.mem_filter.mp hm).2
  · exact fun m _ ↦ Fin.ext (Nat.add_sub_cancel m.val 1)
  · exact fun r hr ↦ congrArg f (he r hr).symm

omit [Algebra ℚ K] in
/-- Order the supported terms by kappa index before transporting them.
A nonzero exponent contributes one site, regardless of its multiplicity. -/
theorem orders {N : ℕ} (x : Stratum) (hx : x.codimension ≤ N) (c : ℕ → K) (f : Stratum → K) :
    (∑ v, ∑ r ∈ ((Quotient.out x).1.kappaPower v).support, c r.val *
      f (mk (lower (Quotient.out x).1 v r) (Quotient.out x).2)) =
      ∑ m : Fin N, c (m.val + 1) * removal (index m) f x := by
  have hd := (degree_out x).trans_le hx
  simp only [sum_support _ hd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact congrArg (c (m.val + 1) * ·)
    (Finset.sum_subtype _ (fun v ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _)

end AxiomaticGW.GKM.GiventalKappaTransfer
