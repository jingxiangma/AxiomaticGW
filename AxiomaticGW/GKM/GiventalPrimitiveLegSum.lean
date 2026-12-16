/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.LegPsi
public import AxiomaticGW.Tautological.GraphEnumeration

/-! # Removing an external cotangent power from a bounded graph sum

At a single marked point, raising the external power by a fixed amount
identifies the smaller bounded set of strata with those in the larger set
whose marked leg carries at least that power. External labels are fixed
under graph isomorphisms, so the symmetry factor is unchanged.
-/

@[expose] public section
namespace AxiomaticGW.GKM.GiventalPrimitiveLegSum

open TautologicalStratum (mk boundedStrata mem_boundedStrata)

variable (G : DecoratedStableGraph (Fin 1))

/-- Subtract a fixed cotangent power from the sole external leg, truncating
at zero. All other decorations and incidences are unchanged. -/
def lower (r : ℕ) : DecoratedStableGraph (Fin 1) :=
  { G with legPsiPower := fun s ↦ G.legPsiPower s - r }

/-- Raising the power first always permits exact recovery. -/
theorem lower_addLegPsi (r : ℕ) :
    lower (G.addLegPsi (fun _ ↦ r)) r = G := by
  simp only [lower, DecoratedStableGraph.addLegPsi, Nat.add_sub_cancel]

/-- If the original leg has enough power, raising it undoes the subtraction. -/
theorem addLegPsi_lower (r : ℕ) (hr : r ≤ G.legPsiPower 0) :
    (lower G r).addLegPsi (fun _ ↦ r) = G := by
  have hs (s : Fin 1) : G.legPsiPower s - r + r = G.legPsiPower s := by
    rw [Subsingleton.elim s 0, Nat.sub_add_cancel hr]
  simp only [lower, DecoratedStableGraph.addLegPsi, hs]

/-- Removing the given power preserves the decorated automorphism factor. -/
theorem lower_automorphismCount (r : ℕ) (hr : r ≤ G.legPsiPower 0) :
    (lower G r).automorphismCount = G.automorphismCount := by
  rw [← DecoratedStableGraph.addLegPsi_automorphismCount _ (fun _ ↦ r),
    addLegPsi_lower G r hr]

variable {g : ℕ}

/-- The cotangent power at the labelled leg is intrinsic to the stratum. -/
def power (x : TautologicalStratum g (Fin 1)) : ℕ :=
  Quotient.liftOn x (fun A ↦ A.1.legPsiPower 0) fun _ _ h ↦ by
    obtain ⟨e⟩ := h
    exact (e.legPsiPower_comm 0).symm

/-- Read the external exponent directly on a representative. -/
theorem power_mk (hg : G.graph.totalGenus = g) : power (mk G hg) = G.legPsiPower 0 := rfl

/-- Lowering commutes with every label-preserving graph isomorphism. -/
def lowerStratum (x : TautologicalStratum g (Fin 1)) (r : ℕ) :
    TautologicalStratum g (Fin 1) :=
  Quotient.map (fun A ↦ ⟨lower A.1 r, A.2⟩) (fun _ _ h ↦ by
    obtain ⟨e⟩ := h
    exact ⟨{ graphIso := e.graphIso
             kappaPower_comm := e.kappaPower_comm
             legPsiPower_comm := fun s ↦ congrArg (· - r) (e.legPsiPower_comm s)
             halfEdgePsiPower_comm := e.halfEdgePsiPower_comm }⟩) x

/-- Lowering a stratum computes by lowering any representative. -/
theorem lowerStratum_mk (hg : G.graph.totalGenus = g) (r : ℕ) :
    lowerStratum (mk G hg) r = mk (lower G r) hg := rfl

variable (x : TautologicalStratum g (Fin 1)) (r : ℕ)

/-- Adding a fixed power raises the unique marked exponent by that amount. -/
theorem power_addLegPsi : power (x.addLegPsi (fun _ ↦ r)) = power x + r := by
  induction x using Quotient.inductionOn with
  | h A => rfl

/-- Lowering retracts multiplication by the external power on strata. -/
theorem lowerStratum_addLegPsi : lowerStratum (x.addLegPsi (fun _ ↦ r)) r = x := by
  induction x using Quotient.inductionOn with
  | h A =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (lower_addLegPsi A.1 r)

/-- The image of multiplication consists precisely of the strata with enough
power on their marked leg. -/
theorem addLegPsi_lowerStratum (hr : r ≤ power x) :
    (lowerStratum x r).addLegPsi (fun _ ↦ r) = x := by
  induction x using Quotient.inductionOn with
  | h A =>
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (addLegPsi_lower A.1 r hr)

/-- Reindex the external insertion before summing. The bound decreases by
exactly the inserted power, with no change to the symmetry normalization. -/
theorem reindex {M : Type*} [AddCommMonoid M] (g N r : ℕ) (hr : r ≤ N)
    (F : TautologicalStratum g (Fin 1) → TautologicalStratum g (Fin 1) → M) :
    (∑ x ∈ boundedStrata (Fin 1) g N, if r ≤ power x then F (lowerStratum x r) x else 0) =
      ∑ y ∈ boundedStrata (Fin 1) g (N - r), F y (y.addLegPsi (fun _ ↦ r)) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun x ↦ lowerStratum x r) (fun y ↦ y.addLegPsi (fun _ ↦ r))
  · intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    rw [mem_boundedStrata] at hx ⊢
    have h := (lowerStratum x r).addLegPsi_codimension (fun _ ↦ r)
    rw [addLegPsi_lowerStratum x r hp, Fin.sum_univ_one] at h
    omega
  · intro y hy
    rw [mem_boundedStrata] at hy
    rw [Finset.mem_filter, mem_boundedStrata, TautologicalStratum.addLegPsi_codimension,
      Fin.sum_univ_one, power_addLegPsi]
    omega
  · exact fun x hx ↦ addLegPsi_lowerStratum x r (Finset.mem_filter.mp hx).2
  · exact fun y _ ↦ lowerStratum_addLegPsi y r
  · intro x hx
    rw [addLegPsi_lowerStratum x r (Finset.mem_filter.mp hx).2]

end AxiomaticGW.GKM.GiventalPrimitiveLegSum
