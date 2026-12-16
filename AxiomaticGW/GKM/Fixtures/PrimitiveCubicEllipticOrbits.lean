/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeOrbits
public import AxiomaticGW.GKM.GiventalEllipticReglue
public import AxiomaticGW.GKM.GiventalEllipticPairGluing

/-! # The ordered elliptic source of a primitive bridge orbit

Cutting an unoriented bridge and putting the old marking first identifies
the complete genus-two incidence sum with ordered elliptic pairs. The
source bound includes both cotangent powers at the node.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticOrbits

open TautologicalStratum (mk boundedStrata mem_boundedStrata)
open GiventalEllipticPair (Pair pair pair_iso codimension)
open GiventalEllipticReglue (glue glue_pair same_orbit)
open GiventalNodeOrbits (Aut)
open PrimitiveCubicBridgeOrbits (Orbit)
open MulAction (orbitRel)

local notation "Stratum" => TautologicalStratum 2 (Fin 1)
local notation "a" => (finSumFinEquiv : Fin 1 ⊕ Fin 0 ≃ Fin 1)

/-- A target stratum and an orbit of separating edges on its chosen presentation. -/
abbrev Incidence := Σ x : Stratum, Orbit (Quotient.out x).1

/-- Cut the chosen edge and put the original marking on the first component. -/
def cut (t : Incidence) : Pair :=
  pair (Quotient.out t.1).1 (Quotient.out t.1).2 t.2.val.out t.2.property

/-- The ordered pair determines its ambient stratum. -/
theorem glue_cut (t : Incidence) : glue (cut t) = t.1 :=
  (glue_pair _ _ _ _).trans (Quotient.out_eq t.1)

/-- The ordered pair also determines the edge orbit on that stratum. -/
theorem injective : Function.Injective cut := by
  rintro ⟨x, p⟩ ⟨y, q⟩ h
  have he : x = y := (glue_cut ⟨x, p⟩).symm.trans ((congrArg glue h).trans (glue_cut ⟨y, q⟩))
  subst y
  suffices p = q by rw [this]
  apply Subtype.ext
  obtain ⟨φ, hφ⟩ := same_orbit (Quotient.out x).1 (Quotient.out x).2 q.val.out
    q.property p.val.out p.property h.symm
  rw [← Quotient.out_eq p.val, ← Quotient.out_eq q.val]
  exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨φ, hφ⟩)

private theorem from_graph (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) :
    ∃ t, cut t = pair G hg e he := by
  let x := mk G hg
  let H := (Quotient.out x).1
  obtain ⟨φ⟩ : Nonempty (G.Iso H) := Quotient.exact (Quotient.out_eq x).symm
  let f := φ.graphIso.edgeEquiv e
  let q := Quotient.mk (orbitRel (Aut H) (Fin H.graph.edgeCount)) f
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Aut H, ψ • f = Quotient.out q :=
    MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq q))
  let θ := φ.trans ψ
  have ht : θ.graphIso.edgeEquiv e = Quotient.out q := hψ
  have hq := mt (θ.graphIso.connectedAway_iff e).mpr he
  have h := pair_iso θ hg (Quotient.out x).2 e he hq
  rw [ht] at hq
  refine ⟨⟨x, q, hq⟩, ?_⟩
  exact (by simpa only [ht] using h.symm :
    pair H (Quotient.out x).2 (Quotient.out q) hq = pair G hg e he)

/-- Every pair arises, with no additional choice of an orientation at the node. -/
theorem surjective : Function.Surjective cut := by
  rintro ⟨x, y⟩
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨L, hl⟩ ⟨R, hr⟩
  let G := (L.separating R).relabel a
  have hg : G.graph.totalGenus = 2 :=
    (L.graph.separating_totalGenus R.graph).trans (congrArg₂ (· + ·) hl hr)
  have he := GiventalEllipticPairGluing.separating L R a
  obtain ⟨t, ht⟩ := from_graph G hg (Fin.last _) he
  exact ⟨t, ht.trans (GiventalEllipticPairGluing.recover L R a hl hr hg he)⟩

/-- Distinguished unoriented bridges correspond to marked-first elliptic pairs. -/
def equivalence : Incidence ≃ Pair := Equiv.ofBijective cut ⟨injective, surjective⟩

/-- The codimension of the bridge itself is one. -/
theorem degree (t : Incidence) :
    t.1.codimension = (cut t).1.codimension + (cut t).2.codimension + 1 := by
  conv => lhs; rw [← glue_cut t]
  rw [glue, TautologicalStratum.relabel_codimension, TautologicalStratum.separating_codimension]

/-- Pairs satisfying the joint bound, including the two attaching powers. -/
def sources (n : ℕ) : Finset Pair :=
  ((boundedStrata (Option (Fin 1)) 1 n) ×ˢ (boundedStrata (Option (Fin 0)) 1 n)).filter
    fun p ↦ p.1.codimension + p.2.codimension ≤ n

/-- A pair is retained exactly when its gluing fits through order n + 1. -/
theorem mem_sources (n : ℕ) (p : Pair) :
    p ∈ sources n ↔ p.1.codimension + p.2.codimension ≤ n := by
  rw [sources, Finset.mem_filter, Finset.mem_product, mem_boundedStrata, mem_boundedStrata]
  omega

open Classical in
/-- Change variables from unoriented separating edge orbits to ordered sources
in a bounded graph sum. No extra factor is introduced at the node. -/
theorem reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Incidence → M) (z : Pair → M)
    (hf : ∀ t : Incidence, t.1.codimension ≤ n + 1 → f t = z (cut t)) :
    (∑ x ∈ boundedStrata (Fin 1) 2 (n + 1),
        ∑ q : Orbit (Quotient.out x).1, f ⟨x, q⟩) = ∑ p ∈ sources n, z p := by
  rw [Finset.sum_sigma']
  refine Finset.sum_equiv equivalence ?_ ?_
  · intro t
    simp only [Finset.mem_sigma, mem_boundedStrata, Finset.mem_univ, and_true,
      mem_sources, degree, Nat.add_le_add_iff_right]
    rfl
  · intro t ht
    exact hf t ((mem_boundedStrata _ _ _ _).mp (Finset.mem_sigma.mp ht).1)

end AxiomaticGW.GKM.PrimitiveCubicEllipticOrbits
