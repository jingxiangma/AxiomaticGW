/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Tautological.SeparatingCut

/-! # Color support at one distinguished edge

In a first variation all other edges may be diagonal. Their endpoints must
then have equal colors. Cutting the distinguished edge leaves one free
color on a connected complement and two ordered colors on a bridge.
The two colors may coincide. No graph or flag symmetry is divided out.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalPrimitiveColor

variable {S : Type} [Fintype S] {ι : Type*} (G : StableGraphCode S) (e : Fin G.edgeCount)

/-- The surviving edges preserve the vertex colors. -/
def Away (c : Fin G.vertexCount → ι) : Prop :=
  ∀ j, j ≠ e → c (G.endpoint j 0) = c (G.endpoint j 1)

/-- Color both components in the order of the two flags of the bridge. -/
def pair (h : ¬ G.ConnectedAway e) (i j : ι) (v : Fin G.vertexCount) : ι :=
  ![i, j] ((G.bridgePartition e h).side v)

/-- Each endpoint recovers its own color, even for equal input colors. -/
theorem pair_endpoint (h : ¬ G.ConnectedAway e) (i j : ι) (b : Fin 2) :
    pair G e h i j (G.endpoint e b) = ![i, j] b := by
  rw [pair, StableGraphCode.BridgePartition.cut_side]

/-- The ordered component coloring satisfies every retained edge condition. -/
theorem pair_away (h : ¬ G.ConnectedAway e) (i j : ι) : Away G e (pair G e h i j) := by
  intro k hk
  exact congrArg ![i, j] ((G.bridgePartition e h).edge_side k hk 1).symm

section
variable {G e} {c : Fin G.vertexCount → ι}

/-- Equality propagates along all paths in the cut graph. -/
theorem Away.of_path (hc : Away G e c) {v w} (p : G.AwayPath e v w) : c v = c w := by
  induction p with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := step
    · exact ih.trans (hc j.val j.property)
    · exact ih.trans (hc j.val j.property).symm

/-- Cutting a nonseparating edge leaves only a constant coloring. -/
theorem Away.constant (hc : Away G e c) (h : G.ConnectedAway e) :
    c = fun _ ↦ c (G.endpoint e 0) :=
  funext fun v ↦ hc.of_path (h v _)

/-- The two endpoint colors determine the coloring of every vertex of a bridge. -/
theorem Away.pair_eq (hc : Away G e c) (h : ¬ G.ConnectedAway e) :
    pair G e h (c (G.endpoint e 0)) (c (G.endpoint e 1)) = c := by
  funext v
  let P := G.bridgePartition e h
  have hv := hc.of_path ((P.same (G.endpoint e (P.side v)) v).mpr (P.cut_side _))
  rw [pair, ← hv]
  generalize P.side v = b
  fin_cases b <;> rfl

end

/-- Evaluation at flag zero parameterizes the connected complement. -/
def connectedEquiv (h : G.ConnectedAway e) :
    {c : Fin G.vertexCount → ι // Away G e c} ≃ ι where
  toFun c := c.val (G.endpoint e 0)
  invFun i := ⟨fun _ ↦ i, fun _ _ ↦ rfl⟩
  left_inv c := Subtype.ext (c.property.constant h).symm
  right_inv _ := rfl

/-- The bridge colors are ordered by their original endpoints. -/
def separatingEquiv (h : ¬ G.ConnectedAway e) :
    {c : Fin G.vertexCount → ι // Away G e c} ≃ ι × ι where
  toFun c := (c.val (G.endpoint e 0), c.val (G.endpoint e 1))
  invFun ij := ⟨pair G e h ij.1 ij.2, pair_away G e h ij.1 ij.2⟩
  left_inv c := Subtype.ext (c.property.pair_eq h)
  right_inv ij := by
    change (pair G e h ij.1 ij.2 (G.endpoint e 0), pair G e h ij.1 ij.2 (G.endpoint e 1)) = ij
    rw [pair_endpoint, pair_endpoint]
    rfl

variable [Fintype ι] {M : Type*} [AddCommMonoid M]

private theorem sum_away {α : Type*} [Fintype α] (φ : {c // Away G e c} ≃ α)
    (f : (Fin G.vertexCount → ι) → M) (hf : ∀ c, ¬ Away G e c → f c = 0) :
    ∑ c, f c = ∑ a, f (φ.symm a).val := by
  symm
  apply Fintype.sum_of_injective (fun a ↦ (φ.symm a).val)
  · exact Subtype.val_injective.comp φ.symm.injective
  · intro c hc
    apply hf
    intro h
    exact hc ⟨φ ⟨c, h⟩, congrArg Subtype.val (φ.symm_apply_apply _)⟩
  · intro a
    rfl

/-- Sum over one color when all edges except the distinguished nonseparating
edge impose the diagonal constraint. -/
theorem sum_connected (h : G.ConnectedAway e) (f : (Fin G.vertexCount → ι) → M)
    (hf : ∀ c, ¬ Away G e c → f c = 0) :
    ∑ c, f c = ∑ i, f (fun _ ↦ i) :=
  sum_away G e (connectedEquiv G e h) f hf

/-- Sum over the two independently colored components of a bridge. -/
theorem sum_separating (h : ¬ G.ConnectedAway e) (f : (Fin G.vertexCount → ι) → M)
    (hf : ∀ c, ¬ Away G e c → f c = 0) :
    ∑ c, f c = ∑ i, ∑ j, f (pair G e h i j) := by
  rw [sum_away G e (separatingEquiv G e h) f hf, Fintype.sum_prod_type]
  rfl

end AxiomaticGW.GKM.GiventalPrimitiveColor
