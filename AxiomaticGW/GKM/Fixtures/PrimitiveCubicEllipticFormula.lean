/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicEllipticWeight
public import AxiomaticGW.GKM.GiventalNodeLeg
import AxiomaticGW.GKM.Fixtures.PrimitiveCubicClassicalLeg
import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoFactors
import AxiomaticGW.GKM.GiventalBridgeGluing
import AxiomaticGW.GKM.GiventalDiagonalGraph

/-! # The ordered elliptic bridge in terms of projector coefficients

Each monomial in the two node variables consumes the corresponding powers
on the cut components. The remaining graph factors are normalized elliptic
projector coefficients. The marked component carries the original restriction
and the opposite flag supplies the raised metric and the alternating sign.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicEllipticFormula

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open GiventalGraphAction (Factors jet_bounds)
open GiventalGraphNode (retained)
open GiventalNodeLeg
open GiventalEllipticPair (Pair pair component)
open GiventalPrimitiveEllipticCut (genus marked unmarked)
open PrimitiveCubicEllipticWeight (ordered weight)
open PrimitiveCubicClassicalLeg (leg_eq)
open PrimitiveTaylorTranslation (offDiagonal)
open GenusTwoClassicalCubic (leg cubicLog)
open TautologicalStratum (mk)

variable (X : SurfaceTarget) (d : Fin (count X)) (j : Index X)

local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "c" => fun k ↦ leg (EllipticClassicalDiagonal.diagonal X k) (cubicLog X k)

/-- The normalized classical graph coefficient with a common projector
at every marking, including the exposed node. -/
def projector (i : Index X) {S : Type} [Fintype S] (x : TautologicalStratum 1 (Option S)) :
    Coefficient :=
  (B).stratumCoefficient x (fun _ ↦ Pi.single i 1)

section
variable (i : Index X) {S : Type} [Fintype S] (D : DecoratedStableGraph (Option S))
    (hg : D.graph.totalGenus = 1) (hd : D.codimension ≤ 3)

include hd

/-- The exposed marking alone suffices to determine the constant color. -/
private theorem projector_mk :
    projector X i (mk D hg) = algebraMap ℚ Coefficient (D.automorphismCount : ℚ)⁻¹ *
      (B).colored D (fun _ ↦ i) (fun _ ↦ Pi.single i 1) := by
  have h (p q : ℕ) (hp : p + q + 1 ≤ 3) (k m : Index X) (hne : k ≠ m) :
      (B).edge p q k m = 0 := by
    rw [UnmarkedGenusTwoFactors.edge_eq X p q (by omega), if_neg hne]
  change (if D.codimension ≤ 3 then (B).coefficient D (fun _ ↦ Pi.single i 1) else 0) = _
  rw [if_pos hd, Factors.coefficient_of_diagonal _ h _ hd,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro k _ hki
  rw [Factors.colored, Fintype.prod_option, leg_eq X _ (((jet_bounds D).2.1 none).trans hd),
    Pi.single_eq_of_ne hki, mul_zero, zero_mul, mul_zero, zero_mul]

/-- Each retained input contributes one restriction. Lowering the labeled
node power preserves the symmetry order even if there are no old inputs. -/
private theorem component_weight {n : ℕ} (a : S ≃ Fin n) (l : ℕ) (hl : l ≤ D.legPsiPower none) :
    algebraMap ℚ Coefficient (D.automorphismCount : ℚ)⁻¹ *
        retained B D some (fun _ ↦ i) (fun _ ↦ (R).col j) * c i (D.legPsiPower none - l) =
      R i j ^ n * projector X i (lowerStratum (mk (D.relabel a.optionCongr) hg) l) := by
  let E := D.relabel a.optionCongr
  have hd' : (lower E l).codimension ≤ 3 := by
    have h := lower_codimension E l hl
    rw [show E.codimension = _ from D.relabel_codimension a.optionCongr] at h
    omega
  have hleg :
      (∏ s, (B).leg (D.legPsiPower (some s)) i ((R).col j)) = R i j ^ n *
        ∏ s, (B).leg ((lower E l).legPsiPower (some s)) i (Pi.single i 1) := by
    rw [show R i j ^ n = ∏ _ : Fin n, R i j by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv a _ _ fun s ↦ ?_
    change (B).leg _ _ _ = R i j *
      (B).leg (D.legPsiPower (some (a.symm (a s)))) i (Pi.single i 1)
    have hs := ((jet_bounds D).2.1 (some s)).trans hd
    rw [Equiv.symm_apply_apply, leg_eq X _ hs, leg_eq X _ hs, Pi.single_eq_same,
      mul_one, Matrix.col_apply, mul_comm]
  rw [lowerStratum_mk, projector_mk X i _ _ hd', lower_automorphismCount E l hl,
    DecoratedStableGraph.relabel_automorphismCount, retained, Factors.colored,
    Fintype.prod_option, hleg, leg_eq X _ (((jet_bounds (lower E l)).2.1 none).trans hd'),
    Pi.single_eq_same, mul_one]
  ring!

end

private def expansion (p : Pair) : Coefficient :=
  ∑ i, ∑ k, ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
    (offDiagonal X (direction X d) (l + r + 1) i k * (R i j * (request X).euler k)) *
      (-1 : Coefficient) ^ r *
        (projector X i (lowerStratum p.1 l) * projector X k (lowerStratum p.2 r))

private theorem regroup {a b u v f g t w σ x y z : Coefficient}
    (hl : a * u * f = t * x) (hr : b * v * g = y) :
    a * b * (u * v * (w * (f * g * (σ * z)))) = z * (t * w) * σ * (x * y) := by
  calc
    _ = z * w * σ * ((a * u * f) * (b * v * g)) := by ac_rfl
    _ = _ := by rw [hl, hr]; ac_rfl

private theorem weight_formula (G : DecoratedStableGraph (Fin 1)) (hg : G.graph.totalGenus = 2)
    (e : Fin G.graph.edgeCount) (he : ¬ G.graph.ConnectedAway e) (hd : G.codimension ≤ 3)
    (a : (G.graph.bridgePartition e he).Mark 0 ≃ Fin 1)
    (z : (G.graph.bridgePartition e he).Mark 1 ≃ Fin 0) :
    let P := G.graph.bridgePartition e he
    weight X d j G e he = expansion X d j (component G hg P 0 a, component G hg P 1 z) := by
  intro P
  have cut := G.cutSeparating_codimension P
  have h0 : (G.cutSeparating P 0).codimension ≤ 3 := by omega
  have h1 : (G.cutSeparating P 1).codimension ≤ 3 := by omega
  dsimp only [weight, PrimitiveCubicBridgeCut.pairWeight, expansion]
  rw [mul_inv, map_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun r hr ↦ ?_
  have hL := component_weight X j i _ (genus G hg P 0) h0 a l
    (Nat.le_of_lt_succ (Finset.mem_range.mp hl))
  have hR := component_weight X j k _ (genus G hg P 1) h1 z r
    (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  rw [pow_one] at hL
  rw [pow_zero, one_mul] at hR
  exact regroup hL hR

/-- The ordered separating contribution in terms of elliptic strata with
lowered node powers. The bridge itself uses one unit of the cubic budget. -/
theorem formula (p : Pair) (hp : p.1.codimension + p.2.codimension ≤ 2) :
    ordered X d j p =
      ∑ i, ∑ k, ∑ l ∈ Finset.range (power p.1 + 1), ∑ r ∈ Finset.range (power p.2 + 1),
        (offDiagonal X (direction X d) (l + r + 1) i k * (R i j * (request X).euler k)) *
          (-1 : Coefficient) ^ r *
            (projector X i (lowerStratum p.1 l) * projector X k (lowerStratum p.2 r)) := by
  let L := (Quotient.out p.1).1
  let M := (Quotient.out p.2).1
  let u : Fin 1 ⊕ Fin 0 ≃ Fin 1 := finSumFinEquiv
  let G := (L.separating M).relabel u
  let e : Fin G.graph.edgeCount := Fin.last _
  have he : ¬ G.graph.ConnectedAway e := GiventalEllipticPairGluing.separating L M u
  have hl : L.graph.totalGenus = 1 := (Quotient.out p.1).2
  have hm : M.graph.totalGenus = 1 := (Quotient.out p.2).2
  have hg : G.graph.totalGenus = 2 :=
    (L.graph.separating_totalGenus M.graph).trans (congrArg₂ (· + ·) hl hm)
  have hrec : pair G hg e he = p :=
    (GiventalEllipticPairGluing.recover L M u hl hm hg he).trans
      (Prod.ext (Quotient.out_eq p.1) (Quotient.out_eq p.2))
  have hd : G.codimension ≤ 3 := by
    rw [GiventalEllipticPair.codimension G hg e he, hrec]
    exact Nat.succ_le_succ hp
  let P := G.graph.bridgePartition e he
  let Q : (L.separating M).graph.BridgePartition (Fin.last _) :=
    ⟨P.side, P.cut_side, P.edge_side, P.same⟩
  have mark : u.symm 0 = Sum.inl 0 := u.injective (Subsingleton.elim _ _)
  have hb : P.side (G.graph.legVertex 0) = 0 := by
    change Q.side ((L.separating M).graph.legVertex (u.symm 0)) = 0
    rw [mark]
    exact GiventalBridgeGluing.side_left L M Q (L.graph.legVertex (some 0))
  have hc : Equiv.swap 0 1 (P.side (G.graph.legVertex 0)) = 1 := by
    rw [hb, Equiv.swap_apply_left]
  let a := marked G P 0 hb
  let z := unmarked G P 1 (by rw [hb]; decide)
  have hpair : p = (component G hg P 0 a, component G hg P 1 z) :=
    hrec.symm.trans (Prod.ext
      (GiventalEllipticPair.component_iso (.refl G) hg hg P P _ 0 hb _ a)
      (GiventalEllipticPair.component_iso (.refl G) hg hg P P _ 1 hc _ z))
  change weight X d j G e he = expansion X d j p
  rw [hpair]
  exact weight_formula X d j G hg e he hd a z

end AxiomaticGW.GKM.PrimitiveCubicEllipticFormula
