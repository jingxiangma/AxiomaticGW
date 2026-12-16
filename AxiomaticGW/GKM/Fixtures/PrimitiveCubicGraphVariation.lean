/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicImported
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicBridgeCut
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicDiagonalEdge
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicLegVariation
public import AxiomaticGW.GKM.Fixtures.PrimitiveCubicKappa
public import AxiomaticGW.GKM.GiventalPrimitiveMetric
public import AxiomaticGW.GKM.GiventalPrimitiveOrbit

/-! # Classical formula for the primitive coefficient of the cubic packet

An actual Novikov coefficient of the moving-frame graph action is recovered
using classical Bernoulli weights, infinitesimal motion of the restriction
columns and the pure Taylor coefficients. The formula applies to arbitrary
markings and genus through codimension three.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCubicGraphVariation

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open PrimitiveNovikovWindow
open BlowupQuantumIdempotents (Index)
open PrimitiveElliptic (moving)
open PrimitiveTaylorTranslation (offDiagonal)
open GenusTwoClassicalCubic (leg cubicLog)
open EllipticClassicalDiagonal renaming diagonal → bernoulliOne
open GiventalGraphAction (jet_bounds)
open GiventalNovikovGraphAction (coeffAt factors)
open GiventalNovikovEdge (Coefficients rationalAlgebra)

variable (X : SurfaceTarget) (d : Fin (count X)) {S : Type} [Fintype S]
    (G : DecoratedStableGraph S) (a : S → Index X)

local notation "α" => direction X d
local notation "J" => factors (certified_three X)
local notation "B" => GiventalGraphAction.factors (ClassicalBernoulliLoop.certifiedJet X 3)
local notation "R" => StateSpaceCertificate.Request.restrictions (request X)
local notation "eu" => StateSpaceCertificate.Request.euler (request X)
local notation "c" => fun i ↦ leg (bernoulliOne X i) (cubicLog X i)
local notation "A" => fun s ↦ forwardSeries X *ᵥ Pi.single (a s) 1

/-- The truncated coefficient ring carries the packet’s rational multiplicities. -/
local instance : Algebra ℚ (Coefficients X.effective Coefficient (bound X)) :=
  rationalAlgebra X.effective Coefficient (bound X)

/-- Each retained generator has only the two ordered trivial splittings. -/
theorem primitive :
    X.effective.splittings (curve X d) = {(0, curve X d), (curve X d, 0)} := by
  rw [← X.splittings_eq]
  exact OrdinarySmallQuantumGenerators.ordered_splittings X α

/-- The classical inverse leg acts on the moving column and on the negative
of the pure Taylor series convolved with the stationary column. -/
def marked (i j : Index X) (p : ℕ) : Coefficient :=
  c i p * moving X α ((R).col j) i -
    ∑ l ∈ Finset.range p, c i (p - (l + 1)) *
      ∑ k, offDiagonal X α (l + 1) i k * R k j

/-- A change of projector is supported on separating edges, with both
classical factors retained on the cut components. -/
def cut (e : Fin G.graph.edgeCount) : Coefficient := by
  classical
  exact if he : G.graph.ConnectedAway e then 0 else
    ∑ i, ∑ j, PrimitiveCubicBridgeCut.pairWeight X d G a e he i j

/-- The ordered two-flag polynomial gives the entire crossing sum. -/
theorem cut_eq (hd : G.codimension ≤ 3) (e : Fin G.graph.edgeCount) :
    GiventalPrimitiveBridge.bridge (curve_mem X d) J G A e = cut X d G a e := by
  unfold cut
  split
  · rename_i h
    rw [GiventalPrimitiveBridge.bridge, dif_pos h]
  · rename_i h
    exact PrimitiveCubicBridgeCut.bridge X d G hd a e h

/-- A distinguished positive kappa index leaves all remaining translations
at curve zero. Repeated copies at that same index supply just one term. -/
def translated (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ) : Coefficient :=
  ∑ r ∈ κ.support, PrimitiveCubicVertexVariation.row X d i r *
    (B).vertex i g (κ - Finsupp.single r 1)

private theorem translated_eq (i : Index X) (g : ℕ) (κ : ℕ+ →₀ ℕ)
    (hκ : GiventalGraphAction.kappaDegree κ ≤ 3) :
    (eu i)⁻¹ * eu i ^ g * PrimitiveCubicVertexVariation.variation X d i κ =
      translated X d i g κ := by
  rw [PrimitiveCubicKappa.variation_eq X d i κ hκ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

variable [DecidableEq S]

/-- The fixed-color contribution uses the arithmetic genus, the
infinitesimal flat-unit translation and the moving marked legs. -/
def single (i : Index X) : Coefficient :=
  GiventalPrimitiveMetric.response G (2 * moving X α (Pi.single i 1) i)
    (fun v ↦ (B).vertex i (G.graph.genus v) (G.kappaPower v))
    (fun v ↦ translated X d i (G.graph.genus v) (G.kappaPower v))
    (fun s ↦ (B).leg (G.legPsiPower s) i ((R).col (a s)))
    (fun s ↦ marked X d i (a s) (G.legPsiPower s))
    (fun e ↦ (B).edge (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1) i i)

/-- All sites of a constant coloring on the submitted graph. -/
theorem single_eq (hd : G.codimension ≤ 3) (i : Index X) :
    coeffAt ⟨curve X d, curve_mem X d⟩ ((J).colored G (fun _ ↦ i) A) = single X d G a i := by
  have hv (v) := PrimitiveCubicClassicalFactors.vertex X i
    (G.graph.genus v) (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have ht (v) := translated_eq X d i
    (G.graph.genus v) (G.kappaPower v) (((jet_bounds G).1 v).trans hd)
  have hl (s) := PrimitiveCubicClassicalFactors.leg X (G.legPsiPower s)
    (((jet_bounds G).2.1 s).trans hd) i (a s)
  have hm (s) := PrimitiveCubicLegVariation.leg_curve X d (G.legPsiPower s)
    (((jet_bounds G).2.1 s).trans hd) i (a s)
  have he (e) := PrimitiveCubicClassicalFactors.edge X
    (G.halfEdgePsiPower e 0) (G.halfEdgePsiPower e 1) (((jet_bounds G).2.2 e).trans hd) i i
  rw [GiventalPrimitiveMetric.colored G (curve_mem X d) J i A (curve_ne_zero X d)
    (primitive X d) (2 * moving X α (Pi.single i 1) i)
    (fun v ↦ (eu i)⁻¹ * eu i ^ (G.graph.genus v) *
      PrimitiveCubicVertexVariation.variation X d i (G.kappaPower v))
    (fun v ↦ PrimitiveCubicVertexVariation.vertex_curve X d i _ _
      (((jet_bounds G).1 v).trans hd))
    (fun e ↦ PrimitiveCubicDiagonalEdge.edge_curve X d _ _ (((jet_bounds G).2.2 e).trans hd) i)]
  simp only [single, GiventalPrimitiveVariation.vertex, GiventalPrimitiveVariation.leg,
    GiventalPrimitiveVariation.edge, hv, ht, hl, hm, he, marked]

/-- The two parts retain a common denominator belonging to the original
decorated graph. The second sum distinguishes each separating edge once. -/
def weight : Coefficient × Coefficient :=
  let w := algebraMap ℚ Coefficient (G.automorphismCount : ℚ)⁻¹
  (w * ∑ i, single X d G a i, w * ∑ e, cut X d G a e)

/-- The two classical sums recover both parts separately. -/
theorem weight_eq (hd : G.codimension ≤ 3) :
    weight X d G a =
      (coeffAt ⟨curve X d, curve_mem X d⟩ ((GiventalPrimitiveOrbit.diagonal J).coefficient G A),
       GiventalPrimitiveOrbit.bridges (curve_mem X d) J G A) := by
  rw [GiventalPrimitiveOrbit.constant_eq _ _ _ _ hd]
  simp only [weight, GiventalPrimitiveOrbit.constantColors, GiventalPrimitiveOrbit.bridges,
    single_eq X d G a hd, cut_eq X d G a hd]

/-- Each part of the new formula respects relabeling, including reversal of
a separating edge or a permutation of indistinguishable edges. -/
theorem weight_iso {H : DecoratedStableGraph S} (φ : G.Iso H) (hd : G.codimension ≤ 3) :
    weight X d G a = weight X d H a := by
  rw [weight_eq X d G a hd, weight_eq X d H a (φ.codimension_eq ▸ hd),
    GiventalGraphAction.Factors.coefficient_iso _ φ hd,
    GiventalPrimitiveOrbit.bridges_iso (curve_mem X d) J G A
      (PrimitiveCubicClassicalFactors.edge_zero X) (curve_ne_zero X d) (primitive X d) φ hd]

/-- Classical weights on the two parts of an isomorphism class, extended
by zero beyond the certified cubic order. -/
def stratum {g : ℕ} (x : TautologicalStratum g S) : Coefficient × Coefficient :=
  Quotient.liftOn x (fun G ↦ if G.1.codimension ≤ 3 then weight X d G.1 a else 0)
    fun G H h ↦ by
      obtain ⟨φ⟩ := h
      by_cases hd : G.1.codimension ≤ 3
      · simp only [← φ.codimension_eq, if_pos hd, weight_iso X d G.1 a φ hd]
      · simp only [← φ.codimension_eq, if_neg hd]

variable {C : StableCurveCohomology Coefficient} {g : ℕ} (Z : StrataRealization C g S)

/-- Both pieces match their Novikov counterparts on every retained stratum. -/
theorem stratum_eq (x : TautologicalStratum g S) (hd : x.codimension ≤ 3) :
    stratum X d a x =
      (coeffAt ⟨curve X d, curve_mem X d⟩
        ((GiventalPrimitiveOrbit.diagonal J).stratumCoefficient x A),
       GiventalPrimitiveOrbit.bridgeCoefficient (curve_mem X d) J A
        (PrimitiveCubicClassicalFactors.edge_zero X) (curve_ne_zero X d) (primitive X d) x) := by
  induction x using Quotient.inductionOn with
  | h G =>
    change G.1.codimension ≤ 3 at hd
    change (if G.1.codimension ≤ 3 then weight X d G.1 a else 0) =
      (coeffAt ⟨curve X d, curve_mem X d⟩ (if G.1.codimension ≤ 3 then _ else _),
       if G.1.codimension ≤ 3 then GiventalPrimitiveOrbit.bridges
        (curve_mem X d) J G.1 A else 0)
    rw [if_pos hd, if_pos hd, if_pos hd, weight_eq X d G.1 a hd]

/-- Realize the first and second coordinates with the same stratum map. -/
def realize (part : Coefficient × Coefficient → Coefficient) : C.H g S :=
  ∑ x ∈ @TautologicalStratum.boundedStrata S _ (Classical.decEq S) g 3,
    part (stratum X d a x) • Z.map (StrataModule.basis x)

/-- A primitive coefficient of the normalized packet equals the sum of
the two classical expressions, for every genus and marking set. -/
theorem decomposition :
    (frame X).surfaceClass (certified_three X) (curve X d) (curve_mem X d) g Z
      (fun s ↦ Pi.single (a s) 1) =
      realize X d a Z Prod.fst + realize X d a Z Prod.snd := by
  change (J).graphClass (coeffAt ⟨curve X d, curve_mem X d⟩) g Z A = _
  rw [GiventalPrimitiveOrbit.graphClass (curve_mem X d) J A
    (PrimitiveCubicClassicalFactors.edge_zero X) (curve_ne_zero X d) (primitive X d)]
  unfold GiventalGraphAction.Factors.graphClass GiventalPrimitiveOrbit.bridgeClass realize
  apply congrArg₂ (· + ·) <;> refine Finset.sum_congr rfl fun x hx ↦ ?_ <;>
    have hd := (@TautologicalStratum.mem_boundedStrata S _ (Classical.decEq S) g 3 x).mp hx <;>
    rw [stratum_eq X d a x hd]

end AxiomaticGW.GKM.PrimitiveCubicGraphVariation
