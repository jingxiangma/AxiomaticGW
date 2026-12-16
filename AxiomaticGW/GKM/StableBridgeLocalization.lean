/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.HodgeCohFT
public import AxiomaticGW.GKM.FixedGraphSupport
public import AxiomaticGW.GKM.SurfaceLocalizationEdge
public import AxiomaticGW.Tautological.SeparatingRealization
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Stabilization of a single positive GKM cover between stable vertices

The noncontracted rational component has two special points. After forgetting
the map, its two flags become the two branches of one separating node.
The endpoint genus, marking partition and cotangent powers are retained.
The boundary pushforward is raw. The single-cover deck factor is inserted
once, after reading the moving deformation factor from the surface packet.
-/

@[expose] public noncomputable section

namespace AxiomaticGW.GKM.StableBridgeLocalization

open TensorProduct CurveConventionCertificate EquivariantCoefficients HodgeCohFT
open scoped BigOperators

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
    (P : PsiClasses C) {I : StableCurveIntegration C} (F : SeparatingPushforward C I)
    {g g₁ g₂ : ℕ} {S T : Type} [Fintype S] [Fintype T]

/-- Every term past the geometric dimension vanishes on this component. -/
theorem psi_pow_zero (h : StableArity g S) (s : S) (k : ℕ) (hk : StableArity.dimension g S < k) :
    P.psi g S h s ^ k = 0 := by
  apply C.eq_zero_of_dimension_lt g S h k _ _ hk
  simpa only [smul_eq_mul, mul_one] using SetLike.pow_mem_graded k (P.psi_degree g S h s)

/-- The cotangent pole at one flag, expanded only through the component dimension. -/
def flag (h : StableArity g S) (s : S) (u : Kˣ) : C.H g S :=
  ∑ k ∈ Finset.range (StableArity.dimension g S + 1),
    ((↑(u⁻¹) : K) ^ (k+1)) • (P.psi g S h s ^ k)

/-- The finite flag sum is an actual multiplicative inverse in cohomology. -/
theorem flag_inverse (h : StableArity g S) (s : S) (u : Kˣ) :
    (algebraMap K (C.H g S) (u : K) - P.psi g S h s) * flag P h s u = 1 := by
  let ψ := P.psi g S h s
  let b := algebraMap K (C.H g S) (↑(u⁻¹) : K)
  let n := StableArity.dimension g S + 1
  have hab : algebraMap K (C.H g S) (u : K) * b = 1 := by
    rw [show b = _ by rfl, ← map_mul, Units.mul_inv, map_one]
  have pol : flag P h s u = b * ∑ k ∈ Finset.range n, (b * ψ) ^ k := by
    rw [flag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Algebra.smul_def, mul_pow, pow_succ', map_mul, map_pow]
    change _ = b * (b ^ k * ψ ^ k)
    rw [← mul_assoc]
  have hz : ψ ^ n = 0 := psi_pow_zero P h s _ (Nat.lt_succ_self _)
  rw [pol, ← mul_assoc, sub_mul, hab, mul_comm ψ b, mul_neg_geom_sum, mul_pow, hz, mul_zero,
    sub_zero]

/-- Stabilize the cover by gluing the two flagged source strata. Their node
powers become cotangent decorations on the two branches of the new edge. -/
def stabilized (x : TautologicalStratum g₁ (Option S)) (y : TautologicalStratum g₂ (Option T))
    (k l : ℕ) : TautologicalStratum (g₁ + g₂) (S ⊕ T) :=
  (x.addLegPsi (fun s ↦ s.elim k (fun _ ↦ 0))).separating
    (y.addLegPsi (fun t ↦ t.elim l (fun _ ↦ 0)))

/-- The underlying stabilized decorated graph for two smooth contracted
components. It has two vertices and one edge, with the original labels on
their respective sides and the old node markings on the two branches. -/
def stabilizedGraph (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (k l : ℕ) : DecoratedStableGraph (S ⊕ T) :=
  ((DecoratedStableGraph.oneVertex _ _ h₁ 0 0).addLegPsi (fun s ↦ s.elim k (fun _ ↦ 0))).separating
    ((DecoratedStableGraph.oneVertex _ _ h₂ 0 0).addLegPsi (fun t ↦ t.elim l (fun _ ↦ 0)))

theorem stabilizedGraph_genus (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (k l : ℕ) : (stabilizedGraph h₁ h₂ k l).graph.totalGenus = g₁ + g₂ :=
  (StableGraphCode.separating_totalGenus _ _).trans
    (congrArg₂ (· + ·) (StableGraphCode.oneVertex_totalGenus _ _ h₁)
      (StableGraphCode.oneVertex_totalGenus _ _ h₂))

/-- The decorated graph yields precisely the stabilized fundamental column. -/
theorem stabilized_fundamental (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (k l : ℕ) :
    stabilized (TautologicalStratum.fundamental _ _ h₁) (TautologicalStratum.fundamental _ _ h₂)
      k l = TautologicalStratum.mk (stabilizedGraph h₁ h₂ k l) (stabilizedGraph_genus h₁ h₂ k l) :=
  rfl

/-- Stabilization preserves both endpoint genera, the complete partition of
labels and the two original flags as separately ordered cotangent decorations. -/
theorem stabilized_labels (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (k l : ℕ) :
    let G := stabilizedGraph h₁ h₂ k l
    G.graph.genus (0 : Fin 2) = g₁ ∧ G.graph.genus (1 : Fin 2) = g₂ ∧
      (∀ s : S, G.graph.legVertex (.inl s) = (0 : Fin 2)) ∧
      (∀ t : T, G.graph.legVertex (.inr t) = (1 : Fin 2)) ∧
      G.halfEdgePsiPower (0 : Fin 1) 0 = k ∧ G.halfEdgePsiPower (0 : Fin 1) 1 = l := by
  refine ⟨rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · exact Nat.zero_add k
  · exact Nat.zero_add l

attribute [local instance] strataRealizationModule

/-- The stabilized decorated column is the actual pushforward of the two
classes with the same cotangent powers. -/
theorem realize_stabilized (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (A : StrataRealization C g₁ (Option S)) (B : StrataRealization C g₂ (Option T))
    (U : StrataRealization C (g₁ + g₂) (S ⊕ T))
    (hA : A.LegPsiCompatible P h₁) (hB : B.LegPsiCompatible P h₂)
    (hU : A.SeparatingCompatible B U F h₁ h₂)
    (x : TautologicalStratum g₁ (Option S)) (y : TautologicalStratum g₂ (Option T)) (k l : ℕ) :
    U.map (StrataModule.basis (stabilized x y k l)) =
      F.push g₁ g₂ S T h₁ h₂
        ((A.map (StrataModule.basis x) * P.psi g₁ (Option S) h₁ none ^ k) ⊗ₜ[K]
          (B.map (StrataModule.basis y) * P.psi g₂ (Option T) h₂ none ^ l)) := by
  classical
  have power {L : Type} (k : ℕ) :
      (fun s : Option L ↦ s.elim k (fun _ ↦ 0)) = Pi.single none k := by
    funext s
    cases s with
    | none => simp only [Option.elim_none, Pi.single_eq_same]
    | some s => simp only [Option.elim_some, Pi.single_eq_of_ne (Option.some_ne_none s)]
  rw [stabilized, hU, power, power, A.map_addLegPsi_single P _ hA, B.map_addLegPsi_single P _ hB]

/-- The cohomology class of the raw ordered bridge, for arbitrary endpoint
classes before their flag denominators and before the moving edge coefficient. -/
def bridge (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T)) (u : Kˣ)
    (x : C.H g₁ (Option S)) (y : C.H g₂ (Option T)) : C.H (g₁ + g₂) (S ⊕ T) :=
  F.push g₁ g₂ S T h₁ h₂ ((x * flag P h₁ none u) ⊗ₜ[K] (y * flag P h₂ none (-u)))

/-- Raw proper pushforward reproduces the product of the two flag-decorated
vertex integrals. -/
theorem integrate_bridge (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (u : Kˣ) (x : C.H g₁ (Option S)) (y : C.H g₂ (Option T)) :
    I.integrate (g₁ + g₂) (S ⊕ T) (StableArity.separating h₁ h₂) (bridge P F h₁ h₂ u x y) =
      I.integrate g₁ (Option S) h₁ (x * flag P h₁ none u) *
        I.integrate g₂ (Option T) h₂ (y * flag P h₂ none (-u)) := by
  rw [bridge, F.integrate_push, I.tensorIntegral_tmul]

/-- Expansion in the two node powers realizes the same unintegrated class as
the finite sum of the actual stabilized decorated columns. -/
theorem bridge_eq_stabilized_sum (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (A : StrataRealization C g₁ (Option S)) (B : StrataRealization C g₂ (Option T))
    (U : StrataRealization C (g₁ + g₂) (S ⊕ T))
    (hA : A.LegPsiCompatible P h₁) (hB : B.LegPsiCompatible P h₂)
    (hU : A.SeparatingCompatible B U F h₁ h₂) (u : Kˣ)
    (x : TautologicalStratum g₁ (Option S)) (y : TautologicalStratum g₂ (Option T)) :
    bridge P F h₁ h₂ u (A.map (StrataModule.basis x)) (B.map (StrataModule.basis y)) =
      ∑ k ∈ Finset.range (StableArity.dimension g₁ (Option S) + 1),
        ∑ l ∈ Finset.range (StableArity.dimension g₂ (Option T) + 1),
          ((↑(u⁻¹) : K) ^ (k+1) * (↑((-u)⁻¹) : K) ^ (l+1)) •
            U.map (StrataModule.basis (stabilized x y k l)) := by
  simp only [bridge, flag, Finset.mul_sum, sum_tmul, tmul_sum, map_sum, mul_smul_comm,
    smul_tmul_smul, map_smul, realize_stabilized P F h₁ h₂ A B U hA hB hU]
  exact Finset.sum_comm

/-- The contracted endpoint has one flag. Its map deformation normalization
contributes one Euler factor, giving total scalar Euler power g on this
vertex. Retained descendant powers keep their original marking labels. -/
def vertex (H : HodgeChernPolynomial C) (w : Fin 2 → Kˣ) (h : StableArity g (Option S))
    (states : S → K) (powers : S → ℕ) : C.H g (Option S) :=
  (((∏ s, states s) * (↑(∏ j, w j) : K) ^ g) • (tangentTwist H w).value g (Option S) h) *
    P.monomial g (Option S) h (fun s ↦ s.elim 0 powers)

section Surface

attribute [local instance] DivisionRing.toRatAlgebra

variable {X : SurfaceTarget} {n r : ℕ} (tables : Tables X n r) (i : Fin r) (d : ℕ+)
variable {C₀ : StableCurveCohomology Coefficient} (P₀ : PsiClasses C₀)
    {I₀ : StableCurveIntegration C₀} (F₀ : SeparatingPushforward C₀ I₀)
    (H₀ : HodgeChernPolynomial C₀)

/-- For a single non-loop wall, preserving the endpoint images forces the
decorated vertex permutation to be the identity, even if the two endpoint
genera and all other decorations agree. There is only one indexed edge. -/
theorem no_endpoint_symmetry {request : Request X n r} (ok : Accepts request tables)
    (σ : Equiv.Perm (Fin 2))
    (hσ : ∀ z, (FixedGraphSupport.singleCover tables i d false).image (σ z) =
      (FixedGraphSupport.singleCover tables i d false).image z) : σ = Equiv.refl _ := by
  have hinj : Function.Injective (FixedGraphSupport.singleCover tables i d false).image := by
    intro j k h
    fin_cases j <;> fin_cases k
    · rfl
    · exact ((ok.edge_endpoints i).1 h).elim
    · exact ((ok.edge_endpoints i).1 h.symm).elim
    · rfl
  exact Equiv.ext fun z ↦ hinj (hσ z)

/-- The contracted moving component of the specified positive cover produces
the unique edge between its original endpoints, in the same flag order. -/
theorem stabilized_incidence (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (k l : ℕ) (a : Fin 1) (j : Fin 2) :
    (stabilizedGraph h₁ h₂ k l).graph.endpoint a j =
      (FixedGraphSupport.singleCover tables i d false).endpoint a j := by
  fin_cases a
  fin_cases j <;> rfl

/-- Read the tangent units of one endpoint directly from the retained packet. -/
def tangentUnits (hn : ∀ p j, character (tables.tangent p j) ≠ 0) (p : Fin n) (j : Fin 2) :
    Coefficientˣ := Units.mk0 _ (hn p j)

/-- The outgoing character at the first flag is divided by the covering
degree. The other flag in this orientation is its negative. -/
def flagUnit (hw : character (tables.edges i).weight ≠ 0) : Coefficientˣ :=
  Units.mk0 (character (tables.edges i).weight / d.val)
    (div_ne_zero hw (Nat.cast_ne_zero.mpr d.ne_zero))

/-- The class contribution of the specified positive cover, carrying its full
curve vector. A singular edge is rejected by the original deformation
factor. The source has distinct fixed-point colours when the table is accepted.
The only finite symmetry left to divide out is the degree-d deck group. -/
def contribution? (hn : ∀ p j, character (tables.tangent p j) ≠ 0)
    (hw : character (tables.edges i).weight ≠ 0)
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (a : S ⊕ T → Fin n → Coefficient) (powers : S ⊕ T → ℕ) :
    Option (X.Curve × C₀.H (g₁ + g₂) (S ⊕ T)) :=
  let edge := tables.edges i
  let left := vertex P₀ H₀ (tangentUnits tables hn edge.source) h₁
    (fun s ↦ a (.inl s) edge.source) (fun s ↦ powers (.inl s))
  let right := vertex P₀ H₀ (tangentUnits tables hn edge.target) h₂
    (fun t ↦ a (.inr t) edge.target) (fun t ↦ powers (.inr t))
  if edge.source = edge.target then none else
  (SurfaceLocalizationEdge.atEdge? tables i d).map fun (factor : Coefficient) ↦
    ((FixedGraphSupport.singleCover tables i d false).degree,
      (factor / d.val) • bridge P₀ F₀ h₁ h₂ (flagUnit tables i d hw) left right)

/-- Integration of a successful coefficient query gives the two complete
vertex integrals multiplied by the checked moving factor and the single
deck denominator. The class coordinate is the covered wall in the full lattice. -/
theorem integrate_contribution {request : Request X n r} (ok : Accepts request tables)
    (hn : ∀ p j, character (tables.tangent p j) ≠ 0)
    (hw : character (tables.edges i).weight ≠ 0)
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (a : S ⊕ T → Fin n → Coefficient) (powers : S ⊕ T → ℕ) (factor : Coefficient)
    (hc : SurfaceLocalizationEdge.atEdge? tables i d = some factor) :
    let edge := tables.edges i
    let u := flagUnit tables i d hw
    let L := vertex P₀ H₀ (tangentUnits tables hn edge.source) h₁
      (fun s ↦ a (.inl s) edge.source) (fun s ↦ powers (.inl s))
    let R := vertex P₀ H₀ (tangentUnits tables hn edge.target) h₂
      (fun t ↦ a (.inr t) edge.target) (fun t ↦ powers (.inr t))
    (contribution? tables i d P₀ F₀ H₀ hn hw h₁ h₂ a powers).map
        (fun z ↦ (z.1, I₀.integrate _ _ (StableArity.separating h₁ h₂) z.2)) =
      some ((d : ℕ) • edge.curve, (factor / d.val) *
        (I₀.integrate g₁ (Option S) h₁ (L * flag P₀ h₁ none u) *
         I₀.integrate g₂ (Option T) h₂ (R * flag P₀ h₂ none (-u)))) := by
  dsimp only
  simp only [contribution?, (ok.edge_endpoints i).1, if_false, hc, Option.map_some,
    FixedGraphSupport.degree_singleCover,
    map_smul, smul_eq_mul, integrate_bridge]

/-- A successful edge evaluation already certifies the nonzero tangent needed
to construct the two flagged classes. -/
theorem weight_ne_zero_of_isSome (hf : (SurfaceLocalizationEdge.atEdge? tables i d).isSome) :
    character (tables.edges i).weight ≠ 0 := by
  classical
  intro hz
  simp only [SurfaceLocalizationEdge.atEdge?, SurfaceLocalizationEdge.factor?, hz, true_or,
    if_true, Option.isSome_none, Bool.false_eq_true] at hf

/-- Acceptance of both surface packets certifies all vertex tangent units,
including a possible exchange of the two directions in the curve table. -/
theorem vertex_weights_ne_zero {request : Request X n r} (ok : Accepts request tables)
    {state : StateSpaceCertificate.Tables n}
    (hs : StateSpaceCertificate.Accepts request.state state)
    (p : Fin n) (j : Fin 2) : character (tables.tangent p j) ≠ 0 := by
  have he := hs.euler_ne_zero p
  rw [hs.euler_eq, ok.state_euler] at he
  obtain h | h := ok.tangent_eq p
  · fin_cases j
    · change character (tables.tangent p 0) ≠ 0
      rw [h.1]
      exact left_ne_zero_of_mul he
    · change character (tables.tangent p 1) ≠ 0
      rw [h.2]
      exact right_ne_zero_of_mul he
  · fin_cases j
    · change character (tables.tangent p 0) ≠ 0
      rw [h.1]
      exact right_ne_zero_of_mul he
    · change character (tables.tangent p 1) ≠ 0
      rw [h.2]
      exact left_ne_zero_of_mul he

/-- Success for an accepted packet is determined by the moving-edge factor.
There are no further dimension, genus, or descendant-power restrictions. -/
theorem contribution_isSome {request : Request X n r} (ok : Accepts request tables)
    (hn : ∀ p j, character (tables.tangent p j) ≠ 0)
    (hw : character (tables.edges i).weight ≠ 0)
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (a : S ⊕ T → Fin n → Coefficient) (powers : S ⊕ T → ℕ) :
    (contribution? tables i d P₀ F₀ H₀ hn hw h₁ h₂ a powers).isSome =
      (SurfaceLocalizationEdge.atEdge? tables i d).isSome := by
  simp only [contribution?, (ok.edge_endpoints i).1, if_false, Option.isSome_map]

/-- A total unintegrated contribution, indexed by the accepted state and curve
tables and an available native moving-deformation factor. -/
def checkedContribution {request : Request X n r} (ok : Accepts request tables)
    {state : StateSpaceCertificate.Tables n}
    (hs : StateSpaceCertificate.Accepts request.state state)
    (hf : (SurfaceLocalizationEdge.atEdge? tables i d).isSome)
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (a : S ⊕ T → Fin n → Coefficient) (powers : S ⊕ T → ℕ) :
    X.Curve × C₀.H (g₁ + g₂) (S ⊕ T) :=
  (contribution? tables i d P₀ F₀ H₀ (vertex_weights_ne_zero tables ok hs)
    (weight_ne_zero_of_isSome tables i d hf) h₁ h₂ a powers).get
    (by rwa [contribution_isSome _ _ _ _ _ _ ok])

/-- The total API returns the same class and the same full curve coordinate
as the raw packet computation, prior to applying any functional. -/
theorem checked_eq {request : Request X n r} (ok : Accepts request tables)
    {state : StateSpaceCertificate.Tables n}
    (hs : StateSpaceCertificate.Accepts request.state state)
    (hf : (SurfaceLocalizationEdge.atEdge? tables i d).isSome)
    (h₁ : StableArity g₁ (Option S)) (h₂ : StableArity g₂ (Option T))
    (a : S ⊕ T → Fin n → Coefficient) (powers : S ⊕ T → ℕ) :
    let edge := tables.edges i
    let u := flagUnit tables i d (weight_ne_zero_of_isSome tables i d hf)
    let w := tangentUnits tables (vertex_weights_ne_zero tables ok hs)
    let L := vertex P₀ H₀ (w edge.source) h₁ (fun s ↦ a (.inl s) edge.source)
      (fun s ↦ powers (.inl s))
    let R := vertex P₀ H₀ (w edge.target) h₂ (fun t ↦ a (.inr t) edge.target)
      (fun t ↦ powers (.inr t))
    checkedContribution tables i d P₀ F₀ H₀ ok hs hf h₁ h₂ a powers =
      ((d : ℕ) • edge.curve, ((SurfaceLocalizationEdge.atEdge? tables i d).get hf / d.val) •
        bridge P₀ F₀ h₁ h₂ u L R) := by
  dsimp only
  apply Option.some.inj
  conv_lhs =>
    rw [checkedContribution, Option.some_get, contribution?, if_neg (ok.edge_endpoints i).1]
  conv_lhs => enter [2]; rw [← Option.some_get hf]
  rw [Option.map_some, FixedGraphSupport.degree_singleCover]

end Surface

end AxiomaticGW.GKM.StableBridgeLocalization
