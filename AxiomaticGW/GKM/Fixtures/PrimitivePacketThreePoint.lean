/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveNovikovFrame
public import AxiomaticGW.GKM.Fixtures.PrimitivePacketOrdinary
public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuarticTFT
public import AxiomaticGW.GKM.GiventalThreePoint
public import AxiomaticGW.Tautological.LowGenus
public import AxiomaticGW.Surfaces.GenusZeroReconstruction

/-! # Three-point comparison in the first positive energy window

On the three-point rational curve only the moving topological vertex contributes.
Extracting the full curve coordinate in the square-zero window computes its
coefficient from the native cubic in the original ordered surface basis.
At degree zero the same action pairs the transported product with the third
input. These two computations give all ancestor specializations needed for
three-point descendants with at most one cotangent at each marking.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveNovikovWindow
open EquivariantCoefficients FirstOrderFixedPoints Matrix EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index)
open GenusTwoPrimitiveQuartic (model model_three toricBasis three)
open SmallQuantumGeneratorComparison (tensor state)

variable (X : SurfaceTarget) (d : Fin (count X)) (i j k : Index X)

theorem curve_mem : curve X d ∈ X.effective.bounded (bound X) := by
  rw [bounded_frame]
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ d))

private theorem extract_three :
    extract X Coefficient (∑ l, seriesNorm X l *
      (forwardSeries X l i * forwardSeries X l j * forwardSeries X l k)) =
    restrictDirections X Coefficient (three X i j k) := by
  have h := model_three X i j k
  rw [model, FirstOrderTFT.omega] at h
  simp only [pow_zero, mul_one, Fin.prod_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons] at h
  have er (a) : extract X Coefficient (representative X Coefficient a) =
      restrictDirections X Coefficient a :=
    extract_extend X Coefficient _
  rw [← h]
  simp only [map_sum, map_mul, seriesNorm, forwardSeries, er, SemisimpleCalibration.request_eq]
  apply Finset.sum_congr rfl
  intro l _
  have hf (r : Index X) := congrFun (forward_col X r) l
  simp only [col_apply] at hf
  rw [hf, hf, hf]

/-- The full primitive graph class in the ordered toric basis, with the
normalization of the fundamental class still visible. -/
theorem surface_three_point {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 0 (Fin 3)) :
    (frame X).surfaceClass (certified X) (curve X d) (curve_mem X d) 0 Z
      ![Pi.single i 1, Pi.single j 1, Pi.single k 1] =
    tensor x y X (direction X d) i j k •
      Z.map (StrataModule.basis (.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [GiventalNovikovFrame.Certified.surfaceClass, GiventalNovikovGraphAction.threePoint]
  apply congrArg (fun t : Coefficient ↦ t • Z.map (StrataModule.basis
    (.fundamental 0 (Fin 3) StableArity.zero_fin_three)))
  simp only [Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons, Matrix.mulVec_single_one, col_apply]
  exact congrFun (congrArg TrivSqZeroExt.snd (extract_three X i j k)) d

/-- The constant Novikov coefficient uses the actual toric cup product,
paired with the third input using the full equivariant metric. -/
theorem surface_three_point_zero {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 0 (Fin 3)) (hb : 0 ∈ X.effective.bounded (bound X)) :
    (frame X).surfaceClass (certified X) 0 hb 0 Z
      ![Pi.single i 1, Pi.single j 1, Pi.single k 1] =
    (∑ l, (tables X).products i j l * (tables X).metric l k) •
      Z.map (StrataModule.basis (.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [GiventalNovikovFrame.Certified.surfaceClass, GiventalNovikovGraphAction.threePoint]
  apply congrArg (fun t : Coefficient ↦ t • Z.map (StrataModule.basis
    (.fundamental 0 (Fin 3) StableArity.zero_fin_three)))
  simp only [Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons, Matrix.mulVec_single_one, col_apply]
  refine (congrArg TrivSqZeroExt.fst (extract_three X i j k)).trans ?_
  let b := (request X).restrictions
  change pairing (request X).euler (b.col i * b.col j) (b.col k) = _
  dsimp only [b]
  have h := accepted X
  rw [← h.euler_eq, ← h.restrictions_eq, ← h.products_eq, h.metric_eq]
  have met (l : Index X) :
      ((tables X).restrictions.transpose * diagonal (fun p ↦ ((tables X).euler p)⁻¹) *
        (tables X).restrictions) l k =
      ∑ r, (tables X).restrictions r l * ((tables X).euler r)⁻¹ * (tables X).restrictions r k := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, transpose_apply]
  simp only [pairing, mulVec, dotProduct, col_apply, met, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem classical_three : ∀ a b c : Index X,
    (∑ l, (request X).ordinaryProducts a b l * (request X).ordinaryMetric l c) =
      SurfaceGenusZero.primaryValue X 0 {state X a, state X b, state X c} := by
  cases X <;> decide +kernel

private theorem volume_three {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C} (G : PointTarget.GenusZeroPsiFormula P I) :
    I.integrate 0 (Fin 3) StableArity.zero_fin_three 1 = 1 := by
  have h := G.formula 3 StableArity.zero_fin_three (fun _ ↦ 0)
  simpa only [PointTarget.intersectionNumber_of_stable P I 0 (Fin 3) StableArity.zero_fin_three,
    PsiClasses.monomial_zero, PointTarget.genusZeroPsiValue_zero_three, map_one] using h

/-- The three-point curve has dimension zero. Its connected degree-zero algebra
and normalized volume determine the entire class from its integral. -/
theorem three_point_class {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C} (D : ConnectedDegreeZero C)
    (G : PointTarget.GenusZeroPsiFormula P I) (z : C.H 0 (Fin 3)) :
    z = I.integrate 0 (Fin 3) StableArity.zero_fin_three z • (1 : C.H 0 (Fin 3)) := by
  induction z using DirectSum.Decomposition.inductionOn (C.H 0 (Fin 3)).degree with
  | zero => rw [map_zero, zero_smul]
  | @homogeneous m a =>
    cases m with
    | zero =>
      let e := D.degreeZeroEquiv 0 (Fin 3) StableArity.zero_fin_three
      have hs := e.symm.commutes (e a)
      rw [Algebra.algebraMap_self_apply, e.symm_apply_apply] at hs
      have ha : (a : C.H 0 (Fin 3)) = algebraMap Coefficient (C.H 0 (Fin 3)) (e a) :=
        congrArg Subtype.val hs
      rw [ha, Algebra.algebraMap_eq_smul_one, map_smul, volume_three G, smul_eq_mul, mul_one]
    | succ m =>
      rw [C.eq_zero_of_dimension_lt _ _ StableArity.zero_fin_three _ _ a.property
        (by rw [StableArity.dimension_zero_fin_three]; exact Nat.succ_pos m), map_zero, zero_smul]
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]

open SmallQuantumGeneratorData

private theorem tensor_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b : A) :
    f (tensor a b X (direction X d) i j k) = tensor (f a) (f b) X (direction X d) i j k := by
  cases X
  · change f (plane a b d i j k) = plane (f a) (f b) d i j k
    unfold plane
    split <;> simp only [map_zero, map_one, map_neg, map_add, map_mul, map_ofNat]
  · change f (SmallQuantumGeneratorData.one a b 0 i j k) =
      SmallQuantumGeneratorData.one (f a) (f b) 0 i j k
    unfold SmallQuantumGeneratorData.one
    split <;> simp only [map_zero, map_neg, map_one, map_add, map_mul, map_pow, map_ofNat]
  · change f (two a b d i j k) = two (f a) (f b) d i j k
    unfold two
    split <;> simp only [map_zero, map_one, map_neg]

/-- Only the complete tensor is specialized. The value at the ordinary origin
agrees with the independently reconstructed genus-zero invariant. -/
theorem three_point_specializes :
    Specializes (tensor x y X (direction X d) i j k)
      (SurfaceGenusZero.primaryValue X (curve X d) {state X i, state X j, state X k}) := by
  let p : Polynomial := tensor (MvPolynomial.X 0) (MvPolynomial.X 1) X (direction X d) i j k
  have hp : tensor x y X (direction X d) i j k = embed p :=
    (tensor_map X d i j k embed _ _).symm
  have hz : atZero p = tensor (0 : ℚ) 0 X (direction X d) i j k := by
    rw [show atZero p = _ from tensor_map X d i j k atZero (MvPolynomial.X 0) (MvPolynomial.X 1)]
    simp only [atZero, MvPolynomial.eval₂Hom_X', Pi.zero_apply]
  rw [curve, ← SmallQuantumGeneratorComparison.ordinary_replay, ← hz]
  exact specializes_of_eq_polynomial p hp

/-- Every three-point ancestor surviving the dimension bound is a regular
tensor, including the degree-zero coefficient needed by the tail reduction. -/
theorem three_point_ancestor_specializes {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} {P : PsiClasses C} (G : PointTarget.GenusZeroPsiFormula P I)
    (Z : StrataRealization C 0 (Fin 3))
    (hf : Z.map (StrataModule.basis (.fundamental _ _ StableArity.zero_fin_three)) = 1)
    (b : X.Curve) (hb : b ∈ X.effective.bounded (bound X)) (a : Fin 3 → Index X) :
    Specializes (PacketDescendant.ancestor (frame X) (certified X) StableArity.zero_fin_three
      Z P I b hb (fun _ ↦ 0) (fun s ↦ Pi.single (a s) 1))
      (SurfaceGenusZero.primaryValue X b {state X (a 0), state X (a 1), state X (a 2)}) := by
  have lifts :
      (fun s l ↦ NovikovSeries.C X.effective ((Pi.single (a s) 1 : Index X → Coefficient) l)) =
      ![Pi.single (a 0) 1, Pi.single (a 1) 1, Pi.single (a 2) 1] := by
    funext s l
    have H (r : Index X) : NovikovSeries.C X.effective ((Pi.single r 1 : Index X → Coefficient) l) =
        (Pi.single r 1 : Index X → NovikovSeries X.effective Coefficient) l := by
      by_cases h : l = r
      · subst l
        rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
    fin_cases s <;> exact H _
  rw [PacketDescendant.ancestor, lifts, PsiClasses.monomial_zero, mul_one]
  have mem := hb
  rw [bounded_frame, Finset.mem_insert, Finset.mem_image] at mem
  rcases mem with rfl | ⟨r, _, rfl⟩
  · rw [surface_three_point_zero, hf, map_smul, volume_three G, smul_eq_mul, mul_one,
      ← classical_three]
    exact EquivariantCoefficients.Specializes.sum _ _ _ fun l _ ↦
      ((accepted X).products_specialize _ _ l).mul ((accepted X).metric_specializes l _)
  · rw [surface_three_point, hf, map_smul, volume_three G, smul_eq_mul, mul_one]
    exact three_point_specializes X r _ _ _

/-- Transfer the ordinary comparison to the requested marked stable-map invariant.
The geometric inputs are the surface identification, divisor and string laws,
the accepted WDVV exchange with its pullbacks, and the line and exceptional seeds. -/
theorem three_point_gw {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (P : PsiClasses C) (T : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M I) {Fdiv : ForgetfulPushforward C I}
    {Adiv : GWDivisorAxiom Ω Fdiv} {L : DescendantDivisorLaw M I Adiv}
    (Hdiv : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible Adiv)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (H : GluingForgetfulCompatibility F N) (hsource : ∀ t, (WDVV.expression t).Compatible Z F N)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ a, (SurfaceSeed.exceptional a : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n t z, z ∈ (WDVV.expression t).addMarkings n → z.Compatible Z F N)
    (q : SurfaceQuery X)
    (hq : q = ⟨0, curve X d, [⟨state X i, 0⟩, ⟨state X j, 0⟩, ⟨state X k, 0⟩]⟩) :
    Specializes (tensor x y X (direction X d) i j k) (q.eval U) := by
  let a : Fin 3 → SurfaceBasisLabel X := ![state X i, state X j, state X k]
  have h := three_point_specializes X d i j k
  have labels : ({state X i, state X j, state X k} : Multiset (SurfaceBasisLabel X)) =
      (Finset.univ : Finset (Fin 3)).val.map a := by
    rw [show (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} by decide +kernel]
    rfl
  rw [SurfaceGenusZero.primaryValue_eq_eval Z I F N H hsource hboundary p hp Ω P T U laws
    Hdiv hpair hline hE houtput, labels, SurfacePrimary.eval_map,
    SurfacePrimary.invariant_relabel U 0 (curve X d) _ _
      (SurfaceAncestorKey.univOccurrences (Fin 3)).symm] at h
  subst q
  change EquivariantCoefficients.Specializes _ (U.invariant 0 (Fin 3) (curve X d)
    (fun s ↦ ([⟨state X i, 0⟩, ⟨state X j, 0⟩, ⟨state X k, 0⟩] :
      List (SurfaceInsertion X)).get s |>.psi)
    (fun s ↦ ([⟨state X i, 0⟩, ⟨state X j, 0⟩, ⟨state X k, 0⟩] :
      List (SurfaceInsertion X)).get s |>.label.value))
  convert h using 2 <;> funext s <;> fin_cases s <;> rfl

/-- In the first energy window the native tail operators and the moving graph
action give the ordinary three-point stable-map descendant. The three cotangent
powers may independently be zero or one. No comparison of ancestor values is
assumed. The rational-tail intersection law supplies the geometric correction. -/
theorem three_point_descendant {CE : StableCurveCohomology Coefficient}
    {IE : StableCurveIntegration CE} {PE : PsiClasses CE}
    (G : PointTarget.GenusZeroPsiFormula PE IE)
    (A : StrataRealization CE 0 (Fin 3))
    (hf : A.map (StrataModule.basis (.fundamental _ _ StableArity.zero_fin_three)) = 1)
    {C : StableCurveCohomology ℚ} {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory ℚ (SurfaceCohomology X.blowups) X.Curve X.effective C}
    {M : StableMapDescendants Ω} (U : UnstableDescendantConventions M I)
    (P : PsiClasses C) (T : SurfaceTheoryIdentification X Ω)
    (laws : DescendantStringDilatonLaws M I) {Fdiv : ForgetfulPushforward C I}
    {Adiv : GWDivisorAxiom Ω Fdiv} {L : DescendantDivisorLaw M I Adiv}
    (Hdiv : FullDescendantDivisorLaw U L) (hpair : T.DivisorPairingCompatible Adiv)
    (Z : ∀ g S, [Fintype S] → StrataRealization C g S)
    (F : SeparatingPushforward C I) (N : NonseparatingPushforward C I)
    (H : GluingForgetfulCompatibility F N) (hsource : ∀ t, (WDVV.expression t).Compatible Z F N)
    (hboundary : WDVV.BoundaryClassesEqual F)
    (p : RelationCertificate.Presentation 0 (Fin 4) 2 3) (hp : WDVV.AcceptsExchange p)
    (hline : (SurfaceSeed.line : SurfaceSeed X).query.eval U = 1)
    (hE : ∀ a, (SurfaceSeed.exceptional a : SurfaceSeed X).query.eval U = 1)
    (houtput : ∀ n t z, z ∈ (WDVV.expression t).addMarkings n → z.Compatible Z F N)
    {V : StableMapIntersection U} {St : StableMapStabilization V}
    (K : RationalTailIntersection V St P)
    (β : X.Curve) (hb : β ∈ X.effective.bounded (bound X)) (m : Fin 3 → ℕ)
    (a : Fin 3 → Index X → Coefficient) (v : Fin 3 → SurfaceCohomology X.blowups)
    (ha : ∀ s, PacketDescendant.StateSpecializes (a s) (PrimitivePacketTails.coordinates X (v s)))
    (hm : ∀ s, m s ≤ 1) :
    Specializes (PacketDescendant.descendant (frame X) (certified X) StableArity.zero_fin_three
      A PE IE (PrimitivePacketTails.calibration X)
      (by rw [StableArity.dimension_zero_fin_three]; decide) β hb m a)
      (M.invariant I 0 (Fin 3) StableArity.zero_fin_three β m v) := by
  refine PrimitivePacketOrdinary.ordinary_descendant X (frame X) (certified X)
    StableArity.zero_fin_three (by rw [StableArity.dimension_zero_fin_three]; decide)
    A PE IE Z F N H hsource hboundary p hp P T U laws Hdiv hpair hline hE houtput K
    ?_ β hb m a v ha hm
  intro b hmem e he r
  have he0 : e = (fun _ ↦ 0) := by
    rw [StableArity.dimension_zero_fin_three] at he
    funext s
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := e)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans he)
  subst e
  have h := three_point_ancestor_specializes X G A hf b hmem r
  have labels : ({state X (r 0), state X (r 1), state X (r 2)} : Multiset (SurfaceBasisLabel X)) =
      (Finset.univ : Finset (Fin 3)).val.map (fun s ↦ state X (r s)) := by
    rw [show (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} by decide +kernel]
    rfl
  rw [SurfaceGenusZero.primaryValue_eq_eval Z I F N H hsource hboundary p hp Ω P T U laws
    Hdiv hpair hline hE houtput, labels, SurfacePrimary.eval_map,
    SurfacePrimary.invariant_relabel U 0 b _ _ (SurfaceAncestorKey.univOccurrences (Fin 3)).symm,
    U.invariant_of_stable _ _ StableArity.zero_fin_three, M.invariant_zero] at h
  rw [GromovWittenTheory.ancestorInvariant_apply, PsiClasses.monomial_zero, mul_one]
  exact h

end AxiomaticGW.GKM.PrimitiveNovikovWindow
