/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GeneratorGraphProjection

/-! # Comparing two energy windows at a common generator

Only the constant and chosen generator components of the moving frame,
jet and marked states enter the comparison. At order two the translated
unit is forced by the two positive loop coefficients.
-/

public section
namespace AxiomaticGW.GKM.GeneratorProjection

open GiventalGraphAction
open SmallQuantumGeneratorComparison (generator)
open BlowupQuantumIdempotents (Direction)

variable (X : SurfaceTarget) (K : Type*) [CommRing K] [Algebra ℚ K] (d : Direction X)
    {E F N M : ℕ} (hb : generator X d ∈ X.effective.bounded E)
    (hb' : generator X d ∈ X.effective.bounded F)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g h g' h' : ι → NovikovSeries X.effective K}
    {R R' : ℕ → Matrix ι ι (NovikovSeries X.effective K)}
    {T T' : ℕ → ι → NovikovSeries X.effective K}
    (jet : GiventalNovikovJet.Certified X.effective E N g h R T)
    (jet' : GiventalNovikovJet.Certified X.effective F M g' h' R' T')
    {S : Type} [Fintype S] {genus : ℕ} {C : StableCurveCohomology K}

local notation "ε" => extract X K d

/-- Two finite packets have equal realized graph classes at a retained
generator if their extracted data agree through the stable dimension,
with one extra coefficient for forgetting a translated marking. -/
theorem graphClass_agree (st : StableArity genus S)
    (hN : StableArity.dimension genus S ≤ N) (hM : StableArity.dimension genus S ≤ M)
    (hg : ∀ i, ε (g i) = ε (g' i)) (hh : ∀ i, ε (h i) = ε (h' i))
    (hR : ∀ n ≤ StableArity.dimension genus S, (R n).map ε = (R' n).map ε)
    (hT : ∀ n ≤ StableArity.dimension genus S + 1,
      (fun i ↦ ε (T n i)) = (fun i ↦ ε (T' n i)))
    (Z : StrataRealization C genus S) (a a' : S → ι → NovikovSeries X.effective K)
    (ha : ∀ s i, ε (a s i) = ε (a' s i)) :
    GiventalNovikovGraphAction.graphClass jet (generator X d) hb genus Z a =
      GiventalNovikovGraphAction.graphClass jet' (generator X d) hb' genus Z a' := by
  rw [graphClass X K d hb jet, graphClass X K d hb' jet',
    show (fun s i ↦ ε (a s i)) = (fun s i ↦ ε (a' s i)) from funext fun s ↦ funext (ha s)]
  apply Factors.graphClass_congr _ _ _ _ st hN hM Z
  intro G hd
  apply congrArg TrivSqZeroExt.snd
  unfold Factors.coefficient
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨hv, hs, hj⟩ := jet_bounds G
  have hv' (v) := translation_congr (c v) (G.kappaPower v)
    (fun n hn ↦ hT n (hn.trans (Nat.add_le_add_right ((hv v).trans hd) 1)))
  have hl (s j) := congrFun (congrFun (hR _ ((hs s).trans hd)) j) (c (G.graph.legVertex s))
  have he (j) := GiventalMetricEdge.of_agree (g := fun i ↦ ε (g' i)) (e := fun i ↦ ε (h' i))
    (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
    (fun n hn ↦ hR n (hn.trans ((hj j).trans hd)))
    (c (G.graph.endpoint j 0)) (c (G.graph.endpoint j 1))
  simp only [Matrix.map_apply] at hl
  simp only [Factors.colored, factors, hg, hh, hv', hl, he]

include hb jet in
private theorem normalization :
    (R 0).map ε = 1 ∧ (∀ i, ε (T 0 i) = 0) ∧ (∀ i, ε (T 1 i) = 0) := by
  let φ := GiventalNovikovEdge.project (K := K) X.effective E
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    have h₀ := congrFun (congrFun (GiventalNovikovEdge.normalized jet) i) j
    simpa only [Matrix.map_apply, Matrix.one_apply, project_mk,
      apply_ite (project X K d hb), map_one, map_zero] using congrArg (project X K d hb) h₀
  · intro i
    have h₀ : φ (T 0 i) = φ 0 :=
      (GiventalNovikovJet.quotient_eq_iff X.effective E _ _).mpr (jet.translation_zero i)
    simpa only [φ, project_mk, map_zero] using congrArg (project X K d hb) h₀
  · intro i
    have h₁ : φ (T 1 i) = 0 := by
      simpa only [GiventalNovikovGraphAction.leg_zero, Pi.one_apply, map_one, if_true,
        add_eq_right] using GiventalUnitTranslation.unit_leg jet 0 (Nat.zero_le _) i
    simpa only [φ, project_mk, map_zero] using congrArg (project X K d hb) h₁

/-- At order two the metric and moving inputs, together with the linear and
quadratic loop matrices, determine the graph class at this generator.
The two energy bounds can be different. -/
theorem graphClass_agree_two
    (jet : GiventalNovikovJet.Certified X.effective E 2 g h R T)
    (jet' : GiventalNovikovJet.Certified X.effective F 2 g' h' R' T')
    (st : StableArity genus S) (hd : StableArity.dimension genus S ≤ 2)
    (hg : ∀ i, ε (g i) = ε (g' i)) (hh : ∀ i, ε (h i) = ε (h' i))
    (hL : (R 1).map ε = (R' 1).map ε) (hQ : (R 2).map ε = (R' 2).map ε)
    (Z : StrataRealization C genus S) (a a' : S → ι → NovikovSeries X.effective K)
    (ha : ∀ s i, ε (a s i) = ε (a' s i)) :
    GiventalNovikovGraphAction.graphClass jet (generator X d) hb genus Z a =
      GiventalNovikovGraphAction.graphClass jet' (generator X d) hb' genus Z a' := by
  obtain ⟨r, t₀, t₁⟩ := normalization X K d hb jet
  obtain ⟨r', t₀', t₁'⟩ := normalization X K d hb' jet'
  refine graphClass_agree X K d hb hb' jet jet' st hd hd hg hh ?_ ?_ Z a a' ha
  · intro n hn
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
    · exact r.trans r'.symm
    · exact hL
    · exact hQ
  · intro n hn
    funext i
    rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl | rfl
    · exact (t₀ i).trans (t₀' i).symm
    · exact (t₁ i).trans (t₁' i).symm
    · rw [translation_two X K d hb jet (by decide), translation_two X K d hb' jet' (by decide)]
      exact Finset.sum_congr rfl fun j _ ↦ congrFun (congrFun hL i) j
    · rw [translation_three X K d hb jet le_rfl, translation_three X K d hb' jet' le_rfl, hL, hQ]

end AxiomaticGW.GKM.GeneratorProjection
