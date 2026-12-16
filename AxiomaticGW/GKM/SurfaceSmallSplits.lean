/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceEllipticTailSewing
public import AxiomaticGW.GKM.SurfaceFivePointSewing
public import AxiomaticGW.GKM.SurfaceFourPointCut
public import AxiomaticGW.GKM.SurfaceSeparatingRelabel
public import AxiomaticGW.GKM.SurfaceSeparatingSwap
public import AxiomaticGW.GKM.SurfaceSmallSplitGeometry

/-! # Separating gluing through dimension two

Stability leaves three shapes. Each can be ordered and labelled to match
the given marked sets, without changing the curve coefficient or the
truncation order of the certified graph sum.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction

open GiventalNovikovJet GiventalNovikovEdge
open GiventalSmallSplits (Geometry cases_of_dimension_le_two)
open GiventalEllipticTwoFrame (handleStable)
open GiventalFivePointLabels (main)
open StableArity (zero_option_fin_two)

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
    {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}
    {S U : Type} [Fintype S] [Fintype U]
    (c : Certified D E n g h R T) (hn : 1 ≤ n) (β : B) (hb : β ∈ D.bounded E)
    {Z : ∀ g S, [Fintype S] → StrataRealization C g S} (G : Geometry Z)

/-- The symmetry factors of all the graphs use the same rational action. -/
local instance smallSplitsRat : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include G

include hn in
private theorem elliptic_on_family (a : Fin 0 ⊕ Fin 2 → ι → NovikovSeries D K) :
    C.separating 1 0 _ _ handleStable zero_option_fin_two
        (graphClass c β hb 1 (Z 1 (Fin 0 ⊕ Fin 2)) a) =
      separatingCut c β hb (Z 1 (Option (Fin 0))) (Z 0 (Option (Fin 2)))
        (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  have eq := ellipticTail_separating c hn β hb G.elliptic G.operations a
  rw [G.left, G.right] at eq
  simpa only [graphClass, GiventalGraphAction.Factors.graphClass, G.split_class] using eq

private theorem use_labels {i j : ℕ} (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (si : StableArity l (Option (Fin i))) (tj : StableArity r (Option (Fin j)))
    (hi : Fintype.card S = i) (hj : Fintype.card U = j)
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2)
    (sew : ∀ a, C.separating l r _ _ si tj (graphClass c β hb (l + r) (Z _ _) a) =
      separatingCut c β hb (Z l (Option (Fin i))) (Z r (Option (Fin j)))
        (a ∘ Sum.inl) (a ∘ Sum.inr)) (a : S ⊕ U → ι → NovikovSeries D K) :
    C.separating l r _ _ s t (graphClass c β hb (l + r) (Z _ _) a) =
      separatingCut c β hb (Z l (Option S)) (Z r (Option U)) (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  let e := (Fintype.equivFinOfCardEq hi).symm
  let f := (Fintype.equivFinOfCardEq hj).symm
  have dim := (StableArity.dimension_equiv (e.sumCongr f)).trans_le hd
  have small := (StableArity.dimension_separating si tj).trans_le dim
  exact separating_sewing_relabel c β hb _ _ _ _ si tj s t e f
    (G.relabel _ _ _ (by omega)) (G.relabel _ _ _ (by omega)) _ _
    (G.relabel _ _ _ dim) sew a

include hn in
/-- The entire graph class restricts to the ordered cut in every stable
separating configuration of ambient dimension at most two. -/
theorem separating_of_dimension_le_two (s : StableArity l (Option S))
    (t : StableArity r (Option U)) (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2)
    (a : S ⊕ U → ι → NovikovSeries D K) :
    C.separating l r _ _ s t (graphClass c β hb (l + r) (Z _ _) a) =
      separatingCut c β hb (Z l (Option S)) (Z r (Option U)) (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  rcases cases_of_dimension_le_two s t hd with
    ⟨rfl, rfl, hi, hj⟩ | ⟨rfl, rfl, hi, hj⟩ | ⟨rfl, rfl, hi, hj⟩ |
    ⟨rfl, rfl, hi, hj⟩ | ⟨rfl, rfl, hi, hj⟩
  · exact use_labels c β hb G s t zero_option_fin_two zero_option_fin_two hi hj hd
      (fourPoint_cut c β hb _ G.four_one _ G.five.rational_one) a
  · exact use_labels c β hb G s t main zero_option_fin_two hi hj hd
      (fivePoint_separating c hn β hb G.five) a
  · exact use_labels c β hb G s t zero_option_fin_two main hi hj hd
      (separating_sewing_swap c β hb main zero_option_fin_two (Z _ _) (Z _ _) _ _
        (G.relabel _ _ _ (by decide)) (fivePoint_separating c hn β hb G.five)) a
  · exact use_labels c β hb G s t handleStable zero_option_fin_two hi hj hd
      (elliptic_on_family c hn β hb G) a
  · exact use_labels c β hb G s t zero_option_fin_two handleStable hi hj hd
      (separating_sewing_swap c β hb handleStable zero_option_fin_two (Z _ _) (Z _ _) _ _
        (G.relabel _ _ _ (by decide)) (elliptic_on_family c hn β hb G)) a

end AxiomaticGW.GKM.GiventalNovikovGraphAction
