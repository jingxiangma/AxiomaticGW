/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphSum
public import AxiomaticGW.GKM.GiventalNovikovEdge

/-! # Curve coefficients of the semisimple stable-graph action

Multiply all vertex, leg and edge factors in the finite-energy Novikov algebra.
Taking the requested curve coefficient afterwards includes every distribution
of its full class, even when the diagonal metric and marked states move.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open GiventalGraphAction GiventalNovikovJet GiventalNovikovEdge
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}

/-- Extract a retained coefficient from any representative in the finite-energy quotient. -/
def coeffAt (β : {b // b ∈ D.bounded E}) (x : Coefficients D K E) : K :=
  (Ideal.Quotient.mk_surjective x).choose β.val

omit [DecidableEq B] in
/-- Every representative gives exactly the same coefficient at the requested class. -/
theorem coeffAt_project (β : {b // b ∈ D.bounded E}) (f : NovikovSeries D K) :
    coeffAt β (project D E f) = f β.val :=
  (quotient_eq_iff D E _ f).mp (Ideal.Quotient.mk_surjective (project D E f)).choose_spec β.1 β.2

variable [Algebra ℚ K] {g h : ι → NovikovSeries D K}
    {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The moving idempotent norms, inverse legs, translation and two-flag sewing
over the finite-energy ring. Marked states can themselves depend on the curve class. -/
def factors (c : Certified D E N g h R T) :
    Factors N (Coefficients D K E) ι (ι → NovikovSeries D K) where
  vertex i genus κ := project D E (g i) * project D E (h i) ^ genus *
    translation (fun n j ↦ project D E (T n j)) i κ
  leg p i a := ∑ j, inverseLeg D E g h R p i j * project D E (a j)
  edge := GiventalNovikovEdge.edge D E g h R
  swap := flag_symmetry c

variable {S : Type} [Fintype S] {C : StableCurveCohomology K}

/-- The class-valued graph sum in one specified effective curve class. -/
def graphClass (c : Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (genus : ℕ) (Z : StrataRealization C genus S) (a : S → ι → NovikovSeries D K) :
    C.H genus S :=
  (factors c).graphClass (coeffAt ⟨β, hβ⟩) genus Z a

/-- The coefficient of a decorated graph of codimension at most `p` uses the
metric on the retained energy window, the loop through `p`, and translation
through `p + 1`. Its ambient stable dimension can be larger. -/
theorem coefficient_agree {M : ℕ} {g' h' : ι → NovikovSeries D K}
    {R' : ℕ → Matrix ι ι (NovikovSeries D K)} {T' : ℕ → ι → NovikovSeries D K}
    (c : Certified D E N g h R T) (c' : Certified D E M g' h' R' T')
    {p : ℕ} (hg : ∀ i b, b ∈ D.bounded E → g i b = g' i b)
    (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ n ≤ p, ∀ i j b, b ∈ D.bounded E → R n i j b = R' n i j b)
    (hT : ∀ n ≤ p + 1, ∀ i b, b ∈ D.bounded E → T n i b = T' n i b)
    (G : DecoratedStableGraph S) (hd : G.codimension ≤ p) (a : S → ι → NovikovSeries D K) :
    (factors c).coefficient G a = (factors c').coefficient G a := by
  have eg (i) := (quotient_eq_iff D E _ _).mpr (hg i)
  have eh (i) := (quotient_eq_iff D E _ _).mpr (hh i)
  change ∀ i, project D E (g i) = project D E (g' i) at eg
  change ∀ i, project D E (h i) = project D E (h' i) at eh
  have er (n) (hn : n ≤ p) :
      (R n).map (project D E) = (R' n).map (project D E) := by
    funext i j
    exact (quotient_eq_iff D E _ _).mpr (hR n hn i j)
  have et (n) (hn : n ≤ p + 1) :
      (fun i ↦ project D E (T n i)) = fun i ↦ project D E (T' n i) :=
    funext fun i ↦ (quotient_eq_iff D E _ _).mpr (hT n hn i)
  unfold Factors.coefficient
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro color _
  obtain ⟨hv, hs, hj⟩ := jet_bounds G
  have ht (v) := translation_congr (color v) (G.kappaPower v)
    (fun n hn ↦ et n (by have := hv v; omega))
  have hl (s j) := congrFun (congrFun (er _ ((hs s).trans hd)) j) (color (G.graph.legVertex s))
  have he (j) := GiventalMetricEdge.of_agree
    (g := fun i ↦ project D E (g' i)) (e := fun i ↦ project D E (h' i))
    (G.halfEdgePsiPower j 0) (G.halfEdgePsiPower j 1)
    (fun n hn ↦ er n (hn.trans ((hj j).trans hd)))
    (color (G.graph.endpoint j 0)) (color (G.graph.endpoint j 1))
  simp only [Matrix.map_apply] at hl
  simp only [Factors.colored, factors, inverseLeg, GiventalNovikovEdge.edge, eg, eh, ht, hl, he]

/-- Extending the moving calibration beyond the reported energy window and stable dimension
preserves the class. Every equality below concerns an entry of the actual input packet. -/
theorem graphClass_independent {M : ℕ} {g' h' : ι → NovikovSeries D K}
    {R' : ℕ → Matrix ι ι (NovikovSeries D K)} {T' : ℕ → ι → NovikovSeries D K}
    (c : Certified D E N g h R T) (c' : Certified D E M g' h' R' T')
    (β : B) (hβ : β ∈ D.bounded E) {genus : ℕ} (st : StableArity genus S)
    (hN : StableArity.dimension genus S ≤ N) (hM : StableArity.dimension genus S ≤ M)
    (hg : ∀ i b, b ∈ D.bounded E → g i b = g' i b) (hh : ∀ i b, b ∈ D.bounded E → h i b = h' i b)
    (hR : ∀ n ≤ StableArity.dimension genus S, ∀ i j b, b ∈ D.bounded E → R n i j b = R' n i j b)
    (hT : ∀ n ≤ StableArity.dimension genus S + 1, ∀ i b, b ∈ D.bounded E → T n i b = T' n i b)
    (Z : StrataRealization C genus S) (a : S → ι → NovikovSeries D K) :
    graphClass c β hβ genus Z a = graphClass c' β hβ genus Z a := by
  apply Factors.graphClass_congr _ _ _ _ st hN hM Z a
  intro G hd
  exact congrArg (coeffAt ⟨β, hβ⟩) (coefficient_agree c c' hg hh hR hT G hd a)

end AxiomaticGW.GKM.GiventalNovikovGraphAction
