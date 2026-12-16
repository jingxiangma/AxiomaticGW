/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CharacterDegree
public import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport
public import AxiomaticGW.GKM.Fixtures.BlowupTwoExceptionalGraphSupport

/-! # The native hyperplane restriction on positive exceptional axes of the two-point blowup

At either marked endpoint, the chosen hyperplane lift restricts to the first character
on the first exceptional axis and to zero on the second. The first axis therefore uses
a degree-minus-two unit integral after the two hyperplane restrictions are factored out.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.BlowupTwoHigherExceptionalDivisorSupport
open EquivariantCoefficients ExceptionalMarkedGraphSupport ExceptionalAxisTransport
open CurveReplay.TwoBlowups renaming tables → bl2
open SurfaceFrames.TwoBlowups renaming request → frame

/-- Positive mixed exceptional classes have no connected marked graph, in either marking order. -/
theorem mixed (q : SurfaceQuery .blowupTwo) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hd : q.beta = ![a, b, 0]) (g : MarkedSupport bl2 q) : False :=
  (BlowupTwoExceptionalGraphSupport.mixed_isEmpty a b ha hb).false (hd ▸ g.1)

/-- On a positive pure axis each of two hyperplane markings has the same character restriction,
independently of its cotangent power or the vertex carrying it. -/
theorem hyperplanes (i : Fin 2) (d : ℕ+) (q : SurfaceQuery .blowupTwo)
    (hd : q.beta = (d : ℕ) • SurfaceTarget.blowupTwo.exceptionalCurve i)
    (hl : q.insertions.map SurfaceInsertion.label = [.hyperplane, .hyperplane])
    (g : MarkedSupport bl2 q) :
    insertionFactor q frame.restrictions g = (if i = 0 then x else 0)^2 := by
  obtain ⟨⟨v, e, G, hG⟩, mark⟩ := g
  have sides := (twoBlowups_class_iff i d G).mp (hG.trans hd)
  have at_vertex (w : Fin v) : frame.restrictions (G.image w) (stateIndex (.hyperplane :
      SurfaceBasisLabel .blowupTwo)) = if i = 0 then x else 0 := by
    have hr (p : Fin 2) := congrFun (twoBlowups_restrictions i p)
      (stateIndex (.hyperplane : SurfaceBasisLabel .blowupTwo))
    rcases OverEdge.image_eq_endpoint (t := exceptionalEdge i) (d := d) ⟨G, sides⟩ w with h | h
    · rw [h]
      exact hr 0
    · rw [h]
      exact hr 1
  have hlabel (j : Fin q.insertions.length) : (q.insertions.get j).label = .hyperplane := by
    have hm : (q.insertions.get j).label ∈ q.insertions.map SurfaceInsertion.label :=
      List.mem_map.mpr ⟨_, List.get_mem q.insertions j, rfl⟩
    rw [hl] at hm
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using hm
  have hn := congrArg List.length hl
  simp only [List.length_map, List.length_cons, List.length_nil] at hn
  simp only [insertionFactor, hlabel, at_vertex, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hn]

/-- For two hyperplanes on the first exceptional axis, the full graph sum is `x²` times the
sum with unit insertions. A regular unit sum of character degree minus two vanishes identically. -/
theorem first_axis_sum_zero (d : ℕ+) (q : SurfaceQuery .blowupTwo)
    (hd : q.beta = (d : ℕ) • SurfaceTarget.blowupTwo.exceptionalCurve 0)
    (hl : q.insertions.map SurfaceInsertion.label = [.hyperplane, .hyperplane])
    {ι : Type*} [Fintype ι] (g : ι → MarkedSupport bl2 q) (w : ι → Coefficient)
    (deg : CharacterDegree (-2) (∑ k, w k)) {c : ℚ} (reg : Specializes (∑ k, w k) c) :
    ∑ k, insertionFactor q frame.restrictions (g k) * w k = 0 := by
  simp only [hyperplanes 0 d q hd hl, ↓reduceIte, ← Finset.mul_sum,
    deg.negative_regular (by decide) reg, mul_zero]

end AxiomaticGW.GKM.BlowupTwoHigherExceptionalDivisorSupport
