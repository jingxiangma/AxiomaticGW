import higher.Base

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

private def slot : SurfaceBasisLabel X → Fin 5
  | .unit => 0
  | .hyperplane => 1
  | .exceptional i => if i = 0 then 2 else 3
  | .point => 4

/-- Full effective coordinates, then input, then raised output. -/
private def weights (b : X.Curve) : Fin 5 → Fin 5 → ℚ :=
  match b 0, b 1, b 2 with
  | 0, 0, 1 => ![![0, -1, 1, 1, -2], ![0, 1, -1, -1, 1], ![0, 1, -1, -1, 1], ![0, 1, -1, -1, 1], ![0, 0, 0, 0, 0]]
  | 0, 1, 0 => ![![0, 0, 0, -1, -2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, -1], ![0, 0, 0, 0, 0]]
  | 1, 0, 0 => ![![0, 0, -1, 0, -2], ![0, 0, 0, 0, 0], ![0, 0, -1, 0, -1], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 0, 0, 2 => ![![0, 3/4, -3/4, -3/4, 1/2], ![0, -1/2, 1/2, 1/2, -1/4], ![0, -1/2, 1/2, 1/2, -1/4], ![0, -1/2, 1/2, 1/2, -1/4], ![0, 0, 0, 0, 0]]
  | 0, 1, 1 => ![![-1, -2, 0, 1, -1], ![1, 0, 1, 0, -1], ![1, 1, 0, 0, 1], ![0, -1, 1, 1, -1], ![0, 1, -1, 0, 1]]
  | 0, 2, 0 => ![![0, 0, 0, 3/4, 1/2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1/2, 1/4], ![0, 0, 0, 0, 0]]
  | 1, 0, 1 => ![![-1, -2, 1, 0, -1], ![1, 0, 0, 1, -1], ![0, -1, 1, 1, -1], ![1, 1, 0, 0, 1], ![0, 1, 0, -1, 1]]
  | 1, 1, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 2, 0, 0 => ![![0, 0, 3/4, 0, 1/2], ![0, 0, 0, 0, 0], ![0, 0, 1/2, 0, 1/4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 0, 0, 3 => ![![0, -11/36, 11/36, 11/36, -13/108], ![0, 1/6, -1/6, -1/6, 1/18], ![0, 1/6, -1/6, -1/6, 1/18], ![0, 1/6, -1/6, -1/6, 1/18], ![0, 0, 0, 0, 0]]
  | 0, 1, 2 => ![![0, -2, 2, 3/4, -5/4], ![0, 1, -1, -1/2, 1/2], ![0, 1, -1, -1/2, 1/2], ![0, 1, -1, -1/2, 1/2], ![0, 0, 0, 0, 0]]
  | 0, 2, 1 => ![![0, -5/4, 5/4, -3/4, -5/4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, -1/2, 1/2, -1/2, -1/2], ![0, 0, 0, 0, 0]]
  | 0, 3, 0 => ![![0, 0, 0, -11/36, -13/108], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1/6, -1/18], ![0, 0, 0, 0, 0]]
  | 1, 0, 2 => ![![0, -2, 3/4, 2, -5/4], ![0, 1, -1/2, -1, 1/2], ![0, 1, -1/2, -1, 1/2], ![0, 1, -1/2, -1, 1/2], ![0, 0, 0, 0, 0]]
  | 1, 1, 1 => ![![-1, -3, 2, 2, 0], ![-1, -2, 0, 0, -3], ![-1, -2, 1, 0, -2], ![-1, -2, 0, 1, -2], ![1, 1, 0, 0, 1]]
  | 1, 2, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 2, 0, 1 => ![![0, -5/4, -3/4, 5/4, -5/4], ![0, 0, 0, 0, 0], ![0, -1/2, -1/2, 1/2, -1/2], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 2, 1, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 3, 0, 0 => ![![0, 0, -11/36, 0, -13/108], ![0, 0, 0, 0, 0], ![0, 0, -1/6, 0, -1/18], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 0, 0, 4 => ![![0, 25/288, -25/288, -25/288, 7/288], ![0, -1/24, 1/24, 1/24, -1/96], ![0, -1/24, 1/24, 1/24, -1/96], ![0, -1/24, 1/24, 1/24, -1/96], ![0, 0, 0, 0, 0]]
  | 0, 1, 3 => ![![0, 1/2, -1/2, -11/36, 7/36], ![0, -1/4, 1/4, 1/6, -1/12], ![0, -1/4, 1/4, 1/6, -1/12], ![0, -1/4, 1/4, 1/6, -1/12], ![0, 0, 0, 0, 0]]
  | 0, 2, 2 => ![![-5/4, -5/4, 1/2, 3/8, -7/16], ![1/2, -1/2, 3/4, 0, -3/8], ![1/2, 3/4, -1/2, 0, 3/8], ![0, -3/4, 3/4, 1/4, -3/8], ![0, 1/2, -1/2, 0, 1/4]]
  | 0, 3, 1 => ![![0, 7/36, -7/36, 11/36, 7/36], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 1/12, -1/12, 1/6, 1/12], ![0, 0, 0, 0, 0]]
  | 0, 4, 0 => ![![0, 0, 0, 25/288, 7/288], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1/24, 1/96], ![0, 0, 0, 0, 0]]
  | 1, 0, 3 => ![![0, 1/2, -11/36, -1/2, 7/36], ![0, -1/4, 1/6, 1/4, -1/12], ![0, -1/4, 1/6, 1/4, -1/12], ![0, -1/4, 1/6, 1/4, -1/12], ![0, 0, 0, 0, 0]]
  | 1, 1, 2 => ![![-2, 0, -1, -1, 1], ![0, -3, 2, 2, -2], ![1, 0, 1, 0, 0], ![1, 0, 0, 1, 0], ![1, 2, -1, -1, 1]]
  | 1, 2, 1 => ![![-5/4, -3/4, 0, -1/2, -3/4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![-1/2, -1/4, 0, -1/4, -1/4], ![0, 0, 0, 0, 0]]
  | 1, 3, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 2, 0, 2 => ![![-5/4, -5/4, 3/8, 1/2, -7/16], ![1/2, -1/2, 0, 3/4, -3/8], ![0, -3/4, 1/4, 3/4, -3/8], ![1/2, 3/4, 0, -1/2, 3/8], ![0, 1/2, 0, -1/2, 1/4]]
  | 2, 1, 1 => ![![-5/4, -3/4, -1/2, 0, -3/4], ![0, 0, 0, 0, 0], ![-1/2, -1/4, -1/4, 0, -1/4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 2, 2, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 3, 0, 1 => ![![0, 7/36, 11/36, -7/36, 7/36], ![0, 0, 0, 0, 0], ![0, 1/12, 1/6, -1/12, 1/12], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 3, 1, 0 => ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | 4, 0, 0 => ![![0, 0, 25/288, 0, 7/288], ![0, 0, 0, 0, 0], ![0, 0, 1/24, 0, 1/96], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]]
  | _, _, _ => 0

def cal (n : ℕ) (b : X.Curve) : Matrix (SurfaceBasisLabel X) (SurfaceBasisLabel X) ℚ :=
  fun i j ↦ if n + j.codimension = X.effective.energy b + i.codimension then
    weights b (slot j) (slot i) else 0

private theorem closed : ∀ b ∈ window, ∀ s ∈ X.positiveTailSplittings b, s.2 ∈ window := by
  decide +kernel

private theorem first : ∀ b ∈ window, ∀ i j, firstCalibrationMatrix X b i j = cal 1 b i j := by
  decide +kernel

/-- One step between consecutive positive coefficients, at a retained class. -/
def step (n : Fin 5) (b : X.Curve) : Prop :=
  ∀ i j, ((X.effective.energy b : ℚ)⁻¹ •
    ((∑ s ∈ X.positiveTailSplittings b, anticanonicalPrimaryMatrix X s.1 * cal (n.val+1) s.2) -
      cal (n.val+1) b * anticanonicalCupMatrix X)) i j = cal (n.val+2) b i j

theorem agrees (hs : ∀ n, ∀ b ∈ window, step n b)
    (n : ℕ) (hn : n < 6) (b : X.Curve) (hb : b ∈ window) :
    reconstructedCalibrationMatrix X (n+1) b = cal (n+1) b := by
  induction n generalizing b with
  | zero => exact Matrix.ext (first b hb)
  | succ n ih =>
    have hz : b ≠ 0 := (by decide +kernel : ∀ c ∈ window, c ≠ 0) b hb
    rw [reconstructedCalibrationMatrix, if_neg hz, ih (by omega) b hb]
    have h : (∑ s ∈ X.positiveTailSplittings b,
        anticanonicalPrimaryMatrix X s.1 * reconstructedCalibrationMatrix X (n+1) s.2) =
        ∑ s ∈ X.positiveTailSplittings b, anticanonicalPrimaryMatrix X s.1 * cal (n+1) s.2 := by
      apply Finset.sum_congr rfl
      intro s hx
      rw [ih (by omega) _ (closed b hb s hx)]
    rw [h]
    exact Matrix.ext (hs ⟨n, by omega⟩ b hb)

theorem mixed (hs : ∀ n, ∀ b ∈ window, step n b)
    (b : X.Curve) (hb : b ∈ window) (a : SurfaceBasisLabel X)
    (n : ℕ) (hn : n ≤ 6) (row : List (ℚ × Fin 175))
    (ht : oneMarkingTerms cal b a n 0 = pairExpression key row) :
    queryValue? 0 (⟨2, b, [⟨a, n⟩]⟩ : SurfaceQuery X) =
      some (row.map fun t ↦ t.1 * ancestorValueWith terminals (key t.2)).sum := by
  have transfer (m e : ℕ) (hm : m ≤ 6) :
      oneMarkingTerms (reconstructedCalibrationMatrix X) b a m e =
        oneMarkingTerms cal b a m e := by
    induction m generalizing e with
    | zero => rfl
    | succ m ih =>
      simp only [oneMarkingTerms]
      rw [ih _ (by omega)]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun s h ↦ ?_)
      rw [agrees hs m (by omega) _ (closed b hb s h)]
  rw [← queryValueWith?_eq_of_table 0 _ terminals (fun s _ ↦ terminals_eq s) _ le_rfl,
    queryValueWith?_oneMarking, transfer n 0 hn, ht, eval_pairExpression]

end AxiomaticGW.BlowupTwoHigherNumbers
