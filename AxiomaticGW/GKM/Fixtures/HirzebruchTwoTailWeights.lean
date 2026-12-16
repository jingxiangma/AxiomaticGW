/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllTails
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailSupport
public import AxiomaticGW.GKM.Fixtures.PrimitiveCalibrationPowers

/-! # Genus-zero localization weights at twice the exceptional curve

The first label attaches to the elliptic component. The second label has
cotangent power n. Vertex and edge factors are evaluated before pairing the
two labels in fixed coordinates, with the seven slots of `TwoPoint.incidence`.
This is an algebraic calculation with the localization conventions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoPoint
open EquivariantCoefficients
open SurfaceLocalizationVertex (factor?)
open PrimitiveCalibrationPowers (vertex_factors)

local notation "K" => Coefficient
local notation "M" => Matrix (Fin 4) (Fin 4) Coefficient

variable (seed : ↥GenusTwoVertexHodgeReduction.seeds → ℚ)

private theorem edge_one (w t : K) (hw : w ≠ 0) :
    SurfaceLocalizationEdge.factor? 1 w t (-1) = some (-1 / w^2) := by
  have h : SurfaceLocalizationEdge.normal? w t (-1) = some 1 := by
    change SurfaceLocalizationEdge.normal? w t (Int.negSucc 0) = _
    simp only [SurfaceLocalizationEdge.normal?, Fin.prod_univ_zero]
  simp [SurfaceLocalizationEdge.factor?, hw, h]

private theorem edge_two (w t : K) (hw : w ≠ 0) :
    SurfaceLocalizationEdge.factor? 2 w t (-1) = some (4*(t+w/2)/w^4) := by
  have h : SurfaceLocalizationEdge.normal? (w/2) t (Int.negSucc 1) = some (t+w/2) := by
    simp [SurfaceLocalizationEdge.normal?]
  change SurfaceLocalizationEdge.normal? (w/2) t (-2) = some (t+w/2) at h
  norm_num [SurfaceLocalizationEdge.factor?, hw, h, Nat.factorial]
  field_simp
  ring

private theorem center_empty (w t : K) (hw : w ≠ 0) (ht : t ≠ 0) :
    factor? seed 0 [] w t [w, w] = some ((w+w)⁻¹ / (w*t)) := by
  have h : w + w ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hw
  simp [factor?, hw, ht, hw.symm, h]

private theorem center_one (w t : K) (hw : w ≠ 0) (ht : t ≠ 0) (n : ℕ) :
    factor? seed 0 [n] w t [w, w] = some (0^n / (w*t*w^2)) := by
  cases n <;> simp [factor?, hw, ht, hw.symm, RationalLocalizationVertex.closed,
    Fin.sum_univ_succ, Fin.prod_univ_succ]
  field_simp

private theorem center_two (w t : K) (hw : w ≠ 0) (ht : t ≠ 0) (n : ℕ) :
    factor? seed 0 [0, n] w t [w, w] =
      some (2*0^n/(w*t*w^3) + if n = 1 then 1/(w*t*w^2) else 0) := by
  match n with
  | 0 | 1 | _+2 =>
    simp [factor?, hw, ht, hw.symm, RationalLocalizationVertex.closed,
      Fin.sum_univ_succ, Fin.prod_univ_succ] <;> field_simp <;> ring

/-- Evaluate all products using the surface edge and vertex APIs. The first
two slots divide by the deck group. The last divides by the interchange of
the two unmarked leaves. The normalization contributes one Euler class per flag. -/
def native? (n : ℕ) (w t : K) : Option (Fin 7 → K) := do
  let l ← SurfaceLocalizationEdge.factor? 1 w t (-1)
  let d ← SurfaceLocalizationEdge.factor? 2 w t (-1)
  let a ← factor? seed 0 [0] w t [w/2]
  let b ← factor? seed 0 [n] (-w) (t+w) [-(w/2)]
  let c ← factor? seed 0 [0,n] w t [w/2]
  let z ← factor? seed 0 [] (-w) (t+w) [-(w/2)]
  let root ← factor? seed 0 [] w t [w,w]
  let node ← factor? seed 0 [0] w t [w,w]
  let mark ← factor? seed 0 [n] w t [w,w]
  let both ← factor? seed 0 [0,n] w t [w,w]
  let leaf ← factor? seed 0 [] (-w) (t+w) [-w]
  let leaf₁ ← factor? seed 0 [0] (-w) (t+w) [-w]
  let leaf₂ ← factor? seed 0 [n] (-w) (t+w) [-w]
  let together ← factor? seed 0 [0,n] (-w) (t+w) [-w]
  let e := w*t
  let f := (-w)*(t+w)
  let double := d*e*f/2
  let chain := l^2*e^2*f^2
  return ![double*a*b, double*c*z, chain*node*leaf₂*leaf, chain*mark*leaf₁*leaf,
    chain*root*leaf₁*leaf₂, chain*root*together*leaf, chain*both*leaf^2/2]

/-- The seven signed placement weights. Terms with 0^n survive only in the
primary. The extra term at n = 1 is the four-pointed center integral. -/
def weights (n : ℕ) (w t : K) : Fin 7 → K :=
  let d := 4*(t+w/2)/w^4
  let a := w*t/w^5
  ![d/2*(w/2)^n, -(d/2)*0^n, -a*w^n, -a*0^n, a/2*w^n, a/2*0^n,
    a*0^n + if n = 1 then w*t/(2*w^4) else 0]

/-- At each valid oriented wall the native factor product succeeds and gives
the displayed seven coefficients. The genus-two seed argument is unused. -/
theorem native_eq (n : ℕ) (w t : K) (hw : w ≠ 0) (ht : t ≠ 0) (hs : t + w ≠ 0) :
    native? seed n w t = some (weights n w t) := by
  have hh : w/2 ≠ 0 := div_ne_zero hw (by norm_num)
  have da := vertex_factors seed w t (w/2) hw ht hh 0 n
  have db := vertex_factors seed (-w) (t+w) (-(w/2)) (neg_ne_zero.mpr hw) hs
    (neg_ne_zero.mpr hh) n 0
  have s := vertex_factors seed (-w) (t+w) (-w) (neg_ne_zero.mpr hw) hs (neg_ne_zero.mpr hw)
  simp only [native?, edge_one w t hw, edge_two w t hw, da.2.1, db.2.1, da.2.2, db.1,
    center_empty seed w t hw ht, center_one seed w t hw ht, center_two seed w t hw ht,
    (s 0 n).1, (s 0 n).2.1, (s n 0).2.1, (s 0 n).2.2, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, neg_neg, pow_zero]
  apply congrArg some
  funext i
  have h2 : w + w ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) hw
  fin_cases i <;> simp [weights]
  all_goals try split_ifs
  all_goals field_simp [hw, ht, hs, h2] <;> ring

/-- The ordered pair of insertion images for each slot of the support inventory. -/
def endpoints (reverse : Bool) : Fin 7 → Fin 4 × Fin 4 :=
  let p := if reverse then 3 else 1
  let q := if reverse then 1 else 3
  ![(p,q), (p,p), (p,q), (q,p), (q,q), (q,q), (p,p)]

/-- Recover the two ordered endpoints from the actual one-based labels. -/
theorem endpoints_incidence : ∀ (b : Bool) (s : Fin 7),
    ((incidence b s).1.filter (fun v ↦ decide (1 ∈ v.2.2))).map (·.2.1) =
        [(endpoints b s).1.val] ∧
    ((incidence b s).1.filter (fun v ↦ decide (2 ∈ v.2.2))).map (·.2.1) =
        [(endpoints b s).2.val] := by
  decide +kernel

/-- Contract all placements against the two ordered fixed-point projectors. -/
def contract (forward backward : Fin 7 → K) : M := fun i j ↦
  ∑ b : Bool, ∑ s : Fin 7, if endpoints b s = (i,j) then
    (if b then backward else forward) s else 0

private theorem contract_block (a b : Fin 7 → K) : contract a b =
    wallBlock (a 1 + a 6 + b 4 + b 5) (a 0 + a 2 + b 3)
      (b 0 + b 2 + a 3) (b 1 + b 6 + a 4 + a 5) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [contract, Fin.sum_univ_succ, endpoints, wallBlock,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

/-- The fourteen graph weights with both indices down. -/
def paired (n : ℕ) : M :=
  contract (weights n (x-y) y) (weights n (y-x) x)

/-- The paired two-point sum agrees with the all-order calibration, including
the primary cancellation and the four-pointed center at power one. -/
theorem paired_eq (n : ℕ) : paired n = doubleFixed n := by
  rw [paired, contract_block]
  cases n with
  | zero =>
    have zero : wallBlock 0 0 0 0 = 0 := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [doubleFixed, ← zero]
    congr 1 <;> simp [weights] <;>
      field_simp [x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring
  | succ n =>
    rw [doubleFixed]
    congr 1 <;>
      simp [weights, sameWeight, oppositeWeight, div_eq_mul_inv] <;> ring

open CurveReplay.OneBlowup (tables)
open CurveConventionCertificate (character)

/-- Use the imported tangent pairs in both orientations. Index 2 is the
exceptional wall selected by the full degree in `HirzebruchTwoWindow.wall`. -/
def pairedNative? (n : ℕ) : Option M := do
  let a := tables.edges 2
  if a.source ≠ 1 ∨ a.target ≠ 3 ∨ a.normalDegree ≠ -1 then none else
    let f ← native? seed n (character (tables.tangent a.source 0))
      (character (tables.tangent a.source 1))
    let r ← native? seed n (character (tables.tangent a.target 0))
      (character (tables.tangent a.target 1))
    return contract f r

/-- Both products succeed over the pinned fan and recover the paired matrix
without any geometric or localization hypothesis. -/
theorem pairedNative_eq (n : ℕ) : pairedNative? seed n = some (doubleFixed n) := by
  have hs : let a := tables.edges 2
      ¬(a.source ≠ 1 ∨ a.target ≠ 3 ∨ a.normalDegree ≠ -1) := by decide +kernel
  have h₁ : character (tables.tangent (tables.edges 2).source 0) = x-y := by
    change character ![1,-1] = _
    norm_num [character, sub_eq_add_neg]
  have h₂ : character (tables.tangent (tables.edges 2).source 1) = y := by
    change character ![0,1] = _
    norm_num [character]
  have h₃ : character (tables.tangent (tables.edges 2).target 0) = y-x := by
    change character ![-1,1] = _
    norm_num [character]
    ring
  have h₄ : character (tables.tangent (tables.edges 2).target 1) = x := by
    change character ![1,0] = _
    norm_num [character]
  have hx : y + (x-y) ≠ 0 := by rw [show y + (x-y) = x by ring]; exact x_ne_zero
  have hy : x + (y-x) ≠ 0 := by rw [show x + (y-x) = y by ring]; exact y_ne_zero
  simp only [pairedNative?, if_neg hs, h₁, h₂, h₃, h₄,
    native_eq seed n (x-y) y x_sub_y_ne_zero y_ne_zero hx,
    native_eq seed n (y-x) x y_sub_x_ne_zero x_ne_zero hy, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  exact congrArg some (paired_eq n)

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoPoint
