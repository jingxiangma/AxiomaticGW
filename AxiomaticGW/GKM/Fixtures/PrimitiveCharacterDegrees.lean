/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.GenusTwoPrimitiveQuarticReduction
public import AxiomaticGW.GKM.Fixtures.SurfaceCharacterDegrees

/-! # Equivariant virtual dimensions at primitive degree

The inverse Euler classes, marked restrictions and flag characters are
graded before summing the fixed loci. The genus-two one-marked virtual
dimension is the anticanonical degree plus two.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PrimitiveCharacterDegrees

open EquivariantCoefficients EquivariantCalibrationReplay
open BlowupQuantumIdempotents (Index Direction)
open SemisimpleCalibration (presentation)
open SurfaceCharacterDegrees (weight)

private theorem nat_degree (n : ℕ) : CharacterDegree 0 (n : Coefficient) := by
  simpa only [Rat.cast_natCast] using CharacterDegree.rational (n : ℚ)

private theorem int_degree (n : ℤ) : CharacterDegree 0 (n : Coefficient) := by
  simpa only [Rat.cast_intCast] using CharacterDegree.rational (n : ℚ)

/-- The two torus weights of a lattice character both carry complex degree one. -/
theorem character (u : Fin 2 → ℤ) : CharacterDegree 1 (CurveConventionCertificate.character u) :=
  ((int_degree (u 0)).mul CharacterDegree.first).add
    ((int_degree (u 1)).mul CharacterDegree.second)

theorem tangentSum (X : SurfaceTarget) (i : Index X) :
    CharacterDegree 1 ((request X).tangentSum i) := by
  rw [(EllipticClassicalDiagonal.tangent_frame X i).1]
  apply CharacterDegree.add <;> cases X <;> exact character _

/-- Degree of the actual cubic wall coefficient for each full primitive curve. -/
theorem wallWeight (X : SurfaceTarget) (d : Direction X) (t : Fin 3) :
    CharacterDegree (-2 - energy X d) ((presentation X).weights d t) := by
  have hx := CharacterDegree.first
  have hy := CharacterDegree.second
  have hxy := hx.sub hy
  have h1 : CharacterDegree 0 (1 : Coefficient) := by simpa only [Nat.cast_one] using nat_degree 1
  cases X <;> fin_cases d <;> fin_cases t
  all_goals simp only [energy, EquivariantCalibrationData.Plane.energy,
    EquivariantCalibrationData.OneBlowup.energy, EquivariantCalibrationData.TwoBlowups.energy,
    presentation, PlaneQuantumPairs.presentation, PlaneQuantumPairs.weights,
    BlowupQuantumIdempotents.OneBlowup.presentation, BlowupQuantumIdempotents.OneBlowup.weights,
    BlowupQuantumIdempotents.TwoBlowups.presentation, BlowupQuantumIdempotents.TwoBlowups.weights,
    Matrix.of_apply]
  all_goals first
    | exact CharacterDegree.zero _
    | exact h1.neg.div ((hx.mul (hy.pow 3)).mul hxy)
    | exact h1.div (((hx.pow 3).mul hy).mul hxy)
    | exact h1.neg.div ((hx.mul hy).mul (hxy.pow 3))
    | exact h1.neg.div (hxy.pow 3)
    | exact h1.div ((hy.pow 3).mul hxy)
    | exact h1.neg.div ((hx.pow 3).mul hxy)
    | exact h1.neg.div (hy.pow 3)
    | exact h1.neg.div (hx.pow 3)

private theorem scale_nat {c : Coefficient} {k : ℤ} (h : CharacterDegree k c) (n : ℕ) :
    CharacterDegree k ((n : Coefficient) * c) := by
  simpa only [zero_add] using (nat_degree n).mul h

private theorem over_nat {c : Coefficient} {k : ℤ} (h : CharacterDegree k c) (n : ℕ) :
    CharacterDegree k (c / n) := by
  simpa only [sub_zero] using h.div (nat_degree n)

/-- Each term of the endpoint Hodge polynomial has degree four. -/
private theorem endpoint {e s w : Coefficient}
    (he : CharacterDegree 2 e) (hs : CharacterDegree 1 s) (hw : CharacterDegree 1 w) :
    CharacterDegree 4 (GenusTwoPrimitiveHigh.endpoint e s w) := by
  unfold GenusTwoPrimitiveHigh.endpoint
  simp only [mul_assoc]
  exact over_nat ((((scale_nat (he.pow 2) 5).sub (scale_nat (he.mul (hs.mul hw)) 12)).add
    (scale_nat ((hs.pow 2).mul (hw.pow 2)) 7)).sub (scale_nat (hs.mul (hw.pow 3)) 2)) 5760

private theorem topWall {α el er bl br : Coefficient} {a k : ℤ}
    (hα : CharacterDegree a α) (hel : CharacterDegree 2 el) (her : CharacterDegree 2 er)
    (hl : CharacterDegree k bl) (hr : CharacterDegree k br) :
    CharacterDegree (a + (k + 4)) (GenusTwoPrimitiveQuartic.topWall α el er bl br) := by
  apply hα.mul
  exact ((hr.sub hl).mul ((hel.pow 2).add (her.pow 2))).add
    (scale_nat ((hr.mul (her.pow 2)).sub (hl.mul (hel.pow 2))) 2)

private theorem quarticWall {α w el sl er sr bl br : Coefficient} {a k : ℤ}
    (hα : CharacterDegree a α) (hw : CharacterDegree 1 w)
    (hel : CharacterDegree 2 el) (hsl : CharacterDegree 1 sl)
    (her : CharacterDegree 2 er) (hsr : CharacterDegree 1 sr)
    (hl : CharacterDegree k bl) (hr : CharacterDegree k br) :
    CharacterDegree (a + (k + 4))
      (GenusTwoPrimitiveQuartic.wallValue α w el sl er sr bl br) := by
  unfold GenusTwoPrimitiveQuartic.wallValue
  apply (over_nat (topWall hα hel her hl hr) 1152).add
  apply over_nat
  apply hα.mul
  have h₁ := (((scale_nat hw 12).neg.mul (hr.sub hl)).mul ((hel.mul hsl).sub (her.mul hsr)))
  have h₂ := (scale_nat (hw.pow 2) 7).mul ((hr.mul (hsl.pow 2)).sub (hl.mul (hsr.pow 2)))
  have h₃ := (scale_nat (hw.pow 3) 2).mul ((hr.mul hsl).add (hl.mul hsr))
  simp only [Nat.cast_ofNat] at h₁ h₂ h₃
  apply CharacterDegree.sub
  · apply CharacterDegree.add
    · simpa only [neg_mul, show 1 + k + (2 + 1) = k + 4 by omega] using h₁
    · convert h₂ using 1
      omega
  · convert h₃ using 1
    omega

/-- The fourth-descendant formula has insertion degree minus virtual dimension,
including contributions that vanish only after ordinary specialization. -/
theorem quartic (X : SurfaceTarget) (d : Direction X) (j : Index X) :
    CharacterDegree (weight X j + 4 - (energy X d + 2 : ℤ))
      (GenusTwoPrimitiveQuartic.value X d j) := by
  rw [GenusTwoPrimitiveQuartic.value_walls]
  apply CharacterDegree.sum
  intro t _
  split_ifs
  · let p := (presentation X).pairs t
    have h := quarticWall (wallWeight X d t) (character ((PrimitiveCalibrationEdges.fan X).edges
      (PrimitiveCalibrationEdges.wall X t)).weight)
      (SurfaceCharacterDegrees.euler X p.left) (tangentSum X p.left)
      (SurfaceCharacterDegrees.euler X p.right) (tangentSum X p.right)
      (SurfaceCharacterDegrees.restrictions X p.left j)
      (SurfaceCharacterDegrees.restrictions X p.right j)
    convert h using 1 <;> first | omega | rfl
  · exact CharacterDegree.zero _

private theorem highWall {E w el sl er sr bl br : Coefficient} {a k : ℤ}
    (hE : CharacterDegree a E) (hw : CharacterDegree 1 w)
    (hel : CharacterDegree 2 el) (hsl : CharacterDegree 1 sl)
    (her : CharacterDegree 2 er) (hsr : CharacterDegree 1 sr)
    (hl : CharacterDegree k bl) (hr : CharacterDegree k br) (m : ℕ) :
    CharacterDegree (a + (k + m + 4))
      (GenusTwoPrimitiveHigh.highWall E w el sl er sr bl br m) := by
  unfold GenusTwoPrimitiveHigh.highWall
  apply hE.mul
  apply CharacterDegree.sub
  · have h₁ := (hr.mul (hw.pow m)).mul (endpoint hel hsl hw)
    have h₂ := (hl.mul (hw.neg.pow m)).mul (endpoint her hsr hw.neg)
    simpa only [mul_one] using h₁.add h₂
  · have hz := (CharacterDegree.zero 1).pow m
    have h := over_nat (hz.mul ((hl.mul (hel.pow 2)).add (hr.mul (her.pow 2)))) 1152
    simp only [Nat.cast_ofNat, mul_one] at h
    convert h using 1
    omega

/-- The same virtual dimension holds at every higher descendant power, including
the coincident endpoint terms in the first power of this family. -/
theorem high (X : SurfaceTarget) (d : Direction X) (m : ℕ) (j : Index X) :
    CharacterDegree (weight X j + (m + 5 : ℕ) - (energy X d + 2 : ℤ))
      (GenusTwoPrimitiveHigh.value X d m j) := by
  rw [GenusTwoPrimitiveHigh.value_walls]
  apply CharacterDegree.sum
  intro t _
  split_ifs
  · let p := (presentation X).pairs t
    have hw := character ((PrimitiveCalibrationEdges.fan X).edges
      (PrimitiveCalibrationEdges.wall X t)).weight
    have h := highWall ((wallWeight X d t).mul hw) hw
      (SurfaceCharacterDegrees.euler X p.left) (tangentSum X p.left)
      (SurfaceCharacterDegrees.euler X p.right) (tangentSum X p.right)
      (SurfaceCharacterDegrees.restrictions X p.left j)
      (SurfaceCharacterDegrees.restrictions X p.right j) m
    convert h using 1 <;> first | omega | rfl
  · exact CharacterDegree.zero _

end AxiomaticGW.GKM.PrimitiveCharacterDegrees
