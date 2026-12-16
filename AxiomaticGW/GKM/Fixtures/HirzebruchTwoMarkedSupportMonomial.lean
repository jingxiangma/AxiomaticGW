/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicContraction
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedRay

/-! # Wall support of the marked cubic contractions

Away from the exceptional wall all factors have zero coefficients at E
and 2E. Only these two degrees enter the constancy statement.
An edge crossing into the wall kills its kernel. Connectedness therefore
restricts positive exceptional contributions to colorings entirely on
the wall. If the leg vanishes there too, no coloring contributes.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSupportMonomial

open HirzebruchTwoMarkedCubicContraction (monomial count)
open HirzebruchTwoMarkedRay

/-- Retain sufficient conditions for constancy and vanishing separately.
The latter propagates even when the other factor is unrestricted. -/
private structure Bound (f : Series) (p q : Prop) : Prop where
  fixed : p → Constant f
  zero : q → Vanish f

private theorem Bound.mul {f g : Series} {p q r s : Prop}
    (a : Bound f p q) (b : Bound g r s) :
    Bound (f * g) (p ∧ r) (q ∨ s) where
  fixed h := Constant.mul (a.fixed h.1) (b.fixed h.2)
  zero h := h.elim (fun x ↦ Vanish.mul_right (a.zero x) g)
    (fun x ↦ Vanish.mul_left f (b.zero x))

private theorem Bound.finish {f : Series} {p q : Prop} (a : Bound f p q) (h : p ∨ q) :
    Constant f :=
  h.elim a.fixed (fun x ↦ Vanish.constant (a.zero x))

variable (v : Fin 4 → ℕ → ℕ → ℕ → ℕ → Series)
    (l : ℕ → Fin 4 → Series) (e : ℕ → ℕ → Fin 4 → Fin 4 → Series)
    (hv : ∀ i g m n p, m + 2 * n + 3 * p ≤ 3 → ¬ Wall i → Constant (v i g m n p))
    (hl : ∀ n i, n ≤ 3 → ¬ Wall i → Constant (l n i))
    (hlw : ∀ n i, n ≤ 3 → Wall i → Vanish (l n i))
    (he : ∀ p q i j, p + q ≤ 2 → ¬ Wall i → ¬ Wall j → Constant (e p q i j))
    (hew : ∀ p q i j, p + q ≤ 2 → ¬ (Wall i ↔ Wall j) → Vanish (e p q i j))
    (i j k : Fin 4) (d : Fin 49)

include hv hl he hew

private theorem supported
    (h : Wall i ∧ (1 < count d → Wall j) ∧ (2 < count d → Wall k) →
      ∀ n t, n ≤ 3 → Wall t → Vanish (l n t)) :
    Constant (monomial v l e i j k d) := by
  have vertex (i g m n p) (h : m + 2 * n + 3 * p ≤ 3) :
      Bound (v i g m n p) (¬ Wall i) False := ⟨hv i g m n p h, False.elim⟩
  have leg (n t) (hn : n ≤ 3) : Bound (l n t) (¬ Wall t)
      ((Wall i ∧ (1 < count d → Wall j) ∧ (2 < count d → Wall k)) ∧ Wall t) :=
    ⟨hl n t hn, fun a ↦ h a.1 n t hn a.2⟩
  have edge (p q i j) (h : p + q ≤ 2) :
      Bound (e p q i j) (¬ Wall i ∧ ¬ Wall j) (¬ (Wall i ↔ Wall j)) :=
    ⟨fun h' ↦ he p q i j h h'.1 h'.2, hew p q i j h⟩
  have one : Bound 1 True False := ⟨fun _ ↦ constant_one, False.elim⟩
  -- Reconstruct the two conditions from the factors before checking connectedness.
  fin_cases d <;> apply Bound.finish
  all_goals
    repeat' first
      | apply Bound.mul
      | exact one
      | apply vertex <;> decide
      | apply leg <;> decide
      | apply edge <;> decide
  all_goals
    clear * -
    simp +decide only
    grind only

include hlw in
/-- When the leg vanishes on the wall, every coloring has zero
coefficients at E and 2E. -/
theorem constant : Constant (monomial v l e i j k d) :=
  supported v l e hv hl he hew i j k d (fun _ ↦ hlw)

/-- For arbitrary legs on the wall, it suffices that one color used
in the graph lies off the wall. Unused color slots are ignored. -/
theorem constant_off
    (hoff : ¬ (Wall i ∧ (1 < count d → Wall j) ∧ (2 < count d → Wall k))) :
    Constant (monomial v l e i j k d) :=
  supported v l e hv hl he hew i j k d (fun h ↦ (hoff h).elim)

end AxiomaticGW.GKM.HirzebruchTwoMarkedSupportMonomial
