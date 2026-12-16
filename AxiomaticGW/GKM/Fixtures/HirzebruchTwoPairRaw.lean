/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSupport

/-! # Ordered source expansion for two elliptic markings on the exceptional double

The first flag varies slowest at each vertex. The first vertex varies
slowest in a product of vertices. Keep the rational four-point factors
at slots eight and eighteen, including their constant terms.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients

/-- Moving weights after removing the smoothing series of elliptic
vertices and of the four-pointed rational vertices. The contribution
of a stable three-pointed rational vertex includes its flag constants. -/
def moving (w t : Coefficient) : Fin 20 → Coefficient :=
  let e := w*t
  let f := -w*(t+w)
  let l := -1/w^2
  let d := 4*(t+w/2)/w^4 * e / 2
  let k := l^2*e*f
  let c := l^2*e^2
  ![d*(-w/2), d, d, d/(-w/2),
    k*w/(-2*w), k*w/w^2, k/(-2*w),
    k*w/w^2, k*w, k/w^2,
    k/(-2*w), k/w^2, k/(-2*w)/w,
    c*w^2/2, c*(-w), c*(-w), c, c,
    k/2/(-2*w), k/2/w^4]

/-- The two ordered restrictions distinguish the split placements. -/
def images (p q : Fin 4) : Fin 20 → Fin 4 × Fin 4 :=
  ![(p,p), (p,q), (q,p), (q,q),
    (p,p), (p,q), (p,p), (q,p), (q,q), (q,p), (p,p), (p,q), (p,p),
    (p,p), (p,q), (q,p), (q,q), (q,q), (p,p), (p,q)]

/-- Recover the insertion images from the actual labels of the producer. -/
theorem images_incidence : ∀ (r : Bool) (i : Fin 20),
    let ends := images (if r then 3 else 1) (if r then 1 else 3) i
    ((incidence r i).1.filter (fun v ↦ decide (1 ∈ v.2.2))).map (·.2.1) = [ends.1.val] ∧
    ((incidence r i).1.filter (fun v ↦ decide (2 ∈ v.2.2))).map (·.2.1) = [ends.2.val] := by
  decide +kernel

/-- Constant smoothing denominators. The eighth slot has one elliptic
flag of weight w and two rational flags of weight -w. -/
def denominator (w : Coefficient) : Fin 20 → Coefficient :=
  ![w/2, w/2, w/2, w/2, w, w, w, w, w^3, w, w, w, w,
    w^2, w^2, w^2, w^2, w^2, w^2, 1]

/-- Profiles at a single unweighted vertex. -/
def localPowers (g valence marks : ℕ) : List (ℕ × List ℕ) :=
  let n := marks + valence
  if g = 0 then
    if n < 3 then [(0, [])] else (profiles valence (n-3)).map fun z ↦ (0, z)
  else
    [0, 1].flatMap fun h ↦ (profiles valence (n-h)).map fun z ↦ (h, z)

/-- All stable powers and the empty list at unstable vertices. Valence
counts edges with multiplicity, including both branches of a cycle. -/
def orders (r : Bool) (i : Fin 20) : List (ℕ × List (List ℕ)) :=
  let graph := incidence r i
  let vertices := graph.1.zipIdx
  vertices.foldr (fun v rest ↦
    let valence := (graph.2.filter fun e ↦ decide (v.2 = e.1 ∨ v.2 = e.2.1)).length
    (localPowers v.1.1 valence v.1.2.2.length).flatMap fun z ↦
      rest.map fun t ↦ (z.1 + t.1, z.2 :: t.2)) [(0, [])]

/-- The rational center in slot eight is opposite the elliptic end.
All other positive flag powers live at the distinguished image. -/
def sign (i : Fin 20) (flags : List (List ℕ)) : ℕ :=
  if i = 8 then ((flags.take 2).flatten.sum % 2) else 0

/-- The Hodge and ordered smoothing coefficients prior to any integration. -/
def expansion (r : Bool) (w t : Coefficient) (i : Fin 20) :
    List (ℕ × List (List ℕ) × Coefficient) :=
  (orders r i).map fun (h, flags) ↦
    let z := if i.val < 4 then w/2 else w
    (h, flags, moving w t i / denominator w i * (-(w+t)/(w*t))^h *
      (-1)^sign i flags / z^flags.flatten.sum)

/-- Ordered source terms with one list of powers per vertex. -/
abbrev Raw := Bool → Fin 20 → List (ℕ × List (List ℕ) × Coefficient)

/-- The fundamental term of each source expansion before stabilization. -/
def leading (terms : Raw) (r : Bool) (i : Fin 20) : Coefficient :=
  ((terms r i).headD (0, [], 0)).2.2

private theorem initial : ∀ r i, let t := (orders r i).headD (0, [])
    (orders r i).head? = some t ∧ t.1 = 0 ∧ sign i t.2 = 0 ∧ t.2.flatten.sum = 0 := by
  decide +kernel

/-- Recover exactly the moving coefficient of each labelled row. -/
theorem leading_eq (terms : Raw)
    (hr : ∀ r i, terms r i = expansion r (wallWeight r) (transverse r) i)
    (r : Bool) (i : Fin 20) :
    leading terms r i * denominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i := by
  have nz : denominator (wallWeight r) i ≠ 0 := by
    have hw : (wallWeight r : Coefficient) ≠ 0 := Units.ne_zero _
    fin_cases i <;> simp +decide [denominator, hw]
  obtain ⟨hh, hz, hs, ht⟩ := initial r i
  rw [leading, hr, expansion, List.headD_eq_head?_getD, List.head?_map, hh]
  simp only [Option.map_some, Option.getD_some, hz, hs, ht, pow_zero, mul_one, div_one,
    div_mul_cancel₀ _ nz]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
