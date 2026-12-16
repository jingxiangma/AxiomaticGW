"""Emit sparse candidate functions and isolate the unproved canonical rows."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

from blowup_canonical_requests import rows
from check_gkm_inputs import require

PINS = {"X1":"8fe50ac0535ed323ae14e59162490747d340c570c808afd868934bf3727f332c",
        "X2":"1996e5be0dc1537670775fbb6a6b993e60c87137b6a215d0c7f89212e8c3a7f5"}


def sparse(tag, folder):
    data = (folder/f"{tag}-canonical-candidates.json").read_bytes()
    require(sha256(data).hexdigest()==PINS[tag], "Changed candidate inputs")
    table = json.loads(data)
    inputs = list(rows(tag))
    entries = table["ordered"]
    require([r["index"] for r in entries] ==
            [i for i,x in enumerate(inputs) if x["route"]=="new"], "Wrong assignment")
    nz = defaultdict(dict)
    for r in entries:
        x = inputs[r["index"]]
        require(x["query"]==r["query"] and x["sector"]==r["sector"], "Changed key")
        value = Q(*r["candidate"])
        if value:
            require(x["energy"]>3, "Unexpected low entry")
            nz[tuple(x["query"]["class"])][x["sector"]] = value
    return nz


def table(tag, folder):
    first = tag == "X1"
    ns = "AxiomaticGW.CanonicalBlowup" + ("One" if first else "Two")
    imports = ("import AxiomaticGW.Surfaces.Fixtures.F1PlaneLineL24Replay" if first else
               "import canonical.Known\nimport AxiomaticGW.Surfaces.Fixtures.BlowupTwoLineL24.Assembly")
    code = f"""import canonical.Residual
{imports}

namespace {ns}
open SurfaceGenusTwoBlowupOrder
open SurfaceGenusTwoBlowupRecursion (values values_boundary)
open SurfaceGenusTwoBlowupOrderedCertificate

"""
    if first:
        code += "abbrev X := SurfaceTarget.hirzebruchOne\n\n"
    coords = "b 0, b 1" if first else "b 0, b 1, b 2"
    code += f"""/-- Proposed positive-plane values. The missing cases, including zeros,
remain subject to the original scalar row checker. -/
def positive (b : X.Curve) (f : Family X) : ℚ :=
  match {coords} with
"""
    for b, terms in sorted(sparse(tag,folder).items()):
        code += "  | "+", ".join(map(str,b))+" =>\n    match f with\n"
        for token, constructor in [("H","hyperplane"),("pt","point"),("N","primary")]:
            code += f"    | .{constructor} => {terms.get(token,0)}\n"
        e1,e2 = terms.get("E1",0), terms.get("E2",0)
        code += (f"    | .exceptional _ => {e1}\n" if first or e1==e2 else
                 f"    | .exceptional i => if i = 0 then {e1} else {e2}\n")
    code += "  | " + ", ".join(["_"]*(2 if first else 3)) + " => 0\n"
    bound = 3 if first else 1
    code += f"""
/-- The degree-zero initial values and exceptional boundary are not fitted. -/
def candidate (s : State X) : ℚ :=
  if X.planeDegree s.1 = 0 then SurfaceGenusTwoBlowupBoundary.value s.1 s.2
  else if X.effective.energy s.1 ≤ {bound} then 0 else positive s.1 s.2

theorem low (s : State X) (hd : X.planeDegree s.1 ≠ 0)
    (he : X.effective.energy s.1 ≤ {bound}) : candidate s = values 0 s := by
"""
    if first:
        code += """  have hn : s.1 ≠ 0 := fun h ↦ hd (by rw [h, map_zero])
  rw [candidate, if_neg hd, if_pos he, F1PlaneLine.values_eq s he]
  exact (SurfaceGenusTwoBlowupBoundary.value_of_ne_zero s.1 hn s.2).symm
"""
    else:
        code += """  rw [candidate, if_neg hd, if_pos he, BlowupTwoLineTable.values_eq s he,
    BlowupTwoLineTable.candidate, if_neg hd]
"""
    code += f"""
#print axioms low

end {ns}
"""
    return code


def residual(first):
    header = "" if first else """
open BlowupTwoRuling (curve)

theorem second_opposite : values (X := X) 0 (curve 1, .exceptional 0) = 0 :=
  (ruling_opposite 1).trans BlowupTwoRuling.H.second_ruling_hyperplane_zero

/-- H and P at 2L and H, P, K₁ and K₂ on each of the two rulings. -/
def known (s : State X) : Prop :=
  s = (BlowupTwoDoubleLine.curve, .hyperplane) ∨
  s = (BlowupTwoDoubleLine.curve, .point) ∨
  s = (curve 0, .hyperplane) ∨ s = (curve 0, .point) ∨
  s = (curve 0, .exceptional 0) ∨ s = (curve 0, .exceptional 1) ∨
  s = (curve 1, .hyperplane) ∨ s = (curve 1, .point) ∨
  s = (curve 1, .exceptional 0) ∨ s = (curve 1, .exceptional 1)

theorem known_eq (s : State X) (h : known s) : candidate s = values 0 s := by
  have h₀ := BlowupTwoDoubleLinePointPairs.first_ruling_hyperplane_zero
  have h₁ := BlowupTwoRuling.H.second_ruling_hyperplane_zero
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine Eq.trans (b := (0 : ℚ)) (by decide +kernel) (Eq.symm ?_)
  · exact double_hyperplane
  · exact BlowupTwoDoubleLinePointPairs.point_value_zero
  · exact h₀
  · exact (BlowupTwoRuling.BP.dependencies 0).1.trans h₀
  · exact ruling_own 0
  · exact first_opposite
  · exact h₁
  · exact (BlowupTwoRuling.BP.dependencies 1).1.trans h₁
  · exact second_opposite
  · exact ruling_own 1

#print axioms known_eq
"""
    ns = "AxiomaticGW.CanonicalBlowup" + ("One" if first else "Two")
    shift = "" if first else "import AxiomaticGW.Surfaces.Fixtures.RulingPairs.SecondPointPoint\n"
    bound = 3 if first else 1
    avoid = "" if first else " ∧ ¬known s"
    guard = "" if first else """    by_cases hk : known s
    · exact Or.inl (known_eq s hk)
"""
    extra = "" if first else ", hk"
    return f"""import canonical.Table
{shift}
namespace {ns}
open SurfaceGenusTwoBlowupOrder
open SurfaceGenusTwoBlowupRecursion (values values_boundary)
open SurfaceGenusTwoBlowupOrderedCertificate
{header}
def remaining (s : State X) : Prop :=
  X.effective.energy s.1 ≤ 12 ∧ X.planeDegree s.1 ≠ 0 ∧
    {bound} < X.effective.energy s.1{avoid}

/-- Exact remaining obligations. This theorem makes no assertion that
these checks have passed. -/
theorem acceptance_iff :
    checkTable 0 12 candidate = true ↔
      ∀ s : State X, remaining s → checkRow 0 12 candidate s = true := by
  constructor
  · intro h s hs
    rw [checkTable, List.all_eq_true] at h
    exact h s ((SurfaceGenusTwoBlowupBoundedCertificate.mem_states X 12 s).mpr hs.1)
  · intro h
    apply checkTable_of_eq_or_row
    intro s hs
    by_cases hd : X.planeDegree s.1 = 0
    · left
      rw [candidate, if_pos hd, values_boundary 0 s hd]
    by_cases he : X.effective.energy s.1 ≤ {bound}
    · exact Or.inl (low s hd he)
{guard}    exact Or.inr (h s ⟨hs, hd, Nat.lt_of_not_le he{extra}⟩)

#print axioms acceptance_iff

end {ns}
"""


if __name__=="__main__":
    tag, folder = sys.argv[1], Path(sys.argv[2])
    for m, data in [("Table",table(tag,folder)), ("Remaining",residual(tag=="X1"))]:
        path = folder/"canonical"/(m+".lean")
        if path.exists():
            require(path.read_text()==data,"Different proof input")
        else:
            with path.open("x") as f:
                f.write(data)
        print(path,len(data.splitlines()))
