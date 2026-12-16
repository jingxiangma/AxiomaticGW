"""Assemble genuinely closed portions of the checked genus-two table.

The distinction between previously proved values, current rows, and the
live ruling replay is part of the selection. No claim is proved by Python.
"""
from dataclasses import dataclass

from blowup_canonical_requests import rows
from check_gkm_inputs import require
from gw_query import validate, canonical_family, LABELS, Route, geometric_seeds, geometric_source
from prepare_blowup_sparse import NAMES, FAMILY, state, vector


RECONSTRUCTION = "AxiomaticGW.Surfaces.GenusTwoBlowupReconstruction"
INTERPRET = "SurfaceGenusTwoBlowupReconstruction.values_eq_eval_from_geometry"
LOW = {"X1": 3, "X2": 1}
# The unshifted second coordinate can be zero throughout a closed X2 window.
# In that case neither the second ruling nor its imports belong to the packet.
FIRST = "BlowupTwoDoubleLinePointPairs.first_ruling_hyperplane_zero"
KNOWN = {
    ((0,0,2),"H"): "double_hyperplane",
    ((0,0,2),"pt"): "BlowupTwoDoubleLinePointPairs.point_value_zero",
    ((1,0,1),"H"): FIRST,
    ((1,0,1),"pt"): "(BlowupTwoRuling.BP.dependencies 0).1.trans "+FIRST,
    ((1,0,1),"E1"): "ruling_own 0",
    ((1,0,1),"E2"): "first_opposite",
}


def key(r):
    return tuple(r["query"]["class"]),r["sector"]


@dataclass(frozen=True)
class Window:
    tag: str
    energy: int
    cap: tuple

    def __post_init__(self):
        require(self.tag in LOW and type(self.energy) is int and LOW[self.tag]<self.energy<=12,
                "Outside the assigned energy grid")
        require(len(self.cap)==(2 if self.tag=="X1" else 3) and
                all(type(a) is int and 0<=a<=self.energy for a in self.cap) and
                self.cap[0]==self.energy and self.cap[-1]>0, "Malformed window")

    def contains(self,b):
        e=sum(b)+(b[-1] if self.tag=="X1" else 0)
        return len(b)==len(self.cap) and e<=self.energy and all(
            x<=y for x,y in zip(b[1:],self.cap[1:]))

    @property
    def full(self):
        return self.energy==12 and all(x==12 for x in self.cap)


def select(win):
    group=[]
    for i,r in enumerate(rows(win.tag)):
        b,f=key(r)
        if not win.contains(b) or b[-1]==0 or r["energy"]<=LOW[win.tag]:
            continue
        q,_,e=validate(r["query"])
        require(e==r["energy"] and canonical_family(q["insertions"],e)==FAMILY[f],
                "Wrong canonical family")
        if r["route"]!="new":
            require(win.tag=="X2" and (key(r) in KNOWN or
                    (b==(0,1,1) and f in ("H","pt","E1","E2"))),"Unknown direct proof")
        group.append((i,r))
    require(group and any(r["route"]=="new" for _,r in group),"No open rows")
    return group


def named_state(r):
    b,f=key(r)
    if r["route"]=="new":
        return state((b,f))
    curve={(0,0,2): "BlowupTwoDoubleLine.curve", (1,0,1): "BlowupTwoRuling.curve 0",
           (0,1,1): "BlowupTwoRuling.curve 1"}[b]
    return f"({curve}, {FAMILY[f]})"


def direct(r):
    if key(r) in KNOWN:
        return "Or.inl ((show candidate "+named_state(r)+" = 0 by decide +kernel).trans ("+KNOWN[key(r)]+").symm)"
    b,f=key(r)
    require(b==(0,1,1) and f in ("H","pt","E1","E2"),"Missing direct theorem")
    # Use the existing proof of the exact low state, including the live dependency.
    position={"H":6,"pt":7,"E1":8,"E2":9}[f]
    proof="rfl" if position==9 else "Or.inl rfl"
    for _ in range(position):
        proof="Or.inr ("+proof+")"
    return "Or.inl (known_eq "+named_state(r)+" ("+proof+"))"


def group_module(tag,k,group):
    ns="AxiomaticGW."+NAMES[tag][0]+".Part"+str(k)
    imports=["canonical.Window","canonical.Table"]
    if any(r["route"]!="new" and key(r) not in KNOWN for _,r in group):
        imports.append("canonical.Remaining")
    imports.extend("canonical.Row"+str(i) for i,r in group if r["route"]=="new")
    text="".join("import "+name+"\n" for name in imports)+f"""
namespace {ns}
open SurfaceGenusTwoBlowupOrder SurfaceGenusTwoBlowupOrderedCertificate.Window

def items : List (State X) :=
  {vector(named_state(r) for _,r in group)}

theorem all_checked : ∀ t ∈ items, Accounted 0 12 candidate t := by
  intro t ht
  unfold items at ht
"""
    for i,r in group:
        proof="Or.inr Row"+str(i)+".checked" if r["route"]=="new" else direct(r)
        text+=f"""  rcases List.mem_cons.mp ht with h | ht
  · subst t
    exact {proof}
"""
    return text+f"""  exact (List.not_mem_nil ht).elim

#print axioms all_checked
end {ns}
""",ns+".all_checked"


def assembly(win,count):
    name,table=NAMES[win.tag]
    ns="AxiomaticGW."+name+".Grid"
    parts=["Part"+str(j) for j in range(count)]
    imports=["canonical."+p for p in parts]+["AxiomaticGW.Surfaces.Fixtures."+table]
    cap="!["+", ".join(map(str,win.cap))+"]" if not win.full else "(fun _ ↦ 12)"
    low=LOW[win.tag]
    text="".join("import "+m+"\n" for m in imports)+f"""
namespace {ns}
open SurfaceGenusTwoBlowupOrder SurfaceGenusTwoBlowupOrderedCertificate
open SurfaceGenusTwoBlowupOrderedCertificate.Window
open SurfaceGenusTwoBlowupRecursion (values values_boundary)

set_option maxRecDepth 65536

def cap : X.Curve := {cap}
def groups : List (List (State X)) :=
  {vector(p+".items" for p in parts)}

private theorem base (s : State X)
    (h : X.planeDegree s.1 = 0 ∨ X.effective.energy s.1 ≤ {low}) :
    candidate s = values 0 s := by
  by_cases hd : X.planeDegree s.1 = 0
  · rw [candidate, if_pos hd, values_boundary 0 s hd]
  exact low s hd (h.resolve_left hd)

theorem exact_values :
    ∀ s : State X, inside 0 {win.energy} cap s.1 = true → candidate s = values 0 s := by
  apply of_batches 0 12 {win.energy} {low} cap candidate {table}.classes groups
    (by decide +kernel) {table}.covers base
  · decide +kernel
  · intro g hg
    unfold groups at hg
"""
    for part in parts:
        text+=f"""    rcases List.mem_cons.mp hg with h | hg
    · subst g
      exact {part}.all_checked
"""
    text+="    exact (List.not_mem_nil hg).elim\n\n#print axioms exact_values\n"
    reports=[ns+".exact_values"]
    if win.full:
        text+="""
theorem accepted : checkTable 0 12 candidate = true := by
  rw [checkTable_eq, SurfaceGenusTwoBlowupBoundedCertificate.checkTable_iff]
  exact fun s hs ↦ exact_values s (Window.full 0 12 s.1 hs)

#print axioms accepted
"""
        reports.append(ns+".accepted")
    return text+"\nend "+ns+"\n",reports


def application(win,i,r,answer):
    q,surface,_=validate(r["query"])
    b,f=key(r)
    require(win.contains(b) and q["target"]==win.tag and r["route"]=="new",
            "Query outside the assigned proof")
    root="AxiomaticGW."+NAMES[win.tag][0]
    ns=root+".Claim"+str(i)
    key_family=f"({FAMILY[f]} : SurfaceGenusTwoBlowupOrder.Family .{surface})"
    lookup=f"(request.beta, {key_family})"
    literal=f"({answer} : ℚ)"
    marks=", ".join(f"⟨{LABELS[x]}, {d}⟩" for x,d in q["insertions"])
    route=Route("canonical.Grid","", "", "",INTERPRET,
                "Ordered scalar equations on a closed range of full curve classes.",lookup)
    text=f"""import canonical.Grid
import {RECONSTRUCTION}

namespace {ns}

def request : SurfaceQuery .{surface} :=
  ⟨2, ![{", ".join(map(str,b))}], [{marks}]⟩

theorem domain : request.GeometricDomain := by decide +kernel

theorem certified :
    request = {key_family}.query request.beta ∧
    SurfaceGenusTwoBlowupRecursion.values 0 {lookup} = {literal} := by
  constructor
  · decide +kernel
  · exact (Grid.exact_values {lookup} (by decide +kernel)).symm.trans Row{i}.proposed
{geometric_source(route,surface,literal,q)}
#print axioms domain
#print axioms certified
#print axioms geometric
end {ns}
"""
    claim=dict(query=q,module="canonical.Claim"+str(i),theorem=ns+".certified",
               geometric_theorem=ns+".geometric",scope="recursive value and conditional GW interpretation",
               candidate=[answer.numerator,answer.denominator],numerical=True,
               geometric_interpretation="AxiomaticGW."+INTERPRET,
               geometric_seed_hypotheses=geometric_seeds(q,route))
    return text,claim,[ns+".domain",ns+".geometric"]
