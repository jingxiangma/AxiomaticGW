"""Produce degree layers for the graph contractions using the existing checked API."""
from collections import defaultdict
from hashlib import sha256
import json
import re

from prepare_pair_components import analyze, power


BASE_IMPORT="AxiomaticGW.Surfaces.Fixtures.ComponentVirtualDimension"
LABELS={"unit":".unit","H":".hyperplane","pt":".point","E1":".exceptional 0","E2":".exceptional 1"}
SURFACE={"X1":".hirzebruchOne","X2":".blowupTwo"}


def array(items):
    return "#["+",\n    ".join(items)+"]"


def key_term(c,q):
    g,b,m=q
    marks=", ".join(f"⟨{LABELS[c.labels[i]]}, {k}⟩" for i,k in m)
    return f"vertexKey {g} !{list(b)} [{marks}]"


def layers(c,batch,*,by_curve=False):
    if not c.values or not 1<=batch<=32:
        raise ValueError("Empty vertex set or unsupported batch size")
    levels=defaultdict(list)
    for q in sorted(c.values):
        if not c.eligible(q) or not c.edges[q]<=c.values.keys() or any(
                power(t)>=power(q) for t in c.edges[q]):
            raise ValueError("Bad component dependency")
        levels[power(q)].append(q)
    # A separate namespace for every set of exact keys and layer partition.
    fingerprint=json.dumps([c.calc.tag,batch,[(q,str(c.values[q])) for q in sorted(c.values)]])
    name=c.calc.tag+("K" if by_curve else "C")+sha256(fingerprint.encode()).hexdigest()[:12]
    namespace="AxiomaticGW.PairComponents."+name
    files={}
    audits={}
    def emit(tag,deps,sub,body,names):
        ns=namespace+sub
        module="components."+name+tag
        if module in files:
            raise ValueError("Duplicate module")
        start="".join("import "+s+"\n" for s in deps)
        reports="".join("#print axioms "+t+"\n" for t in names)
        files[module]=start+f"""
namespace {ns}
open SurfaceGenusTwoPositiveSquare SurfaceLowGenusPointCache
set_option Elab.async false
set_option maxRecDepth 65536
{body}
{reports}
end {ns}
"""
        audits[module]=[ns+"."+t for t in names]
        return module

    prev=emit("Base",[BASE_IMPORT],"",f"""
abbrev X := SurfaceTarget{SURFACE[c.calc.tag]}

def vertexKey (g : ℕ) (b : X.Curve) (marks : List (SurfaceInsertion X))
    (hs : 3 ≤ 2 * g + marks.length := by decide) : SurfaceAncestorKey X :=
  ⟨g, b, marks, by simpa only [Multiset.coe_card] using hs⟩

def initial : CertifiedComponents X :=
  (CertifiedComponents.bounded X).withVirtualDimension
""",[])
    backend="initial"
    def partition(d,keys,prev,backend,suffix="",beta=None):
        owner=str(d)+suffix
        check="" if beta is None else f"(item{owner} j).key.beta = (!{list(beta)} : X.Curve) ∧ "
        imports=[]
        entries=[]
        buckets=[[] for _ in range(47)]
        for j in range(0,len(keys),batch):
            group=keys[j:j+batch]
            size=len(group)
            label=f"D{owner}B{j//batch}"
            terms=array(key_term(c,q) for q in group)
            values=", ".join(str(c.values[q]) for q in group)
            proof="fin_cases j\n  decide +kernel" if size==1 else "fin_cases j <;> decide +kernel"
            imports.append(emit(label,[prev],"."+label,f"""
def vertices (j : Fin {size}) : SurfaceAncestorKey X :=
  ({terms} : Array (SurfaceAncestorKey X))[j.val]'j.isLt

def numbers (j : Fin {size}) : ℚ :=
  (#[{values}] : Array ℚ)[j.val]'j.isLt

set_option maxHeartbeats 6000000 in
-- Replay the original scalar recurrence at each full key against earlier degrees.
theorem checked (j : Fin {size}) :
    numbers j = stagedValue {backend}.value (vertices j) := by
  {proof}

def row (j : Fin {size}) : Entry X :=
  {backend}.entry (vertices j) (numbers j) (checked j)
""",["checked"]))
            for i,q in enumerate(group):
                entries.append(f"{label}.row {i}")
                buckets[c.slot(q)].append(j+i)
        count=len(keys)
        index=array(map(str,buckets))
        here="stage"+owner
        prev=emit("Layer"+owner,imports,"",f"""
def item{owner} (j : Fin {count}) : Entry X :=
  ({array(entries)} : Array (Entry X))[j.val]'j.isLt

def positions{owner} (s : ℕ) : List (Fin {count}) :=
  let groups : Array (List (Fin {count})) := {index}
  (groups[s]?).getD []

set_option maxHeartbeats 6000000 in
-- The slot is only a filter. The original lookup also tests equality of the entire key.
theorem indexed{owner} : ∀ j : Fin {count},
    {check}(item{owner} j).key.totalPsi = {d} ∧ j ∈ positions{owner} (slot (item{owner} j).key) := by
  decide +kernel

def {here} : CertifiedComponents X :=
  ({backend}.layer {d} fun s ↦ (positions{owner} s).map item{owner}).withVirtualDimension

theorem correct{owner} (q : SurfaceAncestorKey X) :
    {here}.value q = pointCoordinateComponent X q := {here}.sound q
""",[f"indexed{owner}",f"correct{owner}"])
        return prev,here

    for d,keys in sorted(levels.items()):
        if not by_curve:
            prev,backend=partition(d,keys,prev,backend)
            continue
        # All owners at the same degree use only strictly earlier degrees.
        # Selecting a curve is an optimization. Every owner is sound for all q.
        groups=defaultdict(list)
        for q in keys:
            groups[q[1]].append(q)
        imports=[]
        choices=[]
        for i,(beta,group) in enumerate(sorted(groups.items())):
            module,owner=partition(d,group,prev,backend,"C"+str(i),beta)
            imports.append(module)
            choices.append("  | "+", ".join(map(str,beta))+" => "+owner)
        arity=c.width-2
        choices.append("  | "+", ".join(["_"]*arity)+" => "+backend)
        fields=", ".join(f"b {j}" for j in range(arity))
        branches="\n".join(choices)
        prev=emit("Degree"+str(d),imports,"",f"""
def route{d} (b : X.Curve) : CertifiedComponents X :=
  match {fields} with
{branches}

def stage{d} : CertifiedComponents X where
  value q := (route{d} q.beta).value q
  sound q := (route{d} q.beta).sound q

theorem correct{d} (q : SurfaceAncestorKey X) :
    stage{d}.value q = pointCoordinateComponent X q := stage{d}.sound q
""",[f"correct{d}"])
        backend="stage"+str(d)
    return files,audits,prev,namespace+"."+backend


def with_layers(folder,tag,modules,libs,reports,batch=8,*,by_curve=False):
    """Only substitute the certified evaluator. Leave exact row statements unchanged."""
    if tag=="X1":
        selected=[m for m,src in modules.items() if
                  re.fullmatch(r"(leading\.Leading|assembly\.Tail)\d+",m) and
                  "private theorem graph" in src]
        consumers=set(selected)
    elif tag=="X2":
        selected=[m for m in modules if re.fullmatch(r"affine\.Graph\d+",m)]
        consumers={"affine.Graphs"}
    else:
        raise ValueError("Wrong target")
    if not consumers<=modules.keys():
        raise ValueError("Missing graph definitions")
    c,groups=analyze(folder,tag,selected)
    files,extra,last,backend=layers(c,batch,by_curve=by_curve)
    for name,src in modules.items():
        if name in consumers:
            if "CertifiedComponents.bounded X" not in src:
                raise ValueError("Missing original evaluator "+name)
            src="import "+last+"\n"+src.replace("CertifiedComponents.bounded X",backend)
        if name in files:
            raise ValueError("Overlapping component modules")
        files[name]=src
    info={"surface":tag,"backend":backend,"batch":batch,
          "components":len(c.values),"nonzero":sum(v!=0 for v in c.values.values()),
          "groups":{k:{"direct":len(r),"with_children":len(t)} for k,(r,t) in groups.items()}}
    return files,libs|{BASE_IMPORT},{**reports,**extra},info
