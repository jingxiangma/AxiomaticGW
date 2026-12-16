"""Stage each ordered row with exact sparse scalar obligations for Lean.

The Python reductions cannot accept a row. The Lean consumer checks coverage,
the arithmetic, and separate equalities to the actual constant and singleton
coefficients. Zero coefficients at possible predecessors stay in the packet.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from blowup_canonical_requests import rows, TARGETS
from check_gkm_inputs import require
from export_surface_genus_zero_tables import bounded, energy
from prepare_blowup_bp import order, select
from prepare_blowup_canonical import sparse
from prepare_blowup_shift import save


PINS = {
    "X1": {"bp": "0ac96322d6a011066e84bbd4e989338815262bf734c58676b5b97dec0dd8ca01",
           "l24": "eb3cf55c3fb359131dc0f1dd90d1e2a04e44b9c3c3217d02955a6c1f9163daa9"},
    "X2": {"bp": "3de7ce98faeba32b3344353e669bbd8df14cb0984700c09f1274caf763afdc0f",
           "l24": "502bb2ee4e3df8ab40fee1e903ef381f76267fd2825e8a7ae41805f3f640417e"}}
NAMES = {"X1": ("CanonicalBlowupOne", "GenusZeroF1Table"),
         "X2": ("CanonicalBlowupTwo", "GenusZeroBl2Table")}
FAMILY = {"H":".hyperplane", "pt":".point", "N":".primary",
          "E1":".exceptional 0", "E2":".exceptional 1"}


def state(t):
    b, f = t
    return "(!["+", ".join(map(str, b))+"], "+FAMILY[f]+")"


def vector(items):
    return "["+",\n   ".join(items)+"]"


def support(tag, folder):
    weights = sparse(tag, folder)
    classes = bounded(TARGETS[tag])
    table = NAMES[tag][1]
    fixture = Path(__file__).resolve().parents[1]/f"AxiomaticGW/Surfaces/Fixtures/{table}.lean"
    region = fixture.read_text().split("def classes :",1)[1].split("theorem covers",1)[0]
    literal = [tuple(map(int,k.split(","))) for k in re.findall(r"!\[([0-9, ]+)\]",region)]
    require(literal == classes, "Mismatch with certified curve enumeration")
    weights[classes[0]] = dict(H=Q(-1,960), E1=Q(-1,2880))
    if tag == "X2":
        weights[classes[0]]["E2"] = Q(-1,2880)
    return {(b,f): weights[b][f] for b in classes for f in FAMILY if f in weights[b]}


def sparse_row(r, deg, values):
    b, f = tuple(r["query"]["class"]), r["sector"]
    if f == "H":
        src, pivot = (b[0]+1, *b[1:]), Q(-1)
    else:
        src, _, pivot = select(b,f)
    require(src == tuple(r["source"]) and Q(r["pivot"]) == pivot, "Wrong source or pivot")
    coeff = {(tuple(c),k): Q(n) for c,k,n,_ in r["earlier"]}
    require(len(coeff) == len(r["earlier"]), "Duplicate column")
    for u in coeff:
        require(order(deg,u) < order(deg,(b,f)) and deg[u[0]] <= deg[b] and
                all(x<=y for x,y in zip(u[0],src)), "Invalid predecessor")
    earlier = [u for u in values if order(deg,u) < order(deg,(b,f))]
    entries = [(u,coeff.get(u,Q(0))) for u in earlier if deg[u[0]] <= deg[b] and
               all(x<=y for x,y in zip(u[0],src))]
    c = Q(r["constant"])
    residual = c+pivot*values.get((b,f),Q(0))+sum(v*values[u] for u,v in entries)
    require(residual == 0, "Sparse arithmetic does not close")
    return dict(index=r["index"], query=r["query"], sector=f, constant=str(c),
                answer=str(values.get((b,f),Q(0))), before=len(earlier),
                inputs=[[u[0],u[1],str(v)] for u,v in entries])


def prepare(tag, folder):
    values = support(tag, folder)
    deg = {b:energy(TARGETS[tag],b) for b in bounded(TARGETS[tag])}
    requests = list(rows(tag))
    claims = {}
    for relation, pin in PINS[tag].items():
        data = (folder/"canonical"/f"{tag}-{relation}.json").read_bytes()
        require(sha256(data).hexdigest()==pin, "Changed scalar packet")
        for r in json.loads(data)["ordered"]:
            i = r["index"]
            req = requests[i]
            require(i not in claims and req["query"]==r["query"] and
                    req["sector"]==r["sector"], "Query collision")
            claims[i] = sparse_row(r, deg, values)
    require(sorted(claims)==[i for i,r in enumerate(requests) if r["route"]=="new"],
            "Wrong sparse proof coverage")
    return values, [claims[i] for i in sorted(claims)]


def support_code(tag, values):
    ns, table = NAMES[tag]
    return f"""import canonical.Sparse
import canonical.Table
import AxiomaticGW.Surfaces.Fixtures.{table}

namespace AxiomaticGW.{ns}
open SurfaceGenusTwoBlowupOrder SurfaceGenusTwoBlowupOrderedCertificate

set_option maxRecDepth 65536

def nonzeroStates : List (State X) :=
  {vector(map(state,values))}

theorem covered : Covers 12 candidate nonzeroStates := by
  apply covers_of_classes 12 candidate nonzeroStates {table}.classes {table}.covers
  decide +kernel

#print axioms covered
end AxiomaticGW.{ns}
"""


def row_code(r):
    k = r["index"]
    s = state((r["query"]["class"],r["sector"]))
    items = vector("("+state((b,f))+", "+a+")" for b,f,a in r["inputs"])
    return f"""
namespace Row{k}

def target : State X := {s}
def lower : ℚ := {r["constant"]}
def entries : List (Entry X) :=
  {items}

theorem proposed : candidate target = {r["answer"]} := by decide +kernel

theorem balance : arithmetic 0 candidate nonzeroStates target lower entries = true := by
  decide +kernel

theorem assemble (hc : constant 0 target = lower)
    (hx : ∀ p ∈ entries, singletonCoefficient 0 target (queryColumn p.1) = p.2) :
    checkRow 0 12 candidate target = true :=
  checkRow_of_sparse 0 12 candidate nonzeroStates covered target
    (by decide +kernel) (by decide +kernel) lower entries balance hc hx

#print axioms assemble
end Row{k}
"""


def batch(tag, group):
    ns = NAMES[tag][0]
    return f"""import canonical.Support

namespace AxiomaticGW.{ns}
open SurfaceGenusTwoBlowupOrder SurfaceGenusTwoBlowupOrderedCertificate
open SurfaceGenusTwoBlowupScalar (constant singletonCoefficient)

set_option Elab.async false
set_option maxRecDepth 65536
""" + "".join(map(row_code,group)) + f"\nend AxiomaticGW.{ns}\n"


def main(tag, folder):
    values, claims = prepare(tag, folder)
    dest = folder/"canonical"
    save(dest/"Support.lean",support_code(tag,values))
    (dest/"Inputs").mkdir(exist_ok=True)
    for j in range(0,len(claims),12):
        group = claims[j:j+12]
        name = f"Inputs/Batch{j//12:03}.lean"
        text = batch(tag, group)
        save(dest/name,text)
        for r in group:
            r.update(file=name, sha256=sha256(text.encode()).hexdigest())
    save(dest/f"{tag}-sparse.json", json.dumps(claims,separators=(",",":"))+"\n")
    count = sum(len(r["inputs"]) for r in claims)
    print(tag, len(values), "nonzero states,", len(claims), "rows,",
          sum(r["before"] for r in claims), "earlier columns,",count, "retained,",
          sum(not Q(v) for r in claims for _,_,v in r["inputs"]), "retained zeros")
    print(Counter(r["sector"] for r in claims))


if __name__ == "__main__":
    main(sys.argv[1],Path(sys.argv[2]))
