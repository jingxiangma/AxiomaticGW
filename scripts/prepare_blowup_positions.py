"""Generate the complete graph obligations of a requested sparse row, offline."""
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

from check_gkm_inputs import require
from prepare_blowup_sparse import NAMES, PINS, state, vector
from prepare_blowup_shift import save
from prepare_blowup_l24 import frame


def graph_packets(tag, folder):
    base = folder/"canonical"
    proofs = json.loads((base/f"{tag}-sparse.json").read_bytes())
    shifts = {tuple(s["source"]): s for s in
              json.loads((base/f"shift-{tag}"/"inputs.json").read_bytes())}
    claims = {}
    for relation, pin in PINS[tag].items():
        raw = (base/f"{tag}-{relation}.json").read_bytes()
        require(sha256(raw).hexdigest()==pin, "Changed graph inputs")
        for r in json.loads(raw)["ordered"]:
            claims[r["index"]] = r
    for p in proofs:
        i = p["index"]
        r = claims.pop(i)
        require(p["sector"]==r["sector"] and p["query"]==r["query"] and
                p["constant"]==r["constant"] and p["answer"]==r["solution"], "Wrong claim")
        require(sha256((base/p["file"]).read_bytes()).hexdigest()==p["sha256"], "Changed batch")
        yield p,r,shifts.get(tuple(r["source"]))
    require(not claims,"Unassigned proofs")


def columns(p,r):
    h = p["sector"]=="H"
    lower = list(map(Q,r["constant_columns"]))
    require(len(lower)==(815 if h else 20) and sum(lower)==Q(p["constant"]), "Wrong constant")
    require(h or not any(lower[:4]),"BP genus-two constant")
    yield None, lower if h else lower[4:]
    vectors = {(tuple(b),f): dict(xs) for b,f,xs in r["vectors"]}
    for b,f,total in p["inputs"]:
        v = vectors.get((tuple(b),f),{})
        width = 815 if h else 4
        require(all(0<=j<width for j in v), "Unexpected coefficient position")
        values = [Q(v.get(j,0)) for j in range(width)]
        require(sum(values)==Q(total), "Wrong coefficient")
        yield (b,f,total), values


def blocks(values, upper):
    # Isolate each actual contraction. Group only structurally discarded
    # positions. Lean evaluates those entries too, irrespective of this hint.
    buf = []
    for j,w in enumerate(values):
        if len(values)==815:
            g,scale = frame()[j]
            if not scale or (2 in g["genus"]) != upper:
                require(not w, "Nonzero discarded position")
                buf.append((j,w))
                if len(buf)==40:
                    yield buf
                    buf=[]
                continue
        if buf:
            yield buf
            buf=[]
        yield [(j,w)]
    if buf:
        yield buf


def one_sum(p, number, term, values, shifted):
    name = "Column"+str(number)
    upper = term is not None
    h = p["sector"]=="H"
    if upper:
        b,f,total = term
        w = "(queryColumn ("+state((b,f))+" : State X))"
        lhs = f"singletonCoefficient 0 target {w} = {total}"
    else:
        w = ""
        lhs = "constant 0 target = lower"
    v = "pointsZero pointsOne" if shifted else "(genusZero X) (genusOne X)"
    ev = "zero_eq one_eq" if shifted else "(genusZero_eq X) (genusOne_eq X)"
    if h:
        graph = f"hUpper 0 target.1 {v} {w}" if upper else f"hLower 0 target.1 {v}"
        lemma = f"h_coefficient 0 target.1 {v} {ev} {w}" if upper else f"h_constant 0 target.1 {v} {ev}"
    else:
        bp = f"bpUpper {v} {w}" if upper else f"bpLower {v}"
        graph = f"fun j ↦ bp 0 target ({bp} j)"
        lemma = ("bp_coefficient" if upper else "bp_constant")+f" 0 target {v} {ev} notH"
        if upper:
            lemma += " "+w
    n = len(values)
    text = [f"""
namespace {name}

def graph : Fin {n} → ℚ :=
  {graph}
"""]
    checks, names = [], []
    for k, part in enumerate(blocks(values,upper)):
        witness = vector(f"({j}, {q})" for j,q in part)
        names.append(f"part{k}")
        checks.append(f"ok{k}")
        text.append(f"""
private def part{k} : List (Fin {n} × ℚ) :=
  {witness}

private theorem ok{k} : agreed graph part{k} = true := by decide +kernel
""")
    text.append(f"""
private def chunks : List (List (Fin {n} × ℚ)) :=
  {vector(names)}

theorem result : {lhs} := by
  refine ({lemma}).trans ?_
  apply sum_of_blocks graph chunks
  · decide +kernel
  · decide +kernel
  · simp only [chunks, List.all_cons, List.all_nil, Bool.true_and,
""")
    for k in range(0,len(checks),8):
        text.append("      "+", ".join(checks[k:k+8])+(",\n" if k+8<len(checks) else "]\n"))
    text.append(f"\nend {name}\n")
    return "".join(text)


def source(tag,p,r,shift):
    ns = "AxiomaticGW."+NAMES[tag][0]+".Row"+str(p["index"])
    imports = ["canonical.Blocks","AxiomaticGW.Surfaces.PointBenchmarkCache",
               "canonical."+p["file"][:-5].replace("/",".")]
    backend = ""
    if shift:
        mod = shift["file"][:-5]
        imports.append("canonical.Shifts."+mod)
        backend = f"""
def pointsZero := {mod}.extended
def pointsOne (gamma : X.Curve) : ℚ :=
  if gamma = {mod}.source then {shift["elliptic"]} else genusOne X gamma

theorem zero_eq : pointsZero = SurfaceGenusZero.pointValue X := {mod}.extended_eq

theorem one_eq : pointsOne = SurfaceGenusOne.pointValue X := by
  funext gamma
  rw [pointsOne, genusOne_eq]
  split_ifs with h
  · rw [h, {mod}.elliptic]
  · rfl
"""
    text = ["".join("import "+m+"\n" for m in imports), f"""
namespace {ns}
open SurfaceGenusTwoBlowupOrder SurfaceGenusTwoBlowupOrderedCertificate
open SurfaceGenusTwoBlowupOrderedCertificate.Positions SurfacePointBenchmarkCache
open SurfaceGenusTwoBlowupScalar (constant singletonCoefficient)

set_option Elab.async false
set_option maxRecDepth 65536
{backend}"""]
    if p["sector"]!="H":
        text.append("""
private theorem notH : target.2 ≠ .hyperplane := by
  intro he
  cases he
""")
    for j,(term,values) in enumerate(columns(p,r)):
        text.append(one_sum(p,j,term,values,shift is not None))
    text.append("""
theorem checked : checkRow 0 12 candidate target = true := by
  apply assemble Column0.result
  intro p hp
  unfold entries at hp
""")
    for k in range(len(p["inputs"])):
        text.append(f"""  rcases List.mem_cons.mp hp with h | hp
  · subst p
    exact Column{k+1}.result
""")
    text.append(f"""  exact (List.not_mem_nil hp).elim

#print axioms checked
end {ns}
""")
    return "".join(text)


def main(tag,folder,indices):
    base = folder/"canonical"
    todo=set(indices)
    proofs={p["index"]:(p,r,s) for p,r,s in graph_packets(tag,folder)}
    require(todo and len(todo)==len(indices) and todo<=proofs.keys(), "Invalid or reserved index")
    dest=base/"Rows"
    dest.mkdir(exist_ok=True)
    for i in sorted(todo):
        p,r,s=proofs[i]
        if s:
            original=(base/f"shift-{tag}"/s["file"]).read_bytes()
            require(sha256(original).hexdigest()==s["sha256"], "Changed shift module")
            (base/"Shifts").mkdir(exist_ok=True)
            save(base/"Shifts"/s["file"],original.decode())
        text=source(tag,p,r,s)
        save(dest/f"Row{i}.lean",text)
        print(tag,i,len(p["inputs"]),text.count("private theorem ok"),"blocks")


if __name__=="__main__":
    main(sys.argv[1],Path(sys.argv[2]),list(map(int,sys.argv[3:])))
