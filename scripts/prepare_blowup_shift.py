"""Prepare separate Lean modules for the energy-13 inputs of the shifted rows."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

from blowup_bp_columns import Columns
from check_gkm_inputs import require
from explore_surface_getzler import SOURCE, SOURCE_SHA256
from prepare_blowup_bp import requests as bp
from prepare_blowup_l24 import requests as l24
from surface_genus_one_contractions import REPRESENTATIVES, WEIGHTS


def shifts(c):
    sources = {s for _, _, (_, f), s, _, _ in bp(c.tag) if f == "N" and c.deg[s] == 13}
    require(sources == {r[3] for r in l24(c.tag) if c.deg[r[3]] == 13}, "Shift mismatch")
    return sorted(sources)


def getzler(c, sources):
    """Seven orbit representatives. The elliptic factor has strictly lower energy."""
    raw = SOURCE.read_bytes()
    require(sha256(raw).hexdigest() == SOURCE_SHA256, "Changed Getzler data")
    graphs = json.loads(raw)["graphs"]
    result = {s: {} for s in sources}
    for kind, j in REPRESENTATIVES.items():
        graph = graphs[j]
        groups = Counter()
        for states in product(c.states, repeat=len(graph["endpoints"])):
            slots = [[] for _ in graph["genus"]]
            for v in graph["leg_vertices"]:
                slots[v].append(1)
            for (u, v, _), (a, b) in zip(states, graph["endpoints"]):
                slots[a].append(u)
                slots[b].append(v)
            lower = tuple(sorted((g, tuple(sorted(xs))) for g, xs in zip(graph["genus"], slots)))
            groups[(), lower] += prod(w for _, _, w in states)
        values = c.contract(groups, Q(1), 2)
        for s in sources:
            result[s][kind] = values.get(s, {}).get(None, Q(0))
    return result


class ShiftInputs(Columns):
    def factors(self, g, flags):
        pairs = super().factors(g, flags)
        return [(b, w) for b, w in pairs if not g or self.deg[b] < 13]


def prepare(tag):
    c = ShiftInputs(tag)
    sources = shifts(c)
    frame = getzler(c, sources)
    for s in sources:
        a, b = (d.get(s, Q(0)) for d in c.inputs)
        values = frame[s]
        require(sum(w*v for w, v in zip(WEIGHTS, values.values()))/9 == b,
                f"Unmatched Getzler recurrence {s}")
        require(a.denominator == b.denominator == 1, "Nonintegral primary")
        yield dict(source=s, rational=int(a), elliptic=int(b),
                   getzler={name: str(v) for name, v in values.items()})


def module(tag, item):
    target = "hirzebruchOne" if tag == "X1" else "blowupTwo"
    s = item["source"]
    a, b = item["rational"], item["elliptic"]
    coords = ", ".join(map(str, s))
    name = "Shift"+tag+"_"+"_".join(map(str, s))
    ns = "AxiomaticGW."+name
    text = f"""import AxiomaticGW.Surfaces.PointBenchmarkCache

/-! Two auxiliary point values for the shifted BP and L24 source.
Only the rational input at this exact full class extends the cached range. -/
set_option Elab.async false

namespace {ns}
open SurfacePointBenchmarkCache SurfaceGenusOne

abbrev X := SurfaceTarget.{target}
abbrev source : X.Curve := ![{coords}]

theorem rational : SurfaceGenusZero.pointValue X source = {a} := by
  have hi : ¬SurfaceGenusZero.IsInitial X source := by decide +kernel
  have h : SurfaceGenusZero.scalarReconstructionStep X source (genusZero X) = {a} := by
    decide +kernel
  rw [genusZero_eq, SurfaceGenusZero.scalarReconstructionStep_eq,
    SurfaceGenusZero.compactReconstructionStep_eq X source hi] at h
  exact (SurfaceGenusZero.pointValue_step X source hi).trans h

def extended (gamma : X.Curve) : ℚ :=
  if gamma = source then {a} else genusZero X gamma

theorem extended_eq : extended = SurfaceGenusZero.pointValue X := by
  funext gamma
  rw [extended, genusZero_eq]
  split_ifs with h
  · rw [h, rational]
  · rfl

"""
    for kind, value in item["getzler"].items():
        text += f"""private theorem step_{kind} :
    dimensionPrunedEval X extended
      (fun gamma ↦ if X.effective.energy gamma < 13 then genusOne X gamma else 0)
      (GetzlerGraphs.representativeExpression .{kind}) (by omega) source 11
      (GetzlerGraphs.reconstructionLabels X) = {value} := by
  decide +kernel

"""
    text += f"""theorem elliptic : pointValue X source = {b} := by
  have hi : ¬IsInitial X source := by decide +kernel
  have he : X.effective.energy source = 13 := by decide +kernel
  have h : orbitReconstructionStep X source extended (genusOne X) = {b} := by
    simp only [orbitReconstructionStep, he, Nat.reduceSub,
      step_delta22, step_delta23, step_delta24, step_delta34,
      step_delta03, step_delta04, step_deltaBeta]
    norm_num
  rw [extended_eq, genusOne_eq, orbitReconstructionStep_eq, scalarReconstructionStep_eq,
    compactReconstructionStep_eq X source hi] at h
  exact (pointValue_step X source hi).trans h

#print axioms rational
#print axioms elliptic

end {ns}
"""
    return name+".lean", text


def save(path, text):
    if path.exists():
        require(path.read_text() == text, "Refusing to overwrite " + str(path))
    else:
        with path.open("x") as f:
            f.write(text)


def main(tag, folder):
    cases = list(prepare(tag))
    dest = folder/"canonical"/("shift-"+tag)
    dest.mkdir(exist_ok=True)
    for item in cases:
        name, text = module(tag, item)
        save(dest/name, text)
        item["file"] = name
        item["sha256"] = sha256(text.encode()).hexdigest()
    save(dest/"inputs.json", json.dumps(cases, indent=2)+"\n")
    print(tag, len(cases), "shifted classes,", 7*len(cases), "Getzler contractions")


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]))
