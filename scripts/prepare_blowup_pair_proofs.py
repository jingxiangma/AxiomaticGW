"""Prepare independent Lean obligations, with one signed table per marked shape."""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from blowup_pair_graphs import prepare

NS = "AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree"


def rat(x):
    return str(Q(*x))


def vector(parts):
    return "![" + ", ".join(map(rat, parts)) + "]"


def x2_source(j, rows):
    """Check each absolute class independently, even when the weights agree."""
    blocks = []
    for i, r in enumerate(rows):
        if (r["shape"], r["ruling"]) != (5*(j//4)+j%4, i):
            raise ValueError("Unexpected relative labeling")
        name = f"j{j}i{i}"
        indices = [o["native_pair_index"] for o in r["ordered"]]
        blocks.append(f"""
/-- Eleven signed contributions for native indices {indices[0]} and {indices[1]}. -/
private def terms_{name} : Fin 11 → ℚ :=
  {vector(r['parts'])}

set_option maxHeartbeats 6000000 in
-- Compute every gluing term with its exact class and relative labels.
private theorem graph_{name} (g : Fin 11) :
    pointFreePart {i} (profile {j}) g = terms_{name} g := by
  fin_cases g <;> decide +kernel

private theorem sum_{name} :
    (∑ g, pointFreePart {i} (profile {j}) g) = target {j} := by
  simp only [graph_{name}]
  decide +kernel

/-- Original reconstruction and full equivariant comparison for the two orders. -/
theorem checked_{name} (f : Bool) :
    let n := native {j} {i} f
    CheckedDescendant 0 (requests n) (values n) ∧ equivariant n = (values n : Coefficient) ∧
      Specializes (equivariant n) (values n) :=
  certified {j} {i} sum_{name} f

#print axioms checked_{name}
""")
    return f"""
namespace {NS}
open SurfaceGenusTwoBlowupDescendants EquivariantCoefficients
open BlowupTwoRulingInterior.FullSquares
set_option Elab.async false
set_option maxRecDepth 65536
{''.join(blocks)}
end {NS}
"""


def f1_source(row):
    i = row["index"]
    if i == 110:
        raise ValueError("The product has its own 25-term proof")
    return f"""import AxiomaticGW.GKM.Fixtures.F1InteriorSources

namespace AxiomaticGW.GKM.F1Interior
open SurfaceGenusTwoPositiveSquare
open F1PlaneLine (X)

set_option Elab.async false
set_option maxRecDepth 65536

private def signed{i} : Fin 11 → ℚ :=
  {vector(row['parts'])}

set_option maxHeartbeats 6000000 in
-- The selected square and extra occurrence come from the held ancestor key.
private theorem graph{i} (g : Fin 11) :
    squarePart (CertifiedComponents.bounded X) {i} (by decide) g = signed{i} g := by
  fin_cases g <;> decide +kernel

theorem leading{i} : ordinary (leading {i}) = {rat(row['value'])} := by
  rw [square_sum (CertifiedComponents.bounded X) {i} (by decide)]
  simp only [graph{i}]
  decide +kernel

#print axioms leading{i}

end AxiomaticGW.GKM.F1Interior
"""


def sources(directory, tag):
    data = prepare(directory)
    if json.loads((directory / "pair-graphs.json").read_bytes()) != data:
        raise ValueError("Unexpected candidate graph terms")
    if tag == "X2":
        source = (directory / "RulingPointFree.lean").read_text()
        rows = data[tag]["profiles"]
        for j in range(16):
            yield f"Ruling{j:02}.lean", source + x2_source(j, rows[2*j:2*j+2])
    else:
        for row in data[tag]["leading"]:
            # The product and the two-hyperplane queries have dedicated proofs.
            if row["index"] not in (110, 188, 189, 219, 220):
                yield f"Leading{row['index']:03}.lean", f1_source(row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("tag", choices=("X1", "X2"))
    parser.add_argument("dest", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = dict(sources(args.directory, args.tag))
    if args.check:
        if set(files) != {p.name for p in args.dest.iterdir()}:
            parser.error("Changed replay file set")
    else:
        args.dest.mkdir(parents=True, exist_ok=False)
    digest = hashlib.sha256()
    for name, text in sorted(files.items()):
        path = args.dest/name
        if args.check:
            if path.read_bytes() != text.encode():
                parser.error("Changed Lean input " + str(path))
        else:
            with path.open("xb") as f:
                f.write(text.encode())
        digest.update(name.encode() + b"\0" + text.encode())
    print(args.tag, len(files), digest.hexdigest())


if __name__ == "__main__":
    main()
