#!/usr/bin/env python3
"""Replay verified genus-two requests on the first and second blowups.

The exported Lean files are independent of the search environment. Recreate
repetitive modules from their first actual instance. Bind the
entire ordered list of paths and source hashes before starting the kernel.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from gw_query import checked_axioms, replay_lean

ROOT = Path(__file__).resolve().parents[1] / "environments"
LINE_PIN = "0b2a34d7d874e9ef4ae05fe1eacdb3c4be8eadb55667b7abcc4148387034ec26"
PIN = "922b924acc877e49b3d9b978cabd1e2b58161bb1e420c23341b7dac5f30b3646"
NS = "AxiomaticGW.BlowupTwoHigherNumbers."
IDS = (4, 30, 31, 56, 81, 106, 113, 114, 118, 122, 126)


def modules():
    """Yield the exact source bytes in dependency order."""
    def read(name):
        return (ROOT / "bl2-triple-line-point" / (name + ".lean")).read_text()

    yield "higher.Base", read("Base")
    yield "higher.Calibration", read("Calibration")
    for index, degree in ((1, 1), (4, 2), (10, 3)):
        text = read("Curve1").replace("coefficients1", f"coefficients{index}")
        yield f"marked.Curve{index}", text.replace("![0, 0, 1]", f"![0, 0, {degree}]")
    yield "higher.Checked", read("Checked")
    for j in range(10):
        text = read("Square54G0").replace("source54At0", f"source54At{j}")
        yield f"marked.Square54G{j}", text.replace("(.point) 1 0 =", f"(.point) 1 {j} =")
    yield "higher.Square054", read("Square054")
    yield "marked.Input54", read("Input54")
    yield "marked.Uses54", read("Uses54")


def triple_unit_ancestor():
    """Check the ten raw terms of the unit ancestor before any descendant transfer."""
    base = ROOT / "bl2-triple-line-point"
    yield "higher.Base", (base / "Base.lean").read_text()
    graph = (base / "Square54G0.lean").read_text().replace("(.point) 1 0 =", "(.unit) 3 0 =")
    for j in range(10):
        text = graph.replace("source54At0", f"source50At{j}")
        yield f"marked.Square50G{j}", text.replace("(.unit) 3 0 =", f"(.unit) 3 {j} =")
    square = (base / "Square054.lean").read_text()
    yield "higher.Square050", square.replace("54", "50").replace("(.point) 1", "(.unit) 3")


def line_modules():
    def read(name):
        return (ROOT / "f1-line-exceptional-point" / (name + ".lean")).read_text()

    yield "graded.Square", read("Square")
    yield "assembly.Base", read("Base")
    yield "assembly.Known", read("Known")
    yield "leading.Leading099Data", read("Leading099Data")
    for j in range(11):
        text = read("Leading099G00").replace("graph99At0", f"graph99At{j}")
        yield f"leading.Leading099G{j:02}", text.replace("0 = signed99 0", f"{j} = signed99 {j}")
    yield "leading.Leading099", read("Leading099")
    yield "assembly.Pair099", read("Pair099")


def hyperplane_modules():
    base = ROOT / "f1-hyperplane-pairs"
    archive = (base / "Components.md").read_text()
    yield from re.findall(r"^## (components\.\w+)\n\n```lean\n(.*?)^```$", archive, re.M | re.S)
    for index in (188, 189, 219, 220):
        owner = f"hyper.Square{index}"
        data = (base / "Square188Base.lean").read_text()
        yield owner + "Base", data.replace("188", str(index))
        term = (base / "Square188G00.lean").read_text().replace("188", str(index))
        for j in range(11):
            yield owner + f"G{j:02}", term.replace("zero0", f"zero{j}").replace("term 0", f"term {j}")
        yield owner, (base / "Square188.lean").read_text().replace("188", str(index))
    yield "hyper.Pairs", (base / "Pairs.lean").read_text()
    yield "hyper.Exact", (base / "Exact.lean").read_text()


def pullback_modules():
    """The pullback of H has seven nonzero subcurves in the effective basis."""
    base = ROOT / "bl2-triple-line-point"
    owners = ROOT / "bl2-pullback-point"
    curves = {1: [0, 0, 1], 2: [0, 1, 0], 3: [1, 0, 0], 5: [0, 1, 1],
              7: [1, 0, 1], 8: [1, 1, 0], 15: [1, 1, 1]}
    template = (base / "Base.lean").read_text()
    window = ",\n    ".join("!" + str(b) for b in curves.values())
    yield "higher.Base", template.replace("![0, 0, 1],\n    ![0, 0, 2],\n    ![0, 0, 3]", window)
    yield "higher.Calibration", (base / "Calibration.lean").read_text()
    for index, curve in curves.items():
        text = (base / "Curve1.lean").read_text().replace("coefficients1", f"coefficients{index}")
        yield f"marked.Curve{index}", text.replace("![0, 0, 1]", "!" + str(curve))
    yield "higher.Checked", (owners / "Checked.lean").read_text()
    yield "higher.Lower", (owners / "Lower.lean").read_text()
    square = (owners / "Square079.lean").read_text()
    raw = square.split("private def raw79 : Fin 10 → ℚ :=\n  ![")[1].split("]")[0].split(", ")
    for j, value in enumerate(raw):
        text = (base / "Square54G0.lean").read_text().replace("source54At0", f"source79At{j}")
        yield f"marked.Square79G{j}", text.replace(
            "![0, 0, 3] (.point) 1 0 = (0)", f"![1, 1, 1] (.point) 1 {j} = ({value})")
    yield "higher.Square079", square
    yield "marked.Input79", (owners / "Input79.lean").read_text()
    yield "marked.Uses79", (owners / "Uses79.lean").read_text()


TRACKS = {
    "triple-unit-ancestor": (triple_unit_ancestor,
                             "2bcd21fd45335e2cb1ad597dae344b89a6bef8bd53cd24d1a81656aa9be499fd",
                             11, NS + "ancestor", (50,)),
    "pullback": (pullback_modules, "75c3fbb9cf1cc40bf20963d98116df264c8673a9e8cda2ab7b46d05593fbcf86",
                 40, NS + "row", (1535, 1561, 1562, 1585, 1599, 1603, 1623, 1627, 1634, 1635, 1639)),
    "line": (line_modules, LINE_PIN, 16, "AxiomaticGW.GKM.F1Interior.Assembly.claim", (99, 106)),
    "triple-line": (modules, PIN, 27, NS + "row", IDS),
    "hyperplane": (hyperplane_modules, "c4e6efd947578394d6b6262f31edcdd43721baba95569836ebb9ccc77e43002d",
                   139, "exact", (188, 189, 190, 219, 220, 221, 222)),
}


def sources(track):
    generate, pin, *_ = TRACKS[track]
    packet = dict(generate())
    digest = sha256()
    for module, text in packet.items():
        digest.update(f"{module} {sha256(text.encode()).hexdigest()}\n".encode())
    if digest.hexdigest() != pin:
        raise ValueError(f"Changed {track} proof sources")
    return packet


def audit(text, output):
    scope = re.findall(r"^namespace ([\w.]+)$", text, re.M)
    prefix = scope[0] + "." if scope else ""
    if "open AxiomaticGW.GKM.F1Interior.Graded\n" in text:
        prefix = "AxiomaticGW.GKM.F1Interior.Graded."
    required = [prefix + s for s in re.findall(r"^#print axioms (\w+)$", text, re.M)]
    reports = re.findall(r"^'([^']+)' (?:depends on|does not depend)", output, re.M)
    if reports != required or "error:" in output or "warning:" in output:
        raise ValueError("Unexpected Lean diagnostics or missing proof audit\n" + output[-1200:])
    return {name: checked_axioms(output, name) for name in reports}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("track", choices=tuple(TRACKS))
    track = parser.parse_args().track
    reports = {}
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for name, text in sources(track).items():
            src = root / (name.replace(".", "/") + ".lean")
            src.parent.mkdir(exist_ok=True)
            src.write_text(text)
            obj = src.with_suffix(".olean")
            result = replay_lean(src, module_root=root, object_file=obj)
            if result.returncode or not obj.is_file() or src.read_text() != text:
                raise ValueError(f"Failed to replay {name}\n" + result.stdout[-1600:])
            reports.update(audit(text, result.stdout))
    _, _, count, prefix, indices = TRACKS[track]
    if len(reports) != count or any(prefix + str(i) not in reports for i in indices):
        raise ValueError(f"Incomplete {track} proof")
    if track == "triple-unit-ancestor":
        print("Verified the vanishing unit ancestor at (0,0,3), power 5. Descendant transfer remains separate.")
    else:
        print(track, "verified ordered rows", indices)


if __name__ == "__main__":
    main()
