"""Freeze the two genus-two canonical assignments before localization."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from check_gkm_inputs import require
from export_surface_genus_zero_tables import bounded, energy
from gw_query import canonical_family, validate

TARGETS = {"X1": "F1", "X2": "Bl2P2"}


def route(tag, b, e, sector):
    if not b[-1]:
        return "boundary"
    if e <= (3 if tag == "X1" else 1):
        return "existing table"
    if tag == "X2" and e == 2:
        if sector == "pt":
            return "live replay" if b == (0, 1, 1) else "existing point proof"
        if sector == "H" or (sector.startswith("E") and b[-1] == 1):
            if b == (0, 1, 1) and sector != "E2":
                return "depends on live replay"
            return "reuse BP dependencies"
    return "new"


def rows(tag):
    target = TARGETS[tag]
    for b in bounded(target):
        e = energy(target, b)
        if not e:
            continue
        for label in ["H", "pt", "N"] + [f"E{k}" for k in range(1, len(b))]:
            lead = [] if label == "N" else [[label, 1]]
            marks = lead + [["pt", 0] for _ in range(e+(label == "N")-(label == "pt"))]
            q = {"target": tag, "genus": 2, "class": list(b), "insertions": marks}
            require(validate(q)[2] == e and canonical_family(marks, e), "Wrong canonical request")
            yield dict(query=q, sector=label, energy=e, route=route(tag, b, e, label))


def freeze(tag, dest):
    cases = list(rows(tag))
    require(len(cases) == {"X1":192, "X2":2270}[tag], "Wrong assignment")
    data = "".join(json.dumps(r, separators=(",", ":"))+"\n" for r in cases).encode()
    if dest.exists():
        require(dest.read_bytes() == data, "Refusing to replace a changed assignment")
    else:
        with dest.open("xb") as f:
            f.write(data)
    print(tag, sha256(data).hexdigest(), Counter(r["route"] for r in cases))


if __name__ == "__main__":
    freeze(sys.argv[1], Path(sys.argv[2]))
