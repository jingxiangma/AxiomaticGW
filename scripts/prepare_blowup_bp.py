"""Bind the selected canonical BP rows to the exact frozen blowup queries."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
import json
from pathlib import Path
import sys

from blowup_bp_columns import Columns, SOURCE_SHA256
from blowup_canonical_requests import rows
from check_gkm_inputs import require
from prepare_blowup_canonical import PINS, sparse


RANK = {"H": 0, "pt": 1, "N": 2, "E1": 3, "E2": 3}


def select(b, sector):
    d = b[-1]
    if sector == "N":
        source = (b[0]+1, *b[1:])
        return source, {"EHH": Q(3*d, 2), "EEH": Q(-1), "EEE": Q(d, 2),
                        "HHH": Q(-1, 3)}, Q(6*d)
    if sector == "pt":
        return b, {"HHH": Q(1)}, Q(-18*d)
    require(sector in ("E1", "E2"), "Expected a BP sector")
    return b, {"EEE" if sector == "E1" else "E2E2E2": Q(1)}, Q(-18)


def requests(tag):
    for i, r in enumerate(rows(tag)):
        if r["route"] != "new" or r["sector"] == "H":
            continue
        key = tuple(r["query"]["class"]), r["sector"]
        source, weights, pivot = select(*key)
        yield i, r["query"], key, source, weights, pivot


def assemble(c, plan):
    """Collect formal coefficients in order, independent of the proposed solutions."""
    by_labels = defaultdict(list)
    out = {}
    for i, _, _, source, weights, _ in plan:
        out[i] = defaultdict(lambda: defaultdict(Q))
        for name, weight in weights.items():
            by_labels[name].append((i, source, weight))
    for name, targets in by_labels.items():
        labels = (4, 4, 4) if name == "E2E2E2" else tuple(1 if ch == "H" else 3 for ch in name)
        for j in range(20):
            column = c.column(j, labels)
            for i, source, weight in targets:
                for key, coeff in column.get(source, {}).items():
                    out[i][key][j] += weight*coeff
    return out


def order(deg, key):
    b, sector = key
    return b[-1], RANK[sector], deg[b]


def scalar(deg, request, row, values, width=20):
    i, query, key, source, weights, pivot = request
    coeff = {k: sum(v.values()) for k, v in row.items() if any(v.values())}
    require(coeff.get(key) == pivot, f"Pivot mismatch {key}: {coeff.get(key)}")
    constant = coeff.get(None, Q(0))
    result = constant
    earlier = []
    for var in sorted(k for k in coeff if k is not None and k != key and coeff[k]):
        b, f = var
        require(deg[b] <= 12 and order(deg, var) < order(deg, key),
                f"Out-of-order variable {var} in {key}")
        value = values.get(b, {}).get(f, Q(0))
        result += coeff[var]*value
        earlier.append([b, f, str(coeff[var]), str(value)])
    solution = -result/pivot
    require(solution == values.get(key[0], {}).get(key[1], Q(0)),
            f"BP solution differs from localization at {key}: {solution}")
    # Keep cancelled columns too. Absence means the coefficient was zero
    # separately at every paper index of this selected linear combination.
    vectors = [[b, f, [[j, str(x)] for j, x in sorted(row[b, f].items()) if x]]
               for b, f in sorted(k for k in coeff if k is not None)]
    return dict(index=i, query=query, sector=key[1], source=source,
                points=deg[source]-(2 if key[1] == "H" else 1),
                weights={k: str(w) for k, w in weights.items()}, pivot=str(pivot),
                constant=str(constant), constant_columns=[str(row.get(None, {}).get(j, 0)) for j in range(width)],
                vectors=vectors, earlier=earlier, solution=str(solution))


def packet(tag, folder):
    plan = list(requests(tag))
    require(len(plan) == {"X1": 102, "X2": 1445}[tag], "Changed BP assignments")
    c = Columns(tag)
    equations = assemble(c, plan)
    return finish(c, folder, plan, equations, 20, "bp", SOURCE_SHA256)


def finish(c, folder, plan, equations, width, relation, digest):
    tag = c.tag
    values = sparse(tag, folder)
    values[c.zero] = {name: Q(-1, 960 if name == "H" else 2880)
                      for name in c.labels if name == "H" or name.startswith("E")}
    checked = [scalar(c.deg, r, equations.pop(r[0]), values, width) for r in plan]
    extensions = [[g, b, str(d[b])] for g, d in enumerate(c.inputs)
                  for b in c.curves if c.deg[b] == 13 and b in d]
    return dict(schema=1, target=tag, status="arithmetic only", **{relation+"_sha256": digest},
                labels={"H": "H", "E": "E1", "E2": "E2"}, candidates_sha256=PINS[tag],
                nonzero_lower_genus_extension=extensions, ordered=checked)


def save(result, folder, relation):
    tag = result["target"]
    dest = folder/"canonical"/(tag+"-"+relation+".json")
    data = (json.dumps(result, separators=(",", ":"))+"\n").encode()
    if dest.exists():
        require(dest.read_bytes() == data, "Changed BP equations")
    else:
        with dest.open("xb") as f:
            f.write(data)
    cases = result["ordered"]
    print(tag, len(cases), Counter(x["sector"] for x in cases),
          sum(x["solution"] != "0" for x in cases), sha256(data).hexdigest())


if __name__ == "__main__":
    folder = Path(sys.argv[2])
    save(packet(sys.argv[1], folder), folder, "bp")
