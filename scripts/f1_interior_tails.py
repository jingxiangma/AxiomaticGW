#!/usr/bin/env python3
"""Stage exact coefficients for F1Interior. This search does not certify a row.

Use the finite calibration recurrence, then invert the unitriangular two-mark
transfer for smaller classes. Return affine forms in the as-yet unevaluated
leading ancestors, with all duplicate marked contributions retained separately.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
import hashlib
from itertools import product
import json
from pathlib import Path

from genus_two_few_marking_requests import requests_for

ENV = Path(__file__).resolve().parents[1] / "environments"
LABELS = ("unit", "H", "E1", "pt")
CODIM = dict(zip(LABELS, (0, 1, 1, 2)))
ZERO, E, F, H = (0, 0), (1, 0), (0, 1), (1, 1)
INPUTS = {
    "genus-two-classical-pair-basis": "33f9dd559a6c36a399d76a78906462c85253ad2c93c0a4137736f48083ef57d2",
    "genus-two-energy-one": "a3df231d02fae5d3842b2c4c2d0bb9e7b60e2f6cd951d14fe8947f2bec41751d",
    "f1-double-exceptional-pairs": "cde6f80667a417c267ee9687fe9b707cde5c3da8a104dca5e70be89b9c7643da",
    "f1-fiber-pairs": "c8d06640ee690ec6f86cc370964c2c3cfba863432cfca16bb5b3009c3656e092",
    "f1-higher-exceptional": "a34783b3e7e394825e9f045bbbd2e137000550420e7aa8352b2bafa74264e142",
    "f1-line-singletons": "5e0a3df9c82b543d1fc6940102da0f31b63e8ca28019738a3398c398e7999a22",
    "f1-higher-hyperplane": "0387027cfb1c2dd26d6bf22d12c2fbe38cb434226ebef28d344aeb8eb83f9f34",
}


def energy(b):
    return b[0] + 2*b[1]


def splittings(b):
    for e, f in product(range(b[0]+1), range(b[1]+1)):
        if e or f:
            yield (b[0]-e, b[1]-f), (e, f)


# Row is the raised output, column the input. The exceptional metric is negative.
CUP = {("H", "unit"): 3, ("E1", "unit"): -1, ("pt", "H"): 3, ("pt", "E1"): 1}
FIRST = {
    E: {("E1", "E1"): -1},
    F: {("unit", "H"): 1, ("unit", "E1"): 1, ("H", "pt"): 1, ("E1", "pt"): -1},
    H: {("unit", "pt"): 1},
}


@cache
def matrix(n, b, row, col):
    """SurfaceDescendant.reconstructedCalibrationMatrix for positive n and b."""
    if n == 1:
        return Q(FIRST.get(b, {}).get((row, col), 0))
    z = Q(0)
    for k in LABELS:
        z -= matrix(n-1, b, row, k) * CUP.get((k, col), 0)
        for main, tail in splittings(b):
            coeff = (CUP.get((row, k), 0) if main == ZERO
                     else energy(main) * matrix(1, main, row, k))
            z += coeff * matrix(n-1, tail, k, col)
    return z / energy(b)


def mark(b, a):
    label, power = a
    yield b, a, Q(1)
    for main, tail in splittings(b):
        for n in range(1, power+1):
            for state in LABELS:
                c = matrix(n, tail, state, label)
                if c:
                    if n + CODIM[label] != energy(tail) + CODIM[state]:
                        raise ValueError("Matrix violates the grading")
                    yield main, (state, power-n), c


def proper(b, marks):
    """Apply the second cut to the remaining class, including simultaneous cuts."""
    a, d = marks
    for main, x, c in mark(b, a):
        for rest, y, w in mark(main, d):
            if rest != b:
                yield (rest, tuple(sorted((x, y)))), c*w


def degree(m):
    return CODIM[m[0]] + m[1]


def frame():
    for b, powers, labels in requests_for("X1"):
        marks = tuple(zip(labels, powers))
        if energy(b) > 2 and len(marks) == 2 and min(map(degree, marks)) >= 2:
            if b[1] or "pt" not in labels:
                yield b, marks


def known():
    values = {}
    for source, digest in INPUTS.items():
        raw = (ENV / f"gkm-{source}.json").read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"Changed source {source}")
        for case in json.loads(raw)["cases"]:
            if case["target"] != "X1" or case["genus"] != 2:
                continue
            b = tuple(case["class"])
            if len(case["labels"]) != len(case["powers"]):
                raise ValueError("Incomplete marking")
            marks = tuple(sorted(zip(case["labels"], case["powers"])))
            if sum(map(degree, marks)) != energy(b) + 1 + len(marks):
                continue
            v = Q(*case["ordinary"])
            if values.setdefault((b, marks), v) != v:
                raise ValueError(f"Inconsistent values for {b}, {marks}")
    return values


def descendant(values, b, marks):
    if (b, marks) in values:
        return values[b, marks]
    if b[1] == 0 and b[0] > 0 and any(x == "pt" for x, _ in marks):
        return Q(0)
    if energy(b) != 3 or min(map(degree, marks)) >= 2:
        raise ValueError(f"Missing lower-degree query {b}, {marks}")

    def single(x):
        if x == "pt" and b[1] == 0:
            return Q(0)
        return values[b, ((x, 5-CODIM[x]),)]

    a, (x, _) = sorted(marks, key=degree)
    v = single(x)
    if a == ("unit", 0):
        return v
    if a == ("unit", 1):
        return 3*v
    if a == ("H", 0):
        correction = single("H") if x == "unit" else single("pt") if x == "H" else 0
        return b[1]*v + correction
    if a == ("E1", 0):
        correction = single("E1") if x == "unit" else -single("pt") if x == "E1" else 0
        return (b[1]-b[0])*v + correction
    raise ValueError(f"Unrecognized reduction {a}")


def inverse(rows):
    values = known()
    first = {}
    for i, (b, marks) in enumerate(rows):
        first.setdefault((b, tuple(sorted(marks))), i)

    @cache
    def ancestor(key):
        if key in first:
            return {first[key]: Q(1)}
        b, marks = key
        # A = D - proper tails. Strict energy decrease at each recursion.
        form = defaultdict(Q)
        form[None] = descendant(values, b, marks)
        for child, c in proper(b, marks):
            for j, w in ancestor(child).items():
                form[j] -= c*w
        return {j: w for j, w in form.items() if w}

    return ancestor


def rational(q):
    return [q.numerator, q.denominator]


def affine(form):
    return {"constant": rational(form.get(None, Q(0))),
            "leading": [[i, rational(form[i])] for i in sorted(set(form) - {None})]}


def packet(queries):
    rows = list(frame())
    ordered = [{"target": "X1", "genus": 2, "class": list(b), "insertions": list(map(list, marks))}
               for b, marks in rows]
    if len(ordered) != 239 or ordered != queries:
        raise ValueError("Expected the 239 exact F1Interior requests in order")
    solve = inverse(rows)
    keys = sorted({k for b, m in rows for k, _ in proper(b, m)})
    index = {key: j for j, key in enumerate(keys)}
    terms = []
    for i, (b, marks) in enumerate(rows):
        tails = list(proper(b, marks))
        if Counter(tails) != Counter(proper(b, marks[::-1])):
            raise ValueError(f"Order mismatch at {i}")
        form = defaultdict(Q)
        for key, c in tails:
            for j, w in solve(key).items():
                form[j] += c*w
        lead, = solve((b, tuple(sorted(marks))))
        terms.append({"query": queries[i], "leading": lead,
                      "cuts": [[index[key], rational(c)] for key, c in tails],
                      "correction": affine({j: w for j, w in form.items() if w})})
    return {"schema_version": 1, "kind": "axiomatic_gw.f1_interior_tail_candidates",
            "status": "Exploration only. No new numerical row is certified.",
            "inputs": INPUTS, "proper_ancestors": [
                {"class": b, "marks": m, "candidate": affine(solve((b, m)))} for b, m in keys],
            "ordered": terms}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("queries", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    raw = args.queries.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "44f9dba31429c25450a887f46a296c4770eb52f18dd02081a6814fbd33c07cf7":
        parser.error("Expected the held X1-interior.jsonl")
    data = packet([json.loads(line) for line in raw.splitlines()])
    text = json.dumps(data, separators=(",", ":"), sort_keys=True) + "\n"
    if args.check:
        if args.output.read_text() != text:
            parser.error("Tail candidates changed")
    else:
        with args.output.open("x") as stream:
            stream.write(text)
    print(len(data["ordered"]), "ordered rows,", len(data["proper_ancestors"]), "proper ancestors,",
          sum(len(r["cuts"]) for r in data["ordered"]), "terms")


if __name__ == "__main__":
    main()
