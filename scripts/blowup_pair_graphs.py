#!/usr/bin/env python3
"""Prepare signed two-marked blowup graph terms for Lean.

Use the fixed raw pushforward columns from admcycles. No candidate answer
or native localization value is an input to the graph calculation.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
import hashlib
import json
from pathlib import Path

from explore_surface_degree_zero import constant_value
from explore_surface_getzler import curve_assignments
from export_surface_genus_zero_tables import energy, lattice


ENV = Path(__file__).resolve().parents[1] / "environments"
PINS = {
    "genus-two-psi-square-exploration": "6b9c75fd1555575fd036348e943881f6ba5cb8e83b7b7f51e64f7448286e5e1d",
    "genus-two-psi-product-exploration": "b22e8c432358044fec84188b96a5747cdf3ff14d4317686ebe6c661d62fe85b0",
    "surface-genus-zero-primary-tables": "d710f97e36fee1f9a30b2e5993af87ee6fb6674c3447b5097c1137d41790ebff",
    "surface-genus-one-primary-tables": "69221d38c429ad7c466d40c03595ac979469171d719bb533fe4afdbb1d1a4a3d",
}
TARGET = {"X1": "F1", "X2": "Bl2P2"}


def pinned(name):
    raw = (ENV / (name + ".json")).read_bytes()
    if hashlib.sha256(raw).hexdigest() != PINS[name]:
        raise ValueError("Changed input " + name)
    return json.loads(raw)


@cache
def boundary(kind):
    packet = pinned("genus-two-psi-" + kind + "-exploration")
    if packet["normalization"] != "raw_gluing_pushforward":
        raise ValueError("Expected raw gluing pushforwards")
    return [(graph, Q(*packet["boundary"][graph["index"]])) for graph in packet["graphs"]
            if packet["boundary"][graph["index"]][0]]


@cache
def primary_table(target, g):
    name = ("zero", "one")[g]
    cases = pinned(f"surface-genus-{name}-primary-tables")["cases"]
    case, = (c for c in cases if c["target"] == target)
    return {tuple(r["curve"]): Q(*r["value"]) for r in case["rows"] if r["energy"] > 0}


@cache
def splits(b, n):
    return tuple(curve_assignments(b, n))


def sort_code(mark, count):
    # Internally use the component table order 1, H, pt, E_i.
    # Lean's square selection uses Nat.pair in the order 1, H, E_i, pt.
    x, k = mark
    j = count-1 if x == 2 else x-1 if x >= 3 else x
    return k*k+j if j < k else j*j+j+k


def codim(x):
    return 2 if x == 2 else int(x != 0)


class Contractions:
    def __init__(self, tag):
        self.tag = tag
        self.target = TARGET[tag]
        self.labels = ("unit", "H", "pt", "E1") + (("E2",) if tag == "X2" else ())
        self.dual = (2, 1, 0) + tuple(range(3, len(self.labels)))
        self.states = tuple((x, y, -1 if x >= 3 else 1) for x, y in enumerate(self.dual))

    def vertex(self, g, b, marks):
        return self._vertex(g, b, tuple(sorted(marks)))

    @cache
    def _vertex(self, g, b, marks):
        n = len(marks)
        if n + 2*g <= 2:
            raise ValueError("Unstable vertex in a stable graph")
        if sum(codim(x)+k for x, k in marks) != energy(self.target, b)+g-1+n:
            return Q(0)
        if g == 2:
            # Only the main flag of the rational-tail correction occurs here.
            # These are the one-marked ancestor rows in F1LineSingleton and
            # BlowupTwoRuling.SingletonVertices, including the primitive point zero.
            if n != 1 or marks[0][1] != 1:
                raise ValueError("Outside the audited genus-two singleton window")
            x = marks[0][0]
            if not any(b):
                return Q(-1, 960 if x == 1 else 2880)
            if energy(self.target, b) == 1 and x == 2:
                return Q(0)
            raise ValueError("Missing genus-two input")
        if not any(k for _, k in marks):
            if not any(b):
                return constant_value(("ancestor", g, b, marks), Q)
            if any(x == 0 for x, _ in marks):
                return Q(0)
            coords = lattice(self.target, b)
            value = primary_table(self.target, g)[b]
            for x, _ in marks:
                if x == 1:
                    value *= coords[0]
                elif x >= 3:
                    value *= -coords[x-2]
            return value

        # Cotangent recursion on stable curves. Fix two other occurrences
        # on the opposite side in genus zero, even when their labels agree.
        j = next(j for j, (_, k) in enumerate(marks) if k)
        x, k = marks[j]
        old = ((x, k-1),)
        rest = marks[:j]+marks[j+1:]
        z = Q(0)
        if g == 1:
            z = sum(sign*self.vertex(0, b, old+rest+((u, 0), (v, 0)))
                    for u, v, sign in self.states) * Q(1, 24)
        movable = len(rest) if g else len(rest)-2
        for mask in range(1, 1 << movable):
            left = old + tuple(m for i, m in enumerate(rest) if mask & (1 << i))
            right = tuple(m for i, m in enumerate(rest) if not mask & (1 << i))
            for a, c in splits(b, 2):
                for u, v, sign in self.states:
                    w = self.vertex(0, a, left+((u, 0),))
                    if w:
                        z += sign*w*self.vertex(g, c, right+((v, 0),))
        return z

    @cache
    def component(self, g, b, flags, extra):
        # A flag has separate graph and external powers. Only graph powers
        # contribute a negative correction when pulling back the relation.
        marks = tuple((x, k+d) for x, k, d in flags)
        if extra is None:
            return self.vertex(g, b, marks)
        z = self.vertex(g, b, marks+(extra,))
        for j, (x, k, d) in enumerate(flags):
            if not k:
                continue
            other = marks[:j]+marks[j+1:]
            for a, c in splits(b, 2):
                for u, v, sign in self.states:
                    tail = self.vertex(0, c, ((x, d), extra, (v, 0)))
                    if tail:
                        z -= sign*tail*self.vertex(g, a, other+((u, k-1),))
        return z

    def graph(self, graph, b, external, extra):
        genera = graph["genus"]
        if any(any(k) for k in graph["kappa"]):
            raise ValueError("Unexpected kappa class")
        flags = [[] for _ in genera]
        for (x, d), v, k in zip(external, graph["leg_vertices"], graph["leg_psi"]):
            flags[v].append((x, k, d))
        total = Q(0)
        for states in product(self.states, repeat=len(graph["endpoints"])):
            entries = [m.copy() for m in flags]
            for (u, v, _), (a, c), (k, l) in zip(states, graph["endpoints"], graph["half_psi"]):
                entries[a].append((u, k, 0))
                entries[c].append((v, l, 0))
            sign = prod(s for _, _, s in states)
            for curves in splits(b, len(genera)):
                for added in (range(len(genera)) if extra is not None else (None,)):
                    w = sign
                    for j, g in enumerate(genera):
                        w *= self.component(g, curves[j], tuple(sorted(entries[j])),
                                            extra if j == added else None)
                        if not w:
                            break
                    total += w
        return total

    def parts(self, query):
        if query["target"] != self.tag or query["genus"] != 2 or len(query["insertions"]) != 2:
            raise ValueError("Expected an ordered genus-two pair on this blowup")
        b = tuple(query["class"])
        marks = [(self.labels.index(x), k) for x, k in query["insertions"]]
        if any(type(k) is not int or k < 0 for _, k in marks):
            raise ValueError("Invalid cotangent power")
        if sum(codim(x)+k for x, k in marks) != energy(self.target, b)+3:
            raise ValueError("Incorrect dimension")
        marks.sort(key=lambda m: sort_code(m, len(self.labels)))
        if all(k == 1 for _, k in marks):
            return [w*self.graph(graph, b, [(x, 0) for x, _ in marks], None)
                    for graph, w in boundary("product")]
        if max(k for _, k in marks) < 2:
            raise ValueError("No marked square or product")
        j = 0 if marks[0][1] >= 2 else 1
        x, k = marks[j]
        main, extra = (x, k-2), marks[1-j]
        # Move the signed fundamental correction to the right hand side.
        correction = Q(0)
        for a, c in splits(b, 2):
            for u, v, sign in self.states:
                tail = self.vertex(0, c, (main, extra, (v, 0)))
                if tail:
                    correction += sign*tail*self.vertex(2, a, ((u, 1),))
        return [correction] + [w*self.graph(graph, b, [main], extra)
                               for graph, w in boundary("square")]


def rational(q):
    return [q.numerator, q.denominator]


def encoded(parts):
    return list(map(rational, parts))


def evaluate(form, leading):
    return Q(*form["constant"]) + sum(leading[i]*Q(*c) for i, c in form["leading"])


def first_blowup(data):
    calc = Contractions("X1")
    rows = data["ordered"]
    roots = {}
    parts = {}
    for i, row in enumerate(rows):
        if row["leading"] == i:
            terms = calc.parts(row["query"])
            roots[i] = sum(terms)
            parts[i] = encoded(terms)
    proper = []
    for j, entry in enumerate(data["proper_ancestors"]):
        b, m = entry["class"], entry["marks"]
        query = {"target": "X1", "genus": 2, "class": b, "insertions": m}
        value = evaluate(entry["candidate"], roots)
        # A terminal is supplied by the inverse transfer only. Leave its graph
        # list absent so a downstream checker must ask for the low-psi proof.
        terms = None
        if sum(k for _, k in m) >= 2:
            terms = calc.parts(query)
            if value != sum(terms):
                raise ValueError(f"Proper ancestor mismatch at {j}")
        proper.append({"key": query, "value": rational(value),
                       "parts": None if terms is None else encoded(terms)})
    ordered = []
    for i, row in enumerate(rows):
        lead = row["leading"]
        query = row["query"]
        origin = rows[lead]["query"]
        if (origin["class"] != query["class"] or
                sorted(origin["insertions"]) != sorted(query["insertions"]) or
                encoded(calc.parts(query)) != parts[lead]):
            raise ValueError(f"Incorrect leading representative at {i}")
        offset = sum((Q(*c)*Q(*proper[j]["value"]) for j, c in row["cuts"]), Q(0))
        if offset != evaluate(row["correction"], roots):
            raise ValueError(f"Incorrect correction at {i}")
        ordered.append({"query": query, "leading": lead, "cuts": row["cuts"],
                        "correction": rational(offset), "candidate": rational(roots[lead]+offset)})
    return {"ordered": ordered, "proper": proper,
            "leading": [{"index": i, "parts": terms, "value": rational(roots[i])}
                        for i, terms in parts.items()]}


def second_blowup(data):
    calc = Contractions("X2")
    out = []
    for row in data["profiles"]:
        a, b = row["ordered"]
        terms = calc.parts(a["query"])
        if (terms != calc.parts(b["query"]) or
                sum(terms) + Q(*row["proper_correction"]) != Q(*row["native"]) or
                sum(terms) != Q(*row["expected_sum"])):
            raise ValueError(f"Ruling mismatch at {row['ruling']}, {row['shape']}")
        out.append({**row, "parts": encoded(terms)})
    return {"profiles": out}


def prepare(folder):
    def read(name, expected):
        raw = (folder / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError("Changed query allocation or coefficient file " + name)
        return json.loads(raw)
    f1 = read("X1-calibration.json", "e6ec32552d417d62f7bdef1ee5a0d592a8a055651b58d3754eea3f64eac351b0")
    x2 = read("X2-point-free-candidates.json", "a717a5e41366b7288bd35d1410fdbd4b7c43d7580fb6727b1ac3e51617243972")
    return {"schema_version": 1, "kind": "axiomatic_gw.blowup_pair_graph_candidates",
            "status": "Unverified graph candidates. Do not count as accepted rows.",
            "graph_inputs": PINS, "tail_inputs": f1["inputs"],
            "X1": first_blowup(f1), "X2": second_blowup(x2)}


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = prepare(args.directory)
    payload = (json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n").encode()
    dest = args.directory / "pair-graphs.json"
    if args.check:
        if dest.read_bytes() != payload:
            parser.error("Graph candidates changed")
    else:
        with dest.open("xb") as output:
            output.write(payload)
    print(len(data["X1"]["leading"]), "first-blowup leading sums,",
          len(data["X2"]["profiles"]), "ruling sums,", hashlib.sha256(payload).hexdigest())


if __name__ == "__main__":
    main()
