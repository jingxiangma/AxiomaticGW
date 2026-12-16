#!/usr/bin/env python3
"""Compare the two-marked elliptic rational-tail trace over QQ(x,y), offline.

Run with python3 -B scripts/check_gkm_elliptic_tail_trace.py.
The comparison is on the divisor coefficient, before any integration or
specialization. It is a regression of the archived primitive window only.
"""
from itertools import product

from check_gkm_inputs import RationalFunction as RF, character, matrix, require
import gkm_primitive_quadratic as quadratic
from gkm_semisimple_action import frame_request
from gkm_stable_locus_factors import wall_factors


# A signed nonzero test for every full curve vector in the retained window.
EXAMPLES = {
    "X0": {(1,): ("pt", "pt", 1)},
    "X1": {(1, 0): ("E1", "E1", -1)},
    "X2": {(1, 0, 0): ("E1", "E1", -1), (0, 1, 0): ("E2", "E2", -1),
           (0, 0, 1): ("H", "E1", -1)},
}


def endpoints(frame, beta):
    """Use the normal bundle of each single cover, retaining both orientations."""
    weights = {}
    for edge in frame["edges"]:
        if edge["class"] != beta:
            continue
        i, k = edge["source"], edge["target"]
        cover = {"vertices": [{"image": i}, {"image": k}], "edges": [[0, 1, 1]]}
        (_, _, moving), = wall_factors(cover, frame)
        w = character(edge["weight"])
        for p, q, flag in ((i, k, w), (k, i, -1 * w)):
            require(p != q and (p, q) not in weights, "Repeated or degenerate oriented wall")
            euler = RF.from_json(frame["euler"][p])
            weights[p, q] = -1 * moving * euler / (flag * flag)
    require(weights, f"No fan wall for {beta}")
    return weights


def check(target):
    raw = (quadratic.DIRECTORY / "gkm-primitive-quadratic" / f"{target}.json").read_bytes()
    packet = quadratic.check_native(target, raw)
    frame, _ = frame_request(target)
    labels = frame["basis"]
    n = len(labels)
    points = range(n)
    zero, *positive = packet["rows"]
    # Use the packet's zero-curve transport for the loop and the fan's own
    # restriction table for the four placements of the two external marks.
    a = matrix(zero["surface_to_projector"], n)
    b = matrix(frame["basis_to_fixedpoint"], n)
    unit = labels.index("unit")
    require(all(a[i][unit] == b[i][unit] == 1 for i in points), f"{target} changed flat unit")
    require([tuple(row["class"]) for row in positive] == sorted(EXAMPLES[target]),
            f"{target} changed primitive directions")
    for row in positive:
        beta = row["class"]
        name = f"{target} {beta}"
        loop = matrix(row["r_matrix"][1], n)
        weights = endpoints(frame, beta)
        # The full trace cannot detect a global transposition of the loop.
        # Check the ordered coefficient first, including inactive pairs.
        for i, k in product(points, repeat=2):
            if i != k:
                require(loop[i][k] == weights.get((i, k), 0), f"{name} wrong edge {i} -> {k}")
        traces = {}
        for j, l in product(points, repeat=2):
            pair = labels[j], labels[l]
            trace = sum(loop[i][k] * (a[i][j] + (-1) * a[k][j]) * (a[i][l] + (-1) * a[k][l])
                        for i, k in product(points, repeat=2) if i != k)
            fan = sum(c * (b[p][j] * b[p][l] + b[q][j] * b[q][l]
                           + (-1) * b[p][j] * b[q][l] + (-1) * b[q][j] * b[p][l])
                      for (p, q), c in weights.items())
            require(trace == fan, f"{name} tail trace differs for {pair}")
            if "unit" in pair:
                require(trace == 0, f"{name} nonzero unit trace for {pair}")
            traces[pair] = trace
        first, second, expected = EXAMPLES[target][tuple(beta)]
        require(traces[first, second] == expected, f"{name} changed nonzero example")
        count = sum(t != 0 for t in traces.values())
        print(f"{name} verified {n*n} ordered pairs, {count} nonzero, "
              f"{2*n-1} unit zeros, ({first}, {second}) = {expected}")


if __name__ == "__main__":
    for surface in EXAMPLES:
        check(surface)
