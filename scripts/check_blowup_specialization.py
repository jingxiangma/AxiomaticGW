#!/usr/bin/env python3
"""Check complete two-character sums against ordered blowup replay results.

The comparison is independent of the Lean ancestor-transfer calculation. The
fixed-point frame and Hodge seeds are shared with the project's GKM work.
No specialization or geometric theorem is inferred from numerical agreement.
"""
import argparse
from fractions import Fraction
from pathlib import Path

from blowup_phase2_work import BASE, ENV, completed, pinned
from blowup_source_bundle import decode
from check_gkm_inputs import RationalFunction, character, integer, multiply_polynomials, polynomial, require
from gkm_research_query import regular_presentation
from gw_query import validate

PIN = "9b40d3517a809540a4e805b72353445d5740e047f8d0e4d01fd9850e2e4a0ec3"
PACKETS = {"f1-line": ("X1", (1, 1), 15), "bl2-triple": ("X2", (0, 0, 3), 42)}


def sparse(poly):
    return [[list(k), [c.numerator, c.denominator]] for k, c in sorted(poly.items()) if c]


def specialize(row):
    """Expand the factored denominator and recover the constant by polynomial division."""
    factors = row["denominator_factors"]
    scale = integer(row["scale"])
    require(scale > 0 and len(row["numerator"]) == len(factors) + 1, "Invalid homogeneous presentation")
    numerator = {(len(factors) - i, i): Fraction(integer(c)) for i, c in enumerate(row["numerator"])}
    denominator = {(0, 0): Fraction(scale)}
    for factor in factors:
        denominator = multiply_polynomials(denominator, character(factor).numerator)
    require(denominator, "Zero denominator")
    submitted = dict(numerator=sparse(numerator), denominator=sparse(denominator))
    regular = regular_presentation(submitted)
    quotient = RationalFunction(polynomial(regular["numerator"]), polynomial(regular["denominator"]))
    value = quotient.ordinary()
    require(RationalFunction(polynomial(submitted["numerator"]), denominator) == value,
            "The complete fraction depends on the weights")
    return value


def regenerate(tag, beta, rows, profiles):
    """Optional arithmetic comparison using the separate localization implementation."""
    import blowup_character_sum as arithmetic
    import blowup_localization_check as producer

    pinned(Path(arithmetic.__file__), "56669a6541078087cabb251f12b591c9be420755d839d9bda6da772a041212ef")
    pinned(Path(producer.__file__), "1c9caafbce2cf29ffbf52a7ea33d8f1f137a0da102eb381bae5aaf37c3a34494")
    marks = [tuple(map(tuple, r["query"]["insertions"])) for r in rows]
    totals, count = producer.Localization(tag).evaluate(beta, marks)
    require(count == profiles, "Changed localization profile count")
    for key, row in zip(marks, rows):
        total = totals[key]
        require(list(total.coeff) == row["numerator"] and total.scale == row["scale"]
                and list(map(list, total.poles)) == row["denominator_factors"], "Changed full character sum")


def compare(data, recompute=False):
    require(integer(data["version"]) == 1 and [p["packet"] for p in data["packets"]] == list(PACKETS),
            "Wrong comparison corpus")
    for source in ("gkm-inputs-osx-arm64", "gkm-hodge-reduction-exceptional-pair"):
        pinned(ENV / (source + ".json"), data["inputs"][source])
    counts = {}
    for packet in data["packets"]:
        name = packet["packet"]
        tag, beta, profiles = PACKETS[name]
        require(packet["profiles"] == profiles, "Incorrect profile count")
        expected = {r["original_open_index"]: r for r in completed(tag) if r["packet"] == name}
        rows = packet["rows"]
        require(expected and [integer(r["open_index"]) for r in rows] == sorted(expected), "Missing or repeated ordered row")
        for row in rows:
            result = expected[row["open_index"]]
            q, _, _ = validate(row["query"])
            require(q == result["query"] and tuple(q["class"]) == beta, "Misbound ordered query")
            require(specialize(row) == Fraction(*result["ordinary_rational"]), "Different ordinary result")
        if recompute:
            regenerate(tag, beta, rows, profiles)
        counts[name] = len(rows)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recompute", action="store_true", help="also regenerate the sums using the F1 tools")
    data = decode(pinned(BASE / "character-sums.json", PIN))
    print("Matched exact rational functions", compare(data, parser.parse_args().recompute))


if __name__ == "__main__":
    main()
