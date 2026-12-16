"""Evaluate the polynomial recurrence for one-marked primitive genus-two descendants."""
from collections import defaultdict
from functools import lru_cache

import check_gkm_inputs as codec
import gkm_genus_two_primitive_high as first
import gkm_genus_two_primitive_high_seeds as following
from gkm_three_point_descendants import ROOT, read_report


@lru_cache(maxsize=1)
def _seeds():
    result = defaultdict(dict)
    for archive, module in (("gkm-genus-two-primitive-high.json", first),
                            ("gkm-genus-two-primitive-high-seeds.json", following)):
        raw = (ROOT / "environments" / archive).read_bytes()
        _, grouped = read_report(raw, requests=module.REQUESTS, genus=2, kind=module.KIND)
        for target, rows in grouped.items():
            for row in rows:
                fraction = row["equivariant"]
                codec.require(codec.polynomial(fraction["denominator"]) == codec.ONE,
                              "Expected a polynomial seed with denominator one")
                key = (target, tuple(row["class"]), row["labels"][0])
                result[key][row["powers"][0]] = codec.polynomial(fraction["numerator"])
    return dict(result)


@lru_cache(maxsize=1)
def _recurrence():
    x2, y2 = {(2, 0): 1}, {(0, 2): 1}
    difference2 = {(2, 0): 1, (1, 1): -2, (0, 2): 1}
    add, mul = codec.add_polynomials, codec.multiply_polynomials
    first_symmetric = add(add(x2, y2), difference2)
    second_symmetric = add(mul(x2, y2), mul(add(x2, y2), difference2))
    third_symmetric = mul(mul(x2, y2), difference2)
    return first_symmetric, {pair: -q for pair, q in second_symmetric.items()}, third_symmetric


def polynomial_numerators(target, degree, power, label):
    """Return {power: sparse numerator} from five through the requested power, inclusive."""
    codec.require(codec.integer(power) >= 5, "The genus-two primitive polynomial starts at power five")
    key = (target, tuple(map(codec.integer, degree)), label)
    seeds = _seeds()
    codec.require(key in seeds, "Expected a primitive curve and a retained toric basis state")
    sequence = dict(seeds[key])
    s1, neg_s2, s3 = _recurrence()
    add, mul = codec.add_polynomials, codec.multiply_polynomials
    for p in range(12, power + 1):
        sequence[p] = add(add(mul(s1, sequence[p-2]), mul(neg_s2, sequence[p-4])),
                          mul(s3, sequence[p-6]))
    return {p: [[list(pair), [value.numerator, value.denominator]]
                for pair, value in sorted(sequence[p].items())] for p in range(5, power+1)}


def polynomial_fraction(target, degree, power, label):
    """Return the queried polynomial in the native rational-function packet representation."""
    numerator = polynomial_numerators(target, degree, power, label)[power]
    return {"numerator": numerator, "denominator": [[[0, 0], [1, 1]]]}
