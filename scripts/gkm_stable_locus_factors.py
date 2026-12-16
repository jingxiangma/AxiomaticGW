"""Recover the stable-locus amplitude directly from the audited toric surface tables."""
from fractions import Fraction
from math import factorial, prod

from check_gkm_inputs import RationalFunction as RF, polynomial, require
from gkm_semisimple_action import power


def from_report(value):
    return RF(polynomial(value["numerator"]), polynomial(value["denominator"]))


def character(pair):
    return RF({exponent: Fraction(coefficient) for exponent, coefficient in zip(((1, 0), (0, 1)), pair)
               if coefficient})


def normal_weight(wall, walls_by_endpoints):
    """Transverse character at the source of the canonical surface wall."""
    (point, _, _), = wall["normal_bundles"]
    transverse = walls_by_endpoints[frozenset((wall["source"], point))]
    sign = 1 if transverse["source"] == wall["source"] else -1
    return [sign * a for a in transverse["weight"]]


def wall_factors(request, target):
    """Evaluate the existing oriented multiple-cover formula in the canonical wall order."""
    walls = {frozenset((w["source"], w["target"])): w for w in target["edges"]}
    covers = []
    for v, w, degree in request["edges"]:
        endpoints = [request["vertices"][j]["image"] for j in (v, w)]
        wall = walls[frozenset(endpoints)]
        u = character(wall["weight"]) / degree
        n = character(normal_weight(wall, walls))
        k = degree * wall["normal_bundles"][0][2]
        if k >= 0:
            normal = RF.constant(1) / prod((n + u * -j for j in range(k + 1)), start=RF.constant(1))
        else:
            normal = prod((n + u * j for j in range(1, -k)), start=RF.constant(1))
        factor = RF.constant(Fraction((-1)**degree, factorial(degree)**2)) * normal / power(u, 2*degree)
        covers.append((target["edges"].index(wall), degree, factor))
    return covers


def check_factors(request, target, factors):
    """Check the three reported products separately, including zero state restrictions."""
    covers = wall_factors(request, target)
    require(prod((f for _, _, f in covers), start=RF.constant(1)) == from_report(factors["moving_edges"]),
            "Moving-edge product differs from the toric multiple-cover formula")
    tangent = RF.constant(1)
    insertions = RF.constant(1)
    for i, vertex in enumerate(request["vertices"]):
        p = vertex["image"]
        valence = sum(int(v == i) + int(w == i) for v, w, _ in request["edges"])
        tangent *= power(RF.from_json(target["euler"][p]), valence)
        for m in vertex["marks"]:
            state = target["basis"].index(request["insertions"][m-1][0])
            insertions *= RF.from_json(target["basis_to_fixedpoint"][p][state])
    require(tangent == from_report(factors["tangent_normalization"]),
            "Tangent normalization differs from the vertex Euler powers")
    require(insertions == from_report(factors["insertions"]),
            "Insertion product differs from the restrictions of the ordered surface states")
