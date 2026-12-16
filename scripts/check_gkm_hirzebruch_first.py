#!/usr/bin/env python3
"""Compare positive original descendants with the genus-one 2E archive on F1.

Insert a cotangent power in the raw primary terms before integrating the
elliptic source. This checks integrated values, leaving class equality open.
Run offline with the pinned Sage Python. The default power is one.
"""

import argparse
from contextlib import contextmanager
from importlib.metadata import version
import os
from pathlib import Path
import sys

from check_gkm_inputs import RationalFunction as RF, check_report, integer, require
from export_gkm_inputs import digest, producer_source, target_specifications
from gkm_elliptic_cover_class import _sage_workspace
from gkm_elliptic_pair_validation import _moment
from gkm_hirzebruch_elliptic_export import CURVE, TARGET
from gkm_hirzebruch_elliptic_validation import ordered_rows, validate
from gkm_locus_inventory import canonical_incidence
from gkm_novikov_action import request
import gkm_semisimple_action as jet
from gkm_stable_locus_class import field_value
from gkm_stable_locus_replay import fraction


def positive(value):
    """Parse a positive integer exponent on the command line."""
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("Expected a positive power")
    return n


def predict(row, power):
    """Integrate one validated locus over QQ(x,y) in all four basis columns."""
    require(integer(power) > 0, "Expected a positive power")
    marked = row["marked_vertex"]
    old = []
    scale = RF.constant(1)
    if row["vertices"][marked]["genus"]:
        old = [power]
    else:
        weights = row["vertex_factors"][marked]["incident_edge_weights"]
        if len(weights) == 2:
            # The old cotangent on a trivalent rational vertex vanishes.
            return [RF.constant(0) for _ in row["insertions"]]
        # The moving tip's cotangent is dual to the incident tangent.
        weight, = weights
        scale = jet.power(fraction(weight) * -1, power)
    integral = RF.constant(0)
    for term in row["terms"]:
        moment = _moment([*old, *term["flags"]], term["hodge"])
        if moment:
            integral += fraction(term["coefficient"]) * moment
    return [scale * integral * fraction(insertion) / 24 for insertion in row["insertions"]]


def _setup(producer, frame, environment):
    from sage.all import Fan, LaurentPolynomialRing, PolynomialRing, QQ, ZZ, vector
    from sage.version import version as sage_version
    from admcycles.admcycles import set_online_lookup, set_online_lookup_default

    require(sage_version == environment["sage"] and version("admcycles") == environment["admcycles"],
            "Changed Sage/admcycles environment")
    set_online_lookup(False)
    set_online_lookup_default(False)
    sys.path.insert(0, str(producer))
    try:
        import gkm_localization
        from gkm_localization import StableMapsGKM, toric_target_from_fan
    finally:
        sys.path.pop(0)
    require(Path(gkm_localization.__file__).resolve().parent == producer / "gkm_localization",
            "Imported a different producer")

    spec, = (s for s in target_specifications() if s["id"] == TARGET)
    ring = LaurentPolynomialRing(ZZ, names=("x", "y"))
    field = PolynomialRing(QQ, names=("x", "y")).fraction_field()
    target = toric_target_from_fan(Fan(cones=spec["cones"], rays=spec["rays"]), ring,
                                   curve_basis=spec["curves"], name=TARGET)
    points = sorted(target.fixed_points())
    require(points == list(map(tuple, frame["points"])) and frame["basis"] == ["unit", "H", "E1", "pt"],
            "Changed fixed points or basis")

    def state(values):
        return target.cohomology_class({p: ring(values[j]) for j, p in enumerate(points)})

    return field, points, vector(ZZ, CURVE), StableMapsGKM(target), state


def _native(frame, packet, power, field, points, beta, maps, state):
    states = [state([field_value(field, row[i]) for row in frame["basis_to_fixedpoint"]])
              for i in range(len(packet["basis"]))]
    pending = {row["id"]: (reverse, slot, row) for reverse, slot, row in ordered_rows(packet)}
    totals = [field.zero()] * len(states)
    nonzero = 0
    for locus in maps.fixed_loci(1, 1, beta):
        require(locus.genus() == 1 and locus.marked_points() == 1 and locus.degree() == beta,
                "Changed genus, arity or curve")
        vertices, edges = canonical_incidence(locus, points)
        key = digest({"target": TARGET, "vertices": vertices, "edges": edges})
        require(key in pending, f"Unexpected or repeated native locus {key}")
        reverse, slot, row = pending.pop(key)
        predictions = predict(row, power)
        for i, state in enumerate(states):
            actual = field(locus.localization_contribution([(power, state)]))
            predicted = field_value(field, jet.encode(predictions[i]))
            require(actual == predicted, f"Descendant mismatch at {power=}, {reverse=}, {slot=}, "
                    f"{packet['basis'][i]}: got {actual}, expected {predicted}")
            totals[i] += actual
            nonzero += int(actual != 0)
    require(not pending, "Missing native loci " + ", ".join(sorted(pending)))
    for i, state in enumerate(states):
        require(field(maps.integrate(1, 1, beta, [(power, state)])) == totals[i],
                f"Incorrect descendant total for {packet['basis'][i]} at {power=}")
    if power == 1:
        require(all(value == 0 for value in totals), "The first descendant totals must vanish")
    return nonzero, totals


@contextmanager
def native_target(checkout):
    """Pinned F1, curve 2E and exact character field for both genus-zero and genus-one checks."""
    producer, pin = producer_source(checkout)
    frame, source = jet.frame_request(TARGET)
    require(pin == source["producer"], "Producer differs from the pinned fixed-point frame")
    check_report(jet.decode(jet.INPUT.read_bytes()))
    tmp = Path(_sage_workspace().name)
    keys = ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")
    old = {key: os.environ.get(key) for key in keys}
    try:
        for key in keys:
            (tmp / key).mkdir(exist_ok=True)
            os.environ[key] = str(tmp / key)
        (tmp / "DOT_SAGE" / "admcycles").mkdir(exist_ok=True)
        yield frame, source, _setup(producer, frame, source["environment"])
    finally:
        for key, value in old.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def check(checkout, archive, power=1):
    """Verify the primary inventory and compare every signed descendant in QQ(x,y)."""
    require(integer(power) > 0, "Expected a positive power")
    packet = validate(archive.read_bytes(), request(TARGET, 2, 2))
    with native_target(checkout) as (frame, source, native):
        require(source["producer"] == packet["source"] and source["state_bundle_sha256"] == packet["frame_sha256"],
                "Archive does not match the native checkout and fixed-point frame")
        return _native(frame, packet, power, *native)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--producer", required=True, type=Path)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--power", type=positive, default=1)
    args = parser.parse_args()
    try:
        nonzero, totals = check(args.producer, args.archive, args.power)
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.exit(1, str(error) + "\n")
    print(f"Checked power {args.power} on 16 loci × 4 states ({nonzero} nonzero), "
          f"totals [unit, H, E1, pt] = {totals}")


if __name__ == "__main__":
    main()
