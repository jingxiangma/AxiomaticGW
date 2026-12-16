#!/usr/bin/env python3
"""Offline replay of both orders of τ₂(1), τ₂(Eᵢ) on the two rulings.

The standalone proof shares the class frame and the zero graph vector with
BlowupRulingUnitExceptional. Lean recomputes the eleven equalities on each
new class and profile. The source digest pins the exact standalone theorem.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from gw_query import checked_axioms, replay_lean

ROOT = Path(__file__).resolve().parents[1]
FRAME = ROOT / "AxiomaticGWTest/GKM/BlowupRulingUnitExceptional.lean"
ARCHIVE = ROOT / "environments/gkm-bl2-positive-plane-energy-two-pairs.json"
SOURCE = "117015885d723b19d806e33b3a0db49842bca54586ab1eb4b83433e6182a2db1"
NS = "AxiomaticGW.GKM.BlowupTwoPositivePlaneEnergyTwoPairs.PointFree"
NATIVE = ((213, 247), (118, 167))


def source():
    """Keep the original table and proof of its binding, varying only the two specializations."""
    archive = ARCHIVE.read_bytes()
    if sha256(archive).hexdigest() != "cda4d46a716392c95c5662b797bf313d883c3c0e0d45088e3036ac94ac3fff79":
        raise ValueError("Review changed ruling archive")
    cases = json.loads(archive)["cases"]
    for axis, pair in enumerate(NATIVE):
        labels = ["unit", f"E{axis + 1}"]
        for flip, n in enumerate(pair):
            r = cases[n]
            if (r["target"] != "X2" or r["genus"] != 2 or r["class"] != [1-axis, axis, 1]
                    or r["labels"] != (labels[::-1] if flip else labels) or r["powers"] != [2, 2]
                    or r["ordinary"] != [1, 1440]):
                raise ValueError(f"Wrong ordered ruling row {n}")
    head, sep, body = FRAME.read_text().partition("/-- Eleven signed contributions")
    if not sep:
        raise ValueError("Missing signed calculation")
    for left, right in (("246 and 214", "213 and 247"), ("166 and 119", "118 and 167"),
                        ("_j2i", "_j8i"), ("profile 2", "profile 8"), ("target 2", "target 8"),
                        ("native 2 ", "native 8 "), ("certified 2 ", "certified 8 ")):
        body = body.replace(left, right)
    result = head + sep + body
    if sha256(result.encode()).hexdigest() != SOURCE:
        raise ValueError("Review changed proof input")
    return result


def audit(output):
    expected = [f"{NS}.checked_j8i{i}" for i in range(2)]
    if (re.findall(r"^'([^']+)' (?:depends on|does not depend)", output, re.M) != expected
            or "warning:" in output or "error:" in output):
        raise ValueError("Expected exactly the two ruling reports without diagnostics")
    return {name: checked_axioms(output, name) for name in expected}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-source", type=Path, help="Only compare a previously exported Lean input")
    args = parser.parse_args()
    text = source()
    if args.check_source:
        if args.check_source.read_bytes() != text.encode():
            raise ValueError("Different Lean input")
        print("Matching standalone source", SOURCE)
        return
    with TemporaryDirectory() as directory:
        path = Path(directory) / "Ruling08.lean"
        path.write_text(text)
        run = replay_lean(path)
        if run.returncode or path.read_text() != text:
            raise ValueError("Lean replay failed\n" + run.stdout[-1600:])
        print(json.dumps(audit(run.stdout), indent=2))
    print("Checked rows 213, 247, 118 and 167, each 1/1440")


if __name__ == "__main__":
    main()
