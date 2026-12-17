#!/usr/bin/env python3
"""Print open genus-two requests in their original per-surface numbering.

Read-only bookkeeping for the verified Phase 2 checkpoint. The base intervals
index the frozen request manifest, inclusively, from zero. Later certificates
use positions in the original open list. No generated candidate enters this list.
"""
import argparse
from hashlib import sha256
import json
import re
from pathlib import Path

from blowup_transcript import archived, value
from gw_query import checked_axioms
import replay_bl2_ruling_squares as ruling
import replay_blowup_phase2 as replay

ENV = Path(__file__).resolve().parents[1] / "environments"
BASE = ENV / "blowup-phase2"
REQUEST_PIN = "14628e3975ef1c634cd32160ef781cde7692bb483c82de1d6da3efa7680e92ed"
BASE_PINS = {
    "X1": "4866faa5858b6f72353023fe48e220ac7fa65bc29a7277cb41153fa8ac87b0e9",
    "X2": "4e5b6529dd69c1a5f7d8ac7fe19b30e000cd61a6fff918ed2ef007fe37fb8edf",
}
# The two point pairs entered the base set after the original numbering was assigned.
LATE_BASE = {317: 198, 318: 199}
RULINGS = {1230: 246, 1219: 214, 309: 166, 292: 119,
           1218: 213, 1231: 247, 291: 118, 310: 167}
TRACKS = {"X1": ("line", "hyperplane"), "X2": ("triple-line", "pullback")}

# SHA256 of the uncompressed, ordered successful module transcripts.
VERIFIED = {
    "X1": {"f1-line": "aea0dee638754cfcb6937c47828914e7fba812330646656885e93a5e0ee7152d"},
    "X2": {"bl2-triple": "bd8fe959604de15ee9cdf983635ddcb098765707414135aafcfa8fde74550395"},
}


def pinned(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Changed checkpoint input {path.name}")
    return data


def key(r):
    if r["genus"] != 2 or len(r["labels"]) != len(r["powers"]):
        raise ValueError("Malformed genus-two request")
    marks = tuple(zip(r["labels"], r["powers"]))
    return r["target"], tuple(r["class"]), marks


def line(q):
    tag, beta, marks = q
    return " ".join(map(str, [tag, 2, *beta, *(item for pair in marks for item in pair)]))


def base_rows(tag, requests, intervals):
    rows = set()
    end = -1
    for first, last in intervals:
        if not end < first <= last < len(requests):
            raise ValueError("Invalid or overlapping coverage intervals")
        rows.update(requests[first:last + 1])
        end = last
    encoded = "".join(s + "\n" for s in sorted(map(line, rows)))
    if sha256(encoded.encode()).hexdigest() != BASE_PINS[tag]:
        raise ValueError("Coverage differs from the checked Lean export")
    return rows


def check_export(log, bases):
    """Require the exact numerical sets and all six standard-axiom reports."""
    names = ["AxiomaticGW.GKM." + ns + "." + thm
             for ns in ("F1EnergyFourMarkedBenchmark", "BlowupRulingPointBenchmark")
             for thm in ("covered_checked", "card_covered", "card_remaining")]
    if "error:" in log or "warning:" in log:
        raise ValueError("Lean diagnostics in coverage export")
    pattern = re.compile(r"^'([^']+)' depends on axioms:\s*\[[^\]]*\]$", re.M)
    if sorted(pattern.findall(log)) != sorted(names):
        raise ValueError("Missing, repeated or unexpected axiom report")
    for name in names:
        checked_axioms(log, name)
    expected = sorted(line(q) for rows in bases.values() for q in rows)
    actual = [s for s in pattern.sub("", log).splitlines() if s]
    if sorted(actual) != expected:
        raise ValueError("Different or repeated base rows")


def additional(tag, original):
    """Remove exactly the independently replayed rows after the finite-set export."""
    result = set()

    def record(i, query):
        if not 0 <= i < len(original) or query != original[i] or i in result:
            raise ValueError(f"Repeated or misbound claim {tag} {i}")
        result.add(i)

    if tag == "X1":
        pinned(BASE / "Product.lean", "64f8692f59d37549d5cce02287bb7004e619a286bb18ae430a35a9c9e23873f5")
        record(110, ("X1", (1, 1), (("pt", 1), ("pt", 1))))
    else:
        pinned(ruling.FRAME, "ebee9670c1facd9b8b32f73f5e52e680d2a82d511aabd89b4f5c19d5efa7b630")
        ruling.source()
        native = json.loads(ruling.ARCHIVE.read_bytes())["cases"]
        for i, n in RULINGS.items():
            record(i, key(native[n]))
    labels = {"unit": ".unit", "H": ".hyperplane", "E1": ".exceptional 0",
              "E2": ".exceptional 1", "pt": ".point"}
    for track in TRACKS[tag]:
        files = replay.sources(track)
        _, _, _, prefix, ids = replay.TRACKS[track]
        bodies = [" ".join(text.split()) + " " for text in files.values()]
        for i in ids:
            name = prefix.split(".")[-1] + str(i)
            _, beta, marks = original[i]
            args = ", ".join(f"⟨{labels[x]}, {k}⟩" for x, k in marks)
            surface = {"line": "X", "hyperplane": ".hirzebruchOne"}.get(track, ".blowupTwo")
            literal = f"(⟨2, !{list(beta)}, [{args}]⟩ : SurfaceQuery {surface})"
            goal = f"theorem {name} : CheckedDescendant 0 {literal} "
            if sum(body.count(goal) for body in bodies) != 1:
                raise ValueError(f"Missing ordered theorem {name}")
            record(i, (tag, beta, marks))
    return result


def checkpoint(log=None, *, corpus=False):
    """Return the live assignment, or the frozen pre-bundle assignment with corpus=True."""
    manifest = json.loads(pinned(ENV / "genus-two-few-markings-requests.json", REQUEST_PIN))
    intervals = json.loads((BASE / "covered.json").read_bytes())
    bases = {}
    todo = {}
    for tag in TRACKS:
        target, = (d for d in manifest["targets"] if d["target"] == tag)
        requests = list(map(key, target["requests"]))
        if len(set(requests)) != len(requests):
            raise ValueError("Duplicate request")
        covered = base_rows(tag, requests, intervals[tag])
        bases[tag] = covered
        late = {}
        if tag == "X2":
            native = json.loads(ruling.ARCHIVE.read_bytes())["cases"]
            late = {i: key(native[n]) for i, n in LATE_BASE.items()}
            if not set(late.values()) <= covered:
                raise ValueError("Missing second-ruling point pair")
        before = covered.difference(late.values())
        original = [q for q in requests if q not in before]
        if any(original[i] != q for i, q in late.items()):
            raise ValueError("Original open-list order changed")
        done = additional(tag, original)
        if done.intersection(late):
            raise ValueError("Repeated base result")
        todo[tag] = {i: q for i, q in enumerate(original) if i not in done and q not in covered}
        if not corpus:
            for name, expected in VERIFIED[tag].items():
                verified = archived(name, expected, original)
                for i in verified:
                    if i not in todo[tag]:
                        raise ValueError(f"Already covered request {tag} {i}")
                    del todo[tag][i]
    if log is not None:
        pinned(BASE / "Coverage.lean", "3640540dfcf433df1ba41183a320729da98f34650331b9f537e878349ff9f656")
        check_export(log, bases)
    return todo


def completed(tag):
    """Yield only the ordered numerical claims in the audited bundle transcripts."""
    original = checkpoint(corpus=True)[tag]
    seen = set()
    for name, expected in VERIFIED[tag].items():
        for i, claim in sorted(archived(name, expected, original).items()):
            if i in seen:
                raise ValueError(f"Repeated verified claim {tag} {i}")
            seen.add(i)
            result = value(claim)
            yield dict(query=claim["query"], original_open_index=i,
                       ordinary_rational=[result.numerator, result.denominator],
                       packet=name, module=claim["module"], theorem=claim["theorem"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=tuple(TRACKS))
    parser.add_argument("--check-base", type=Path, help="Check a fresh Coverage.lean export")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--corpus", action="store_true", help="Show the original 1,812-row checkpoint assignment")
    group.add_argument("--results", action="store_true", help="List results of completed source bundles")
    args = parser.parse_args()
    rows = checkpoint(args.check_base.read_text() if args.check_base else None, corpus=args.corpus)
    if args.results:
        for entry in completed(args.target):
            print(json.dumps(entry, separators=(",", ":")))
        return
    for i, (tag, beta, marks) in rows[args.target].items():
        q = {"target": tag, "genus": 2, "class": beta, "insertions": marks}
        print(json.dumps({"query": q, "original_open_index": i}, separators=(",", ":")))


if __name__ == "__main__":
    main()
