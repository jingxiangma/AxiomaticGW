#!/usr/bin/env python3
"""Preserve diagnostics for completed Phase 2 packets, independently of draft status.

Capture requires every compiled module and the final run summary. Reading an
archived transcript checks historical evidence only. For a new kernel run use
replay_blowup_bundle.py. This tool never promotes a packet to the ledger.
"""
import argparse
from fractions import Fraction
import lzma
from pathlib import Path
import re

from blowup_source_bundle import (INVENTORY, ROOT, canonical, check_library, check_plan,
                                  check_source, decode, dependencies, digest, module_file)
from check_blowup_packets import check_claim, reports, review

BASE = INVENTORY.parent
RECORDS = BASE / "verified-v1"


def capture(name, folder, pending, repo=ROOT):
    """Check all local sources, receipts and final evidence against a pinned plan."""
    pin = decode(INVENTORY.read_bytes())[name]
    plan = check_plan((folder / "plan.json").read_bytes(), pin)
    check_library(dependencies(repo, plan["prerequisites"]), pin)
    info = review(folder, pending)
    if info.finished != info.imports.keys():
        raise ValueError("Incomplete replay")
    logs, audits, rows, aggregates = {}, {}, {}, {}
    for step in plan["steps"]:
        mod = step["module"]
        src = folder / module_file(mod)
        logs[mod] = src.with_suffix(".log").read_text()
        names = reports(src.read_text(), logs[mod])
        audits[mod] = names
        for thm in step["audits"]:
            aggregates[thm] = names[thm]
        for i in step["rows"]:
            claim = plan["rows"][str(i)]
            rows[str(i)] = dict(claim, axioms=names[claim["theorem"]])
    evidence = decode((folder / "evidence.json").read_bytes())
    # The original isolated jobs stored the source hashes and aggregate reports.
    # The portable runner records the plan digest and all reports, by module.
    sources = {s["module"]: s["sha256"] for s in plan["steps"]}
    if evidence not in (dict(sources=sources, aggregates=aggregates, rows=rows),
                        dict(packet=pin, plan=pin["plan"], reports=audits, rows=rows)):
        raise ValueError("Final run summary differs from the compiled modules")
    return canonical(dict(packet=pin, logs=logs))


def inspect(name, raw, original):
    """Match every log to its original Lean source and every claim to its exact query."""
    pin = decode(INVENTORY.read_bytes())[name]
    archive = decode(raw)
    if archive["packet"] != pin:
        raise ValueError("Different packet in transcript")
    logs = archive["logs"]
    result = {}
    with lzma.open(BASE / "drafts-v1" / (name + ".jsonl.xz"), "rb") as stream:
        check_library(decode(stream.readline()), pin)
        plan = check_plan(canonical(decode(stream.readline())), pin)
        if list(logs) != [s["module"] for s in plan["steps"]]:
            raise ValueError("Missing or reordered proof module")
        for step in plan["steps"]:
            mod = step["module"]
            text = decode(stream.readline())
            check_source(step, text.encode())
            names = reports(text, logs[mod])
            if not set(step["audits"]) <= names.keys():
                raise ValueError(f"Missing auxiliary report in {mod}")
            for i in step["rows"]:
                claim = plan["rows"][str(i)]
                if i in result or claim["module"] != mod or claim["theorem"] not in names:
                    raise ValueError(f"Missing or duplicate result {i}")
                check_claim(i, claim, original[i], text)
                result[i] = claim
        if stream.read(1) or set(map(str, result)) != plan["rows"].keys():
            raise ValueError("Incomplete source or result coverage")
    return result


def archived(name, expected, original):
    raw = lzma.decompress((RECORDS / (name + ".json.xz")).read_bytes())
    if digest(raw) != expected:
        raise ValueError(f"Unexpected transcript for {name}")
    return inspect(name, raw, original)


def value(claim):
    if "candidate" in claim:
        return Fraction(*claim["candidate"])
    return Fraction(re.search(r"\(([-/\d]+)\)$", claim["statement"])[1])


def main():
    from blowup_phase2_work import checkpoint

    pins = decode(INVENTORY.read_bytes())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", choices=pins)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--save", type=Path, help="new XZ file for archival review")
    args = parser.parse_args()
    pending = checkpoint(corpus=True)
    raw = capture(args.packet, args.folder, pending, args.repo)
    rows = inspect(args.packet, raw, pending[pins[args.packet]["target"]])
    if args.save:
        with lzma.open(args.save, "xb") as output:
            output.write(raw)
    print(len(rows), "ordered claims,", digest(raw))


if __name__ == "__main__":
    main()
