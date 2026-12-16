#!/usr/bin/env python3
"""Replay pinned Phase 2 source bundles offline, one Lean process at a time.

Use an already built checkout. No previous proof objects, logs or receipts are
loaded from the bundle. This command never edits the shared coverage ledger.
"""
import argparse
from contextlib import contextmanager
import fcntl
from pathlib import Path
import subprocess

from blowup_source_bundle import ROOT, INVENTORY, canonical, check_source, decode, digest, extract, module_file
from check_blowup_packets import reports
from gw_query import replay_lean


def idle():
    for name in ("lean", "lake"):
        if subprocess.run(["pgrep", "-x", name], stdout=subprocess.DEVNULL).returncode != 1:
            raise RuntimeError("Serial proof slot is busy or unavailable")


@contextmanager
def serial(lock_file):
    with lock_file.open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        idle()
        yield


def write_new(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)


def record(src, step, rows, output):
    """Bind all printed diagnostics to the source just compiled."""
    raw = src.read_bytes()
    check_source(step, raw)
    log = output.encode()
    write_new(src.with_suffix(".log"), log)
    names = reports(raw.decode(), output)
    claims = {}
    for i in step["rows"]:
        key = str(i)
        claim = rows[key]
        if claim["module"] != step["module"]:
            raise ValueError(f"Wrong owner for {i}")
        claims[key] = dict(claim, axioms=names[claim["theorem"]])
    audits = {name: names[name] for name in step["audits"]}
    if claims or audits:
        receipt = dict(source=step["sha256"], log=digest(log), rows=claims, aggregates=audits)
        write_new(src.with_suffix(".receipt.json"), canonical(receipt))
    return claims, names


def replay(archive, dest, pin, indices, lock_file):
    with serial(lock_file):
        plan = extract(archive, dest, pin, indices)
        for module in plan["prerequisites"]:
            obj = ROOT / ".lake/build/lib/lean" / module_file(module).with_suffix(".olean")
            if not obj.is_file():
                raise FileNotFoundError(f"Build {module} before offline replay")
        rows = {}
        audits = {}
        for step in plan["steps"]:
            idle()
            src = dest / module_file(step["module"])
            obj = src.with_suffix(".olean")
            check_source(step, src.read_bytes())
            print(step["module"], flush=True)
            result = replay_lean(src, module_root=dest, object_file=obj)
            if result.returncode or not obj.is_file():
                write_new(src.with_suffix(".failed.log"), result.stdout.encode())
                raise ValueError(f"Lean failed for {step['module']}\n" + result.stdout[-1200:])
            claims, names = record(src, step, plan["rows"], result.stdout)
            if rows.keys() & claims.keys():
                raise ValueError("Repeated numerical result")
            rows.update(claims)
            audits[step["module"]] = names
        if rows.keys() != plan["rows"].keys():
            raise ValueError("Incomplete numerical replay")
        evidence = dict(packet=pin, plan=digest(canonical(plan)), rows=rows, reports=audits)
        write_new(dest / "evidence.json", canonical(evidence))
        return sorted(map(int, rows))


def main():
    pins = decode(INVENTORY.read_bytes())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", choices=pins)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path, help="new directory for sources and fresh results")
    parser.add_argument("--index", type=int, action="append", default=[])
    parser.add_argument("--lock", type=Path, default=ROOT / ".lake/phase2.lock",
                        help="use the same lock file across all active checkouts")
    args = parser.parse_args()
    ids = replay(args.archive, args.output.resolve(), pins[args.packet], args.index, args.lock)
    print(args.packet, "Lean checked ordered indices", ids)
    print("Coverage ledger unchanged.")


if __name__ == "__main__":
    main()
