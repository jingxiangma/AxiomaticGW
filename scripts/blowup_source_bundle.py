#!/usr/bin/env python3
"""Pack or extract the exact Lean inputs for Phase 2, with no search environment.

One XZ stream contains the dependency inventory, the original plan and one JSON
string per Lean file in plan order. Only the pinned plans are supported.
Receipts, logs and compiled objects never enter the source corpus.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re

from check_f1_component_cache_record import lean_imports
from check_gkm_inputs import unique_object

ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ROOT / "environments/blowup-phase2/packets.json"
FORMAT = "axiomatic-gw/blowup-lean-sources/v1"


def digest(raw):
    return sha256(raw).hexdigest()


def canonical(data):
    return (json.dumps(data, indent=2) + "\n").encode()


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def module_file(name):
    if not re.fullmatch(r"(?:AxiomaticGW|[a-z]+)(?:\.[A-Za-z][A-Za-z0-9_]*)+", name):
        raise ValueError(f"Invalid module name {name}")
    return Path(name.replace(".", "/") + ".lean")


@lru_cache(maxsize=None)
def library_module(path, fingerprint):
    # Cache parsed imports across packets in one invocation, keyed by source contents.
    raw = path.read_bytes()
    if digest(raw) != fingerprint:
        raise ValueError(f"Source changed while reading {path}")
    return lean_imports(raw.decode())


def dependencies(repo, imports):
    modules = {}
    todo = list(imports)
    while todo:
        name = todo.pop()
        if name in modules or not name.startswith("AxiomaticGW."):
            continue
        path = repo / module_file(name)
        modules[name] = digest(path.read_bytes())
        todo.extend(library_module(path.resolve(), modules[name]))
    return dict(format=FORMAT, toolchain=(repo / "lean-toolchain").read_text().strip(),
                lake_manifest=digest((repo / "lake-manifest.json").read_bytes()),
                modules=dict(sorted(modules.items())))


def check_plan(raw, pin):
    if digest(raw) != pin["plan"]:
        raise ValueError("Wrong proof plan")
    plan = decode(raw)
    if canonical(plan) != raw or plan["target"] != pin["target"] or len(plan["rows"]) != pin["rows"]:
        raise ValueError("Unexpected packet or request count")
    return plan


def check_library(actual, pin):
    if digest(canonical(actual)) != pin["library"]:
        raise ValueError("Changed project sources, Lean version or Lake manifest")


def check_source(step, raw):
    if digest(raw) != step["sha256"]:
        raise ValueError(f"Changed proof source {step['module']}")


def write_line(stream, value):
    stream.write((json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode())


def pack(folder, dest, pin, repo=ROOT):
    plan = check_plan((folder / "plan.json").read_bytes(), pin)
    library = dependencies(repo, plan["prerequisites"])
    check_library(library, pin)
    with lzma.open(dest, "xb", preset=2) as stream:
        write_line(stream, library)
        write_line(stream, plan)
        for step in plan["steps"]:
            raw = (folder / module_file(step["module"])).read_bytes()
            check_source(step, raw)
            write_line(stream, raw.decode())
    return plan


def select(plan, indices):
    """Select exactly the transitive imports, retaining co-proved ordered rows."""
    if not indices:
        return plan
    if len(set(indices)) != len(indices) or any(str(i) not in plan["rows"] for i in indices):
        raise ValueError("Repeated or unassigned index")
    needed = {plan["rows"][str(i)]["module"] for i in indices}
    steps = []
    imports = set()
    for step in reversed(plan["steps"]):
        if step["module"] in needed:
            steps.append(step)
            for dep in step["imports"]:
                if dep.startswith("AxiomaticGW."):
                    imports.add(dep)
                else:
                    needed.add(dep)
    if {s["module"] for s in steps} != needed:
        raise ValueError("Missing or out-of-order dependency")
    rows = {i: r for i, r in plan["rows"].items() if r["module"] in needed}
    return {**plan, "rows": rows, "steps": steps[::-1], "prerequisites": sorted(imports)}


def extract(archive, dest, pin, indices=(), repo=ROOT):
    """Check all inputs, including files outside a selected dependency closure."""
    with lzma.open(archive, "rb") as stream:
        library = decode(stream.readline())
        check_library(library, pin)
        plan = check_plan(canonical(decode(stream.readline())), pin)
        if dependencies(repo, plan["prerequisites"]) != library:
            raise ValueError("This checkout differs from the recorded dependencies")
        result = select(plan, indices)
        keep = {s["module"] for s in result["steps"]}
        dest.mkdir()
        for step in plan["steps"]:
            source = decode(stream.readline()).encode()
            check_source(step, source)
            if step["module"] in keep:
                path = dest / module_file(step["module"])
                path.parent.mkdir(exist_ok=True)
                with path.open("xb") as output:
                    output.write(source)
        if stream.read(1):
            raise ValueError("Unexpected trailing source")
    # Publish the plan only when the entire archive has passed inspection.
    with (dest / "plan.json").open("xb") as output:
        output.write(canonical(result))
    return result


def main():
    pins = decode(INVENTORY.read_bytes())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", choices=pins)
    parser.add_argument("archive", type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--pack", type=Path, metavar="SOURCE_DIR")
    mode.add_argument("--extract", type=Path, metavar="NEW_DIR")
    parser.add_argument("--index", type=int, action="append", default=[])
    args = parser.parse_args()
    pin = pins[args.packet]
    if args.pack:
        if args.index:
            parser.error("Only extraction can select a subset")
        result = pack(args.pack, args.archive, pin)
    else:
        result = extract(args.archive, args.extract, pin, args.index)
    print(args.packet, len(result["steps"]), "sources,", len(result["rows"]), "requests")
    if args.index:
        print("Included indices", sorted(map(int, result["rows"])))
    print("Source preparation only. No verification credit.")


if __name__ == "__main__":
    main()
