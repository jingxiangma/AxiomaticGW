#!/usr/bin/env python3
"""Review staged Phase 2 packets without executing Lean or changing coverage.

A plan describes local, generated sources. Report the exact ordered requests,
their transitive imports and any matching local diagnostics. A matching receipt
is a consistency check only. A fresh kernel replay is required for acceptance.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re

from check_gkm_inputs import unique_object
from gw_query import LABELS, checked_axioms, validate


def printed_names(text):
    """Resolve the namespace forms used by the packet generators."""
    scope = ""
    names = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            if scope:
                raise ValueError("Unexpected nested namespace")
            scope = line.split()[1]
        elif line == "end " + scope:
            scope = ""
        elif line == "open AxiomaticGW.GKM.F1Interior.Graded":
            scope = line.split()[1]
        elif line.startswith("#print axioms "):
            name = line.removeprefix("#print axioms ")
            names.append(name if "." in name or not scope else f"{scope}.{name}")
    if len(set(names)) != len(names):
        raise ValueError("Duplicate audit directive")
    return names


def reports(text, output):
    names = printed_names(text)
    pattern = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[[^\]]*\]|does not depend on any axioms)$", re.M)
    if pattern.findall(output) != names or pattern.sub("", output).strip():
        raise ValueError("Incomplete, repeated or unexpected Lean diagnostics")
    return {name: checked_axioms(output, name) for name in names}


def check_claim(index, record, expected, text):
    q, _, _ = validate(record["query"])
    key = q["target"], tuple(q["class"]), tuple(map(tuple, q["insertions"]))
    if key != expected or q["genus"] != 2 or record["numerical"] is not True:
        raise ValueError(f"Incorrect ordered request {index}")
    marks = ", ".join(f"⟨{LABELS[a]}, {p}⟩" for a, p in key[2])
    query = f"⟨2, !{list(key[1])}, [{marks}]⟩"
    theorem = record["theorem"].split(".")[-1]
    if key[0] == "X1" or "native_pair_index" in record:
        num, den = record.get("candidate", (None, None))
        if type(num) is not int or type(den) is not int or den <= 0:
            raise ValueError(f"Invalid rational candidate {index}")
        value = Fraction(num, den)
    if key[0] == "X2" and "native_pair_index" in record:
        j = record["native_pair_index"]
        scalar = f"({value} : ℚ)"
        statement = (f"CheckedDescendant 0 ({query} : SurfaceQuery .blowupTwo) {scalar} ∧ "
                     f"equivariant {j} = ({scalar} : Coefficient) ∧ Specializes (equivariant {j}) {scalar}")
        name = f"claim{index}"
    elif key[0] == "X1":
        statement = f"CheckedDescendant 0 ({query} : SurfaceQuery X) ({value})"
        name = f"claim{index}"
    else:
        statement = record["statement"]
        prefix = f"CheckedDescendant 0 ({query} : SurfaceQuery .blowupTwo) "
        if not re.fullmatch(re.escape(prefix) + r"\(-?\d+(?:/[1-9]\d*)?\)", statement):
            raise ValueError(f"Changed numerical conclusion {index}")
        name = f"row{index}"
    declarations = re.findall(r"^theorem " + re.escape(name) + r" :\s*(.*?) :=", text, re.M | re.S)
    if theorem != name or [" ".join(d.split()) for d in declarations] != [statement]:
        raise ValueError(f"Missing or altered theorem {index}")


def diagnostics(src, text, step, rows):
    """Ignore unfinished steps. Compare every printed report, including auxiliary ones."""
    log = src.with_suffix(".log")
    receipt = src.with_suffix(".receipt.json")
    if not src.with_suffix(".olean").is_file() or not log.is_file():
        return False
    if (step["audits"] or step["rows"]) and not receipt.is_file():
        return False
    raw = log.read_bytes()
    actual = reports(text, raw.decode())
    if step["audits"] or step["rows"]:
        data = json.loads(receipt.read_bytes(), object_pairs_hook=unique_object)
        claims = {i: dict(r, axioms=actual[r["theorem"]]) for i, r in rows.items()}
        aggregates = {t: actual[t] for t in step["audits"]}
        if data != dict(source=step["sha256"], log=sha256(raw).hexdigest(), rows=claims, aggregates=aggregates):
            raise ValueError(f"Mismatched receipt for {step['module']}")
    return True


@dataclass
class Review:
    target: str
    imports: dict
    owners: dict
    finished: set
    extra: int

    def dependencies(self, indices):
        if not set(indices) <= self.owners.keys():
            raise ValueError("Requested index outside this packet")
        stack = [self.owners[i] for i in indices]
        needed = set()
        while stack:
            name = stack.pop()
            if name not in needed:
                needed.add(name)
                stack.extend(self.imports[name])
        return [name for name in self.imports if name in needed]


def review(root, pending):
    plan = json.loads((root / "plan.json").read_bytes(), object_pairs_hook=unique_object)
    tag = plan["target"]
    if tag not in pending or not plan["rows"]:
        raise ValueError("Unknown surface or empty assignment")
    info = Review(tag, {}, {}, set(), 0)
    external = set()
    for step in plan["steps"]:
        name = step["module"]
        if not re.fullmatch(r"[a-z]+\.[A-Za-z][A-Za-z0-9]*", name) or name in info.imports:
            raise ValueError(f"Invalid or repeated module {name}")
        src = root / (name.replace(".", "/") + ".lean")
        raw = src.read_bytes()
        if sha256(raw).hexdigest() != step["sha256"]:
            raise ValueError(f"Changed source {name}")
        text = raw.decode()
        imports = re.findall(r"^import (\S+)", text, re.M)
        if imports != step["imports"]:
            raise ValueError(f"Changed imports {name}")
        deps = []
        for dep in imports:
            if dep.startswith("AxiomaticGW."):
                external.add(dep)
            elif dep in info.imports:
                deps.append(dep)
            else:
                raise ValueError(f"Out of order import {dep}")
        info.imports[name] = deps
        rows = {}
        for i in step["rows"]:
            if type(i) is not int or i not in pending[tag] or i in info.owners:
                raise ValueError(f"Repeated, completed or unknown request {tag} {i}")
            r = plan["rows"][str(i)]
            if r["module"] != name:
                raise ValueError(f"Wrong owner {i}")
            check_claim(i, r, pending[tag][i], text)
            info.owners[i] = name
            rows[str(i)] = r
        declared = step["audits"] + [r["theorem"] for r in rows.values()]
        printed = printed_names(text)
        if len(set(declared)) != len(declared) or not set(declared) <= set(printed):
            raise ValueError(f"Unbound audit {name}")
        info.extra += len(printed) - len(declared)
        if all(dep in info.finished for dep in deps) and diagnostics(src, text, step, rows):
            info.finished.add(name)
    if sorted(external) != plan["prerequisites"] or set(map(str, info.owners)) != plan["rows"].keys():
        raise ValueError("Incomplete imports or claims")
    return info


def main():
    from blowup_phase2_work import checkpoint

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packets", type=Path, nargs="+")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--index", type=int, action="append", help="transitive imports in one packet")
    choice.add_argument("--complete", action="store_true", help="require an exact partition of open rows")
    parser.add_argument("--corpus", action="store_true", help="Check the original pre-bundle assignment")
    args = parser.parse_args()
    if args.index and len(args.packets) != 1:
        parser.error("Choose a single packet for indexed queries")
    pending = checkpoint(corpus=args.corpus)
    for root in args.packets:
        info = review(root, pending)
        print(root.name, info.target, len(info.owners), "open requests,", len(info.imports),
              "modules,", len(info.finished), "with matching outputs,", info.extra, "extra reports")
        if args.index:
            for name in info.dependencies(args.index):
                print("observed" if name in info.finished else "pending", name)
        for i in info.owners:
            del pending[info.target][i]
    if args.complete and any(pending.values()):
        raise ValueError("Missing open requests")
    print("Source and diagnostic review only. Coverage unchanged.")


if __name__ == "__main__":
    main()
