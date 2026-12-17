# Phase 2 blowup certificate sources

The [draft corpus](drafts-v1) preserves the source inputs for the 3,387 requests open at the 1,812/5,199 checkpoint. The [coverage exporter](../../scripts/blowup_phase2_work.py) reads its verified inputs separately. None of these archives confers verification credit. In particular, a proof of an ancestor or one signed summand cannot close a descendant request.

| Packet | Surface and scope | Ordered requests | Lean files |
| --- | --- | ---: | ---: |
| f1-line | F₁ in class (1,1) | 45 | 419 |
| f1-other | F₁ in (0,2), (2,1), (3,0), (4,0) | 184 | 1,694 |
| bl2-triple | Two-point blowup, marked reductions in (0,0,3) | 44 | 77 |
| bl2-marked | Other marked reductions | 1,096 | 2,171 |
| bl2-direct | Direct pairs | 1,962 | 25,691 |
| bl2-rulings | Point-free ruling requests | 56 | 366 |

The additional **bl2-triple-pairs** packet is a subset of **bl2-direct**. It uses a smaller cache of 2,533 low-genus entries for the same 75 ordered claims in (0,0,3). Its 1,555 modules include proofs of the cache entries. Choose one source for each request. For example, the two orientations 7 and 9 need 510 modules in the smaller packet and 4,525 in the larger one. These are dependency counts. Elapsed time and memory use have yet to be measured for this comparison.

Indices are local to each surface. The F₁ coordinates are (E,F) and the two-point coordinates are (E₁,E₂,H−E₁−E₂). The original order of the insertions is part of each claim, even when two orders share a symmetric ancestor. At this checkpoint the exact open lists can be obtained with `python3 -BS scripts/blowup_phase2_work.py X1` and the corresponding command for `X2`.

## Completed bundles

The [ledger](../../notes/milestones/ImplementationProgress.md#2026-12-17-phase-2-line-and-triple-line-descendants) includes the 45 f1-line and 44 bl2-triple results. Their [transcripts](verified-v1) preserve one diagnostic stream for each compiled file in order. The inventory binds the query, rational, Lean source and theorem. Reading the recorded evidence checks the historical run. Use the kernel replay below for fresh verification.

```sh
python3 -BS scripts/blowup_phase2_work.py X1 --results
python3 -BS scripts/blowup_phase2_work.py X2 --results
```

These JSON lines cover only the completed bundles in this corpus. Without a flag the commands return the live pending lists. Use `--corpus` to reproduce the original assignment before the bundle results were credited.

## Compare the fixed-point sums

The [recorded sums](character-sums.json) keep both characters. For a denominator with `d` linear factors, numerator entry `i` multiplies `x^(d-i) y^i`. Each pair `[a,b]` contributes the factor `a x + b y`, including multiplicities. The integer scale multiplies the denominator. Every denominator vanishes at the origin. The checker divides the complete numerator by the denominator, verifies the constant by cross multiplication and compares it with the ordered Lean result.

```sh
python3 -BS -W error scripts/check_blowup_specialization.py
```

To regenerate the graph sums as well, set `f1` to the path of a local checkout of [the F₁ calculation at 0cda11f](https://github.com/jingxiangma/AxiomaticGW/tree/0cda11f782b5e727c1b4220d2a6ac472d11c6750/scripts). The checker verifies the hashes of both producer modules. The calculation shares the GKM frames and admcycles Hodge inputs, and uses no ancestor values. Agreement tests the numbers only.

```sh
env PYTHONPATH="$f1/scripts" python3 -BS -W error scripts/check_blowup_specialization.py --recompute
```

## Inspect an offline request

From the project root, choose a new output directory. Extraction needs only Python 3.9 or newer with the standard library and the matching project sources. It checks the full archive before publishing a plan, including files outside the requested subset.

```sh
corpus=environments/blowup-phase2/drafts-v1
out=$(mktemp -d)
python3 -BS scripts/blowup_source_bundle.py bl2-triple "$corpus/bl2-triple.jsonl.xz" \
  --index 0 --extract "$out/unit"
python3 -BS scripts/check_blowup_packets.py "$out/unit" --index 0 --corpus
```

This example selects 20 modules, including the entire module proving indices 0, 5, 6, 10 and 11. The exported `plan.json` records each fully qualified theorem, ordered request, statement or candidate, proof owner and file hash. Its `prerequisites` list gives the local project modules that must be built first. Omit `--index` to extract a whole packet. Repeat it for several requests in the same packet.

The [inventory](packets.json) binds a plan digest and a library digest per packet. The XZ-compressed JSON lines contain the versioned library inventory, plan and one Lean source string per step. The library inventory binds the Lean toolchain, Lake manifest and the local project import closure. The matching checkout and built dependency objects are needed for replay. A bare Git revision may lack worktree changes. The bundles contain no project dependency objects, search tools or proof receipts.

## Fresh kernel replay

Use an offline checkout with the specified Lean version and already built dependencies. First inspect the selected imports. Schedule only one heavy job across checkouts, including builds, and pass the same lock file to all replayers. With the serial slot free, an example command is

```sh
python3 -BS scripts/replay_blowup_bundle.py bl2-triple "$corpus/bl2-triple.jsonl.xz" \
  --index 0 --lock "$shared_lock" "$out/fresh"
```

Here `shared_lock` is the absolute path to the common lock file. The runner uses one Lean thread, checks every printed axiom report including auxiliary theorems, and records logs and receipts in a new directory. An incomplete job has no final `evidence.json`. A successful run checks the stated Lean conclusions under the project's existing hypotheses. The runner never edits the ledger. Before crediting a result, compare the exact theorem with the current open list and the fresh receipts. The [source reviewer](../../scripts/check_blowup_packets.py) checks the current assignment and diagnostic consistency. Re-reading a log alone cannot establish a new kernel result.

For a **complete** run, compare all compiled modules, receipts and the final evidence with the original packet. For example, if `full` is the output directory of a full bl2-triple replay, run

```sh
python3 -BS scripts/blowup_transcript.py bl2-triple "$full"
```

The command prints the count and SHA256 of the uncompressed transcript. Only after review is the transcript digest added to `VERIFIED` in the work-list exporter. A selected subset cannot stand in for an entire packet.

## Source regression

```sh
env PYTHONPATH=scripts python3 -BS -W error -m unittest \
  test_blowup_source_bundle test_check_blowup_packets test_replay_blowup_phase2 test_blowup_phase2_work \
  test_blowup_specialization
```

Check the complete source partition against the original checkpoint independently of later ledger advances.

```sh
env PYTHONPATH=scripts python3 -BS -W error - <<'PY'
from tempfile import TemporaryDirectory
from pathlib import Path
from blowup_source_bundle import INVENTORY, decode, extract
from blowup_phase2_work import checkpoint
from check_blowup_packets import review
live = checkpoint(corpus=True)
pins = decode(INVENTORY.read_bytes())
total = 0
for tag, pin in pins.items():
    if "subset_of" in pin:
        continue
    with TemporaryDirectory() as tmp:
        folder = Path(tmp) / tag
        archive = INVENTORY.parent / "drafts-v1" / (tag + ".jsonl.xz")
        plan = extract(archive, folder, pin)
        info = review(folder, live)
        if info.finished:
            raise ValueError("Stale proof output")
        for index in info.owners:
            del live[info.target][index]
        total += len(info.owners)
        print(tag, len(plan["steps"]), len(info.owners), flush=True)
if any(live.values()):
    raise ValueError("Missing requests")
print(total, "distinct original requests")
PY
```
