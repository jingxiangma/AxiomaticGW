"""Build a dependency plan and Lean replay units for the 239 ordered F₁ pairs.

Existing proofs are reused only on equality of full ancestor keys. Each
retained occurrence of a transfer term is checked before evaluating a row.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

from blowup_pair_graphs import sort_code
from f1_interior_tails import energy, frame, proper
from prepare_blowup_pair_proofs import f1_source, rat, vector


NS = "AxiomaticGW.GKM.F1Interior.Assembly"
LABELS = {"unit": ".unit", "H": ".hyperplane", "pt": ".point", "E1": ".exceptional 0"}
ORDER = tuple(LABELS)
LOW = "BlowupF1DoubleExceptionalInteriorPairs"
FIBER = "BlowupF1FiberInteriorPairs"


def signature(q):
    if (q["genus"] != 2 or q["target"] != "X1" or len(q["insertions"]) != 2
            or len(q["class"]) != 2 or any(type(x) is not int or x < 0 for x in q["class"])
            or any(a not in LABELS or type(k) is not int or k < 0 for a, k in q["insertions"])):
        raise ValueError("Expected two ordered F₁ marks")
    return tuple(q["class"]), tuple(sorted(tuple(m) for m in q["insertions"]))


def prior_keys():
    # Frame.squareBeta, oldMark, extraMark, productBeta and productLabels in the
    # previously checked fiber and 2E modules. Lean rechecks each association.
    h, e, u, p = "H", "E1", "unit", "pt"
    one, two, fiber, zero = (1, 0), (2, 0), (0, 1), (0, 0)
    selected = [(h, 2), (e, 2), (u, 3)]
    constant = [(zero, x, (u, 0)) for x in selected] + [
        (zero, (u, 2), m) for m in [(h, 0), (e, 0), (u, 1)]]
    f = constant + [(fiber, x, y) for y in [(p, 0), (h, 1), (e, 1)] for x in selected]
    f += [(fiber, (u, 2), y) for y in [(p, 1), *selected]]
    d = [(zero, (u, 2), (e, 0))] + [(one, x, (e, 0)) for x in selected]
    d += [(one, (u, 2), y) for y in [(p, 0), (e, 1)]]
    d += [(two, x, y) for y in [(h, 1), (e, 1)] for x in selected]
    d += [(two, (u, 2), x) for x in selected]
    fprod = [(zero, (u, 1), (x, 1)) for x in (h, e)] + [(fiber, (x, 1), (p, 1)) for x in (h, e)]
    dprod = [(one, (x, 1), (e, 1)) for x in (h, e)]
    result = {}
    for ns, part, rows in [(FIBER, "square", f), (LOW, "square", d),
                           (FIBER, "product", fprod), (LOW, "product", dprod)]:
        for index, (b, a, c) in enumerate(rows):
            result.setdefault((b, tuple(sorted((a, c)))), (ns, part, index))
    for index, (x, y) in enumerate([
            ((u, 0), (p, 1)), ((h, 0), (p, 0)), ((h, 0), (h, 1)),
            ((h, 0), (e, 1)), ((e, 0), (p, 0)), ((e, 0), (h, 1)),
            ((e, 0), (e, 1)), ((p, 0), (u, 1)), ((p, 0), (p, 1))]):
        result[(fiber if index == 8 else zero, tuple(sorted((x, y))))] = (FIBER, "low", index)
    for index, x in enumerate((h, e), 3):
        result[(one, ((x, 1), (p, 0)))] = (LOW, "low", index)
    return result


def assignment(data):
    ordered = data["ordered"]
    leading = {signature(ordered[r["index"]]["query"]): r for r in data["leading"]}
    previous = prior_keys()
    seen = set()
    for n, entry in enumerate(data["proper"]):
        k = signature(entry["key"])
        if k in seen:
            raise ValueError(f"Duplicate proper ancestor {n}")
        seen.add(k)
        if k in leading:
            r = leading[k]
            if r["value"] != entry["value"] or r["parts"] != entry["parts"]:
                raise ValueError(f"Shared ancestor mismatch {n}")
            yield "leading", r["index"]
        elif k in previous:
            yield "prior", previous[k]
        elif entry["parts"] is None:
            if sum(m[1] for m in k[1]) > 1:
                raise ValueError("High-psi terminal")
            yield "low", n
        elif len(entry["parts"]) == 11:
            yield "square", n
        elif len(entry["parts"]) == 25:
            yield "product", n
        else:
            raise ValueError("Unknown graph frame")


def fraction(x):
    if len(x) != 2 or any(type(n) is not int for n in x) or x[1] <= 0:
        raise ValueError("Expected exact rational with positive denominator")
    return Q(*x)


def check_graph(row, key):
    powers = [m[1] for m in key[1]]
    parts = row["parts"]
    if sum(powers) <= 1:
        if parts is not None or fraction(row["value"]) != 0:
            raise ValueError("Invalid low-power terminal")
    elif (not parts or len(parts) != (11 if max(powers) >= 2 else 25)
          or sum(map(fraction, parts)) != fraction(row["value"])):
        raise ValueError("Incomplete or inconsistent signed graph table")


def validate(data, queries):
    rows, roots, tails = data["ordered"], data["leading"], data["proper"]
    requests = list(frame())
    if len(requests) != 239 or len(rows) != len(requests) or len(queries) != len(rows):
        raise ValueError("Expected the 239 remaining requests")
    reps = {}
    for i, (r, (b, marks)) in enumerate(zip(rows, requests)):
        q = r["query"]
        if q != queries[i] or (tuple(q["class"]), tuple(map(tuple, q["insertions"]))) != (b, marks):
            raise ValueError(f"Ordered query mismatch {i}")
        if type(r["leading"]) is not int or reps.setdefault(signature(q), i) != r["leading"]:
            raise ValueError(f"Wrong leading ancestor for {i}")
    if (any(type(r["index"]) is not int for r in roots)
            or sorted(r["index"] for r in roots) != sorted(reps.values())):
        raise ValueError("Missing or duplicate representative")
    by_index = {r["index"]: r for r in roots}
    for i, r in by_index.items():
        check_graph(r, signature(queries[i]))
    keys = [signature(t["key"]) for t in tails]
    for k, t in zip(keys, tails):
        check_graph(t, k)
    plan = list(assignment(data))
    used = set()
    for i, (r, (b, marks)) in enumerate(zip(rows, requests)):
        actual = []
        total = Q(0)
        for j, coeff in r["cuts"]:
            if type(j) is not int or not 0 <= j < len(tails) or energy(keys[j][0]) >= energy(b):
                raise ValueError(f"Invalid proper dependency for {i}")
            used.add(j)
            actual.append((keys[j], fraction(coeff)))
            total += fraction(coeff) * fraction(tails[j]["value"])
        if actual != list(proper(b, marks)):
            raise ValueError(f"Cut occurrence mismatch {i}")
        z = fraction(by_index[r["leading"]]["value"])
        if total != fraction(r["correction"]) or z + total != fraction(r["candidate"]):
            raise ValueError(f"Incorrect transfer sum {i}")
    if used != set(range(len(tails))) or len(tails) != 149:
        raise ValueError("Unlinked or missing proper key")
    return plan


def source(imports, text):
    return "".join(f"import {name}\n" for name in sorted(set(imports))) + f"""
namespace {NS}
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoPositiveDivisorPairs
open SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
{text}
end {NS}
"""


def insertions(q):
    return [f"⟨{LABELS[a]}, {n}⟩" for a, n in q["insertions"]]


def base(tails):
    entries = []
    for t in tails:
        q = t["key"]
        a, b = insertions(q)
        entries.append(f"pairKey (X := X) !{q['class']} {a} {b}")
    table = ",\n    ".join(entries)
    return source(["AxiomaticGW.GKM.Fixtures.F1InteriorSources"], f"""
/-- Both occurrences survive even when their labels and powers coincide. -/
def key (j : Fin 149) : SurfaceAncestorKey X :=
  (#[{table}] : Array (SurfaceAncestorKey X))[j.val]'j.isLt

/-- Check the exact multiset before substituting any ancestor values. -/
theorem mixed_value (i r : Fin 239) (hr : leading i = leading r)
    (row : List (ℚ × Fin 149)) (ht : properTails i = pairExpression key row) :
    queryValue? 0 (requests i) = some (ordinary (leading r) +
      (row.map fun t ↦ t.1 * ordinary (key t.2)).sum) := by
  have hm : queryValue? 0 (requests i) =
      some (RationalTerms.eval ordinary (pairMixed (curve i) (first i) (second i))) :=
    queryValueWith?_pair (X := X) F1PlaneLine.value (curve i) (first i) (second i)
  rw [hm, transfer, ht, RationalTerms.eval_add, RationalTerms.eval_term,
    Multiset.map_singleton, Multiset.prod_singleton, map_one, one_mul, hr, eval_pairExpression]
""")


def leading_module(i):
    return "assembly.Point" if i == 110 else f"leading.Leading{i:03}"


def tail(j, t, spec):
    kind, ref = spec
    imports = ["assembly.Base"]
    conclusion = f"theorem tail{j} : ordinary (key {j}) = {rat(t['value'])} := by"
    intro = f"  rw [← small_eq (key {j}) rfl (by decide +kernel)]"
    if kind == "leading":
        imports.append(leading_module(ref))
        return imports, f"""
{conclusion}
  rw [show key {j} = leading {ref} by decide +kernel]
  exact leading{ref}
"""
    if kind == "prior":
        ns, part, k = ref
        imports.append("AxiomaticGW.Surfaces.Fixtures." + ns)
        return imports, f"""
{conclusion}
{intro}
  rw [show key {j} = {ns}.{part}Key {k} by decide +kernel]
  exact ({ns}.{part}_values {k}).trans (by decide +kernel)
"""
    if kind == "low":
        return imports, f"""
{conclusion}
{intro}
  rw [ancestorValue_low terminal _ rfl (by decide +kernel)]
  decide +kernel
"""
    c = "(CertifiedComponents.bounded X)"
    if kind == "square":
        expr = f"""  let q := key {j}
  let hs : (squareMarks (key {j})).Nonempty := by decide +kernel
  pulledSquarePart ({c}.vertex (SurfaceGenusTwo.ancestorValue terminal))
    (q.orderedInsertions.length - 1) q.beta (squareLowerPowers q hs)
    (q.orderedLabels ∘ squareFrame q hs) g"""
        proof = f"""  have h := ancestorValue_pulledSquare terminal (key {j}) rfl
    (by decide +kernel) (by decide +kernel)
  rw [← vertex_eq, pulledSquare_eq_parts, ← component_eq, ← {c}.vertex_eq] at h"""
    else:
        marks = sorted(t["key"]["insertions"], key=lambda m: sort_code((ORDER.index(m[0]), m[1]), 4))
        labels = "![" + ", ".join(LABELS[x] for x, _ in marks) + "]"
        expr = f"  productGraph ({c}.vertex terminal) (key {j}).beta {labels} g"
        proof = f"""  have h := ancestorValue_twoMarking_product terminal (key {j}) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) {labels}
    (by decide +kernel) (by decide +kernel)
  rw [← vertex_eq, ← component_eq, ← {c}.vertex_eq] at h"""
    n = len(t["parts"])
    return imports, f"""
private def part{j} (g : Fin {n}) : ℚ :=
{expr}

private def weights{j} : Fin {n} → ℚ :=
  {vector(t['parts'])}

private theorem graph{j} (g : Fin {n}) : part{j} g = weights{j} g := by
  fin_cases g <;> decide +kernel

{conclusion}
{intro}
{proof}
  change SurfaceGenusTwo.ancestorValue terminal (key {j}) = ∑ g, part{j} g at h
  rw [h]
  simp only [graph{j}]
  decide +kernel
"""


HYPER = (188, 189, 190, 219, 220, 221, 222)


def module_for(j, plan):
    return "assembly.Known" if plan[j][0] in ("prior", "low") else f"assembly.Tail{j:03}"


def ordered(i, row, plan):
    imports = ["assembly.Base"]
    q, r = row["query"], row["leading"]
    a, b = insertions(q)
    answer = rat(row["candidate"])
    label = f"accepted{i}"
    target = f"theorem {label} : CheckedDescendant 0 (requests {i}) ({answer}) := by"
    parts = []
    if i in HYPER:
        imports.append("AxiomaticGW.GKM.Fixtures.F1InteriorHyperplanePairs")
        k = HYPER.index(i)
        parts.append(f"""
{target}
  exact HyperplanePairs.accepted {k}
""")
    else:
        ids = sorted(set(j for j, _ in row["cuts"]))
        imports.extend(module_for(j, plan) for j in ids)
        terms = ", ".join(f"({rat(v)}, {j})" for j, v in row["cuts"])
        simp = ", ".join(f"tail{j}" for j in ids)
        parts.append(f"""
private def terms{i} : List (ℚ × Fin 149) :=
  [{terms}]

private theorem expand{i} :
    properTails {i} = pairExpression key terms{i} := by
  decide +kernel
""")
        if i == 110:
            imports.append("AxiomaticGW.Surfaces.Fixtures.F1LinePointProduct")
            parts.append(f"""
{target}
  exact F1LinePointProduct.accepted

/-- Eliminate the other four checked routes at these two point insertions.
The six proper terms vanish, so the already checked mixed result gives the ancestor. -/
theorem leading110 : ordinary (leading 110) = {answer} := by
  have hm : queryValue? 0 (requests 110) = some ({answer}) := by
    cases accepted110 with
    | mixed h => exact h
    | unitPair h | divisorPair h | exceptionalPoint h | exceptionalDivisor h =>
      exfalso
      revert h
      decide +kernel
  rw [mixed_value 110 110 rfl terms110 expand110] at hm
  simpa only [terms110, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    {simp}, mul_zero, add_zero] using Option.some.inj hm
""")
        else:
            imports.append(leading_module(r))
            parts.append(f"""
{target}
  apply CheckedDescendant.mixed
  rw [mixed_value {i} {r} (by decide +kernel) terms{i} expand{i}, leading{r}]
  simp only [terms{i}, List.map_cons, List.map_nil, {simp}]
  decide +kernel
""")
    parts.append(f"""
/-- Bind the result independently to the ordered external request. -/
theorem claim{i} :
    CheckedDescendant 0 (⟨2, !{q['class']}, [{a}, {b}]⟩ : SurfaceQuery X) ({answer}) := by
  rw [← show requests {i} = (⟨2, !{q['class']}, [{a}, {b}]⟩ : SurfaceQuery X) by decide +kernel]
  exact {label}

#print axioms claim{i}
""")
    return imports, "".join(parts)


def build(data, queries):
    plan = validate(data, queries)
    tails, rows = data["proper"], data["ordered"]
    sources = {"assembly.Base": base(tails)}
    shared, proofs = [], []
    for j, t in enumerate(tails):
        name = module_for(j, plan)
        imports, proof = tail(j, t, plan[j])
        if name == "assembly.Known":
            shared.extend(imports)
            proofs.append(proof)
        else:
            sources[name] = source(imports, proof)
    sources["assembly.Known"] = source(shared, "".join(proofs))
    groups = {}
    for i, row in enumerate(rows):
        groups.setdefault(row["leading"], []).append(i)
    jobs = []
    for root in data["leading"]:
        r = root["index"]
        ids = groups[r]
        if r != 110 and r not in HYPER:
            sources[leading_module(r)] = f1_source(root)
        name = "assembly.Point" if r == 110 else f"assembly.Pair{r:03}"
        pieces = [ordered(i, rows[i], plan) for i in ids]
        sources[name] = source([m for mods, _ in pieces for m in mods],
                               "".join(body for _, body in pieces))
        jobs.append({"module": name, "leading": r, "rows": ids,
                     "proper": sorted({j for i in ids for j, _ in rows[i]["cuts"]})})
    schedule, done, visiting = [], set(), set()

    def visit(name):
        if name in done:
            return
        if name in visiting:
            raise ValueError(f"Circular reference to {name}")
        visiting.add(name)
        for line in sources[name].splitlines():
            if line.startswith("import ") and not line.startswith("import AxiomaticGW."):
                visit(line.split()[1])
        visiting.remove(name)
        schedule.append(name)
        done.add(name)

    # The point product and the short transfer at 99 use no new proper graphs.
    first = [110, 99, 94, 97, 98]
    jobs.sort(key=lambda job: first.index(job["leading"]) if job["leading"] in first
              else len(first) + job["leading"])
    for job in jobs:
        visit(job["module"])
    if done != sources.keys():
        raise ValueError("Unreachable proof module")
    manifest = {"status": "Unverified Lean inputs", "jobs": jobs, "schedule": schedule, "claims": rows,
                "dependencies": [dict(t, proof=spec) for t, spec in zip(tails, plan)],
                "sha256": {m: hashlib.sha256(s.encode()).hexdigest() for m, s in sources.items()}}
    return sources, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    raw = (args.packet / "pair-graphs.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != "3226015828d38966004238e8f4645610130935bf76c8c9a97ccfa0b9821a417f":
        raise ValueError("Changed graph packet")
    data = json.loads(raw)["X1"]
    queries = list(map(json.loads, (args.packet / "after-F1/X1-open.jsonl").read_text().splitlines()))
    sources, manifest = build(data, queries)
    out = args.workspace / "assembly"
    if not args.check:
        out.mkdir(exist_ok=True)
    files = {args.workspace / (m.replace(".", "/") + ".lean"): s for m, s in sources.items()}
    files[out / "manifest.json"] = json.dumps(manifest, sort_keys=True, indent=2) + "\n"
    for path, text in files.items():
        if path.exists() or args.check or path.parent != out:
            if path.read_text() != text:
                raise ValueError(f"Stale source {path}")
        else:
            with path.open("x") as f:
                f.write(text)
    print(len(manifest["claims"]), "ordered drafts,", len(sources), "modules,",
          dict(Counter(d["proof"][0] for d in manifest["dependencies"])))


if __name__ == "__main__":
    main()
