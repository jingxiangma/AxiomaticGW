#!/usr/bin/env python3
"""Export or replay stabilized rational contributions to a pinned native locus inventory."""
import argparse
from collections import Counter
import hashlib
import os
from pathlib import Path
import tempfile
import json

from check_gkm_inputs import RationalFunction, require
from export_gkm_inputs import producer_source
from gkm_packet_descendant import verify_stage
import gkm_locus_inventory as native
import gkm_locus_inventory_replay as inventory
from gkm_stable_locus_replay import fraction, read


def coverage(query, data):
    """Refine only the exclusions due to unstable rational contracted components."""
    frame = inventory.validate(query, data)
    rows = []
    for row in data["loci"]:
        status = row["status"]
        if status == "uncovered":
            issues = row["unsupported_geometry"]
            if (2 * query["genus"] - 2 + len(query["insertions"]) > 0 and
                    all(issue["kind"] == "unstable_contracted_vertex" for issue in issues)):
                status = "zero_vertex_degree" if row["rational_vertex_excess"] else "supported_candidate"
        rows.append({**row, "status": status})
    counts = Counter(row["status"] for row in rows)
    return frame, {**data, "loci": rows, "counts": {s: counts[s] for s in native.STATUS},
                   "complete_relative_to_native_enumeration": counts["uncovered"] == 0}


def export_classes(query, data, dest, checkout, check=False):
    from gkm_rational_locus_class import export

    frame, report = coverage(query, data)
    producer, pin = producer_source(checkout)
    require(inventory.equal(pin, data["source"]), "Producer differs from the native inventory")
    if not check:
        dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="gkm-rational-inventory-export-") as tmp:
        keys = ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME")
        old = {k: os.environ.get(k) for k in keys}
        try:
            for key in keys:
                path = Path(tmp) / key
                path.mkdir()
                os.environ[key] = str(path)
            (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
            for row in report["loci"]:
                if row["status"] == "supported_candidate":
                    packet = export(producer, pin, row["request"], frame, data["frame_sha256"])
                    native.record_json(dest / (row["id"] + ".json"), packet, check)
        finally:
            for key, value in old.items():
                if value is None:
                    os.environ.pop(key, None)
                else:
                    os.environ[key] = value
    return report["counts"]


def single_cover(query):
    return query["genus"] == 0 and sum(query["class"]) == 1


def single_cover_source(query):
    """Compare all incidences, even those removed by exact class exclusions."""
    from gkm_stable_locus_factor_lean import FRAMES

    table = f"CurveReplay.{FRAMES[query['target']]}.tables"
    lines = ["open SingleCoverInventory", "set_option maxHeartbeats 0",
             "def incidences : List Incidence := records.map fun r ↦ (r.vertices, r.edges)",
             "/-- Each wall and original marking distribution occurs exactly once. -/",
             "theorem single_cover_support : incidences.Nodup ∧",
             f"    incidences.Perm (enumerate {table} request.beta request.insertions.length) :=",
             "  ⟨by decide +kernel, by decide +kernel⟩",
             "/-- Every connected rational marked support in this class has a recorded row. -/",
             f"theorem covers_fixed_graph {{m : ℕ}} (G : FixedGraphSupport {table} (m + 1) m)",
             "    (hG : G.degree = request.beta) (marks : Fin request.insertions.length → Fin (m + 1)) :",
             f"    m = 1 ∧ ∃ t, ({table}.edges t).curve = request.beta ∧",
             "      (∀ a, G.edgeIndex a = t ∧ (G.cover a : ℕ) = 1) ∧",
             f"      incidence ({table}.edges t).source ({table}.edges t).target",
             f"        (atPoint G marks ({table}.edges t).source)",
             f"        (atPoint G marks ({table}.edges t).target) ∈ incidences := by",
             "  obtain ⟨hm, t, ht, hc, h⟩ := SingleCoverInventory.covers (by decide +kernel)",
             "    (by decide +kernel) (by decide +kernel) G hG marks",
             "  exact ⟨hm, t, ht, hc, single_cover_support.2.mem_iff.mpr h⟩"]
    return lines, ["single_cover_support", "covers_fixed_graph"]


def primitive_triple(query, data):
    """Every positive class in the primitive window has one moving degree-one cover."""
    if not data["complete_relative_to_native_enumeration"] or not single_cover(query):
        return False
    marks = query["insertions"]
    beta = query["class"]
    return (len(marks) == 3 and all(k == 0 for _, k in marks)
            and (query["target"] != "X1" or beta[0] == 1))


def triple_source(query, frame, prefixes, packets):
    """Prove cancellation in the field, then compare classes on the three-point curve."""
    from gkm_semisimple_action import coefficient_source
    from gkm_stable_locus_replay import SURFACES

    target = SURFACES[query["target"]]
    d = f"⟨{query['class'].index(1)}, by decide⟩"
    table = {"X0": "plane", "X1": "one", "X2": "two"}[query["target"]]
    i, j, k = (frame["basis"].index(s) for s, _ in query["insertions"])
    inputs = f"{target} {d} {i} {j} {k}"
    cubic = f"tensor x y {target} (direction {target} {d}) {i} {j} {k}"
    native = [p["native_integral"] for p in packets]
    cert, scalar, names = coefficient_source(native, [])
    total = " + ".join(p + ".nativeIntegral" for p in prefixes) or "0"
    expression = " + ".join("(" + scalar(v) + ")" for v in native) or "0"
    lines = ["open PrimitiveNovikovWindow SmallQuantumGeneratorComparison",
             "set_option maxHeartbeats 0",
             "/-- The exact ordered primary triple, in its full minimal curve class. -/",
             f"theorem primitive_request : request = ⟨0, curve {target} {d},",
             f"    [⟨state {target} {i}, 0⟩, ⟨state {target} {j}, 0⟩, ⟨state {target} {k}, 0⟩]⟩ := by decide +kernel",
             *cert,
             "/-- Cancellation takes place in the character field before specialization. -/",
             f"theorem complete_cubic : {total} = {cubic} := by",
             f"  change {expression} = SmallQuantumGeneratorData.{table} x y {query['class'].index(1)} {i} {j} {k}"]
    # A zero total selects the default branch of the cubic table. This
    # only chooses a tactic: Lean checks the lookup and the field identity.
    vanishes = not sum(map(fraction, native), RationalFunction.constant(0)).numerator
    if not prefixes:
        lines.append("  rfl")
    elif names:
        lines += ["  change _ = (0 : Coefficient)" if vanishes else f"  simp only [SmallQuantumGeneratorData.{table}]",
                  "  field_simp [" + ", ".join(v + "_ne" for v in names.values()) + "]",
                  "  simp only [" + ", ".join(names.values()) + "]",
                  "  ring"]
    elif vanishes:
        lines += ["  change _ = (0 : Coefficient)", "  ring"]
    else:
        lines.append(f"  norm_num [SmallQuantumGeneratorData.{table}]")
    applied = "recordedClass U Z" if prefixes else "recordedClass (C := C)"
    arities = sorted({3 + len(p["contraction"]["auxiliary"]) for p in packets})
    geometry = ["    (P : PsiClasses C) (G : PointTarget.GenusZeroPsiFormula P I)"] if prefixes else []
    for n in arities:
        h = "StableArity.zero_fin_three" if n == 3 else "PointTarget.genusZero_four_stable"
        geometry += [f"    (hp{n} : (Z 0 (Fin {n})).LegPsiCompatible P {h})",
                     f"    (hf{n} : (Z 0 (Fin {n})).map (StrataModule.basis (.fundamental _ _ {h})) = 1)"]
    args = " ".join(["U", "Z", "P", "G"] + [f"hp{n} hf{n}" for n in arities]) if prefixes else "(I := I)"
    lines += ["theorem integrate_inventory", *geometry,
              f"    : I.integrate 0 (Fin 3) StableArity.zero_fin_three ({applied}) = {cubic} := by"]
    if prefixes:
        terms = []
        for index, (p, packet) in enumerate(zip(prefixes, packets)):
            n = 3 + len(packet["contraction"]["auxiliary"])
            terms.append(f"term{index}")
            lines += [f"  have term{index} : I.integrate 0 (Fin 3) StableArity.zero_fin_three",
                      f"      ({p}.stabilizedValue U Z) = {p}.nativeIntegral :=",
                      f"    {p}.integrate_stabilizedValue U Z P G hp{n} hf{n}"]
        lines += ["  rw [realize_inventory, ← complete_cubic]"]
        if len(prefixes) > 1:
            lines.append("  simp only [map_add, " + ", ".join(terms) + "]")
        else:
            lines.append("  exact term0")
    else:
        lines.append("  rw [realize_inventory, map_zero, complete_cubic]")
    lines += ["/-- Ordinary specialization of the integral of the entire recorded class. -/",
              "theorem ordinary_inventory", *geometry,
              f"    : Specializes (I.integrate 0 (Fin 3) StableArity.zero_fin_three ({applied}))",
              f"      (SurfaceGenusZero.primaryValue {target} (curve {target} {d})",
              f"        {{state {target} {i}, state {target} {j}, state {target} {k}}}) := by",
              f"  rw [integrate_inventory {args}]",
              f"  exact three_point_specializes {inputs}"]
    if prefixes and 3 not in arities:
        geometry.append("    (hf3 : (Z 0 (Fin 3)).map (StrataModule.basis (.fundamental _ _ StableArity.zero_fin_three)) = 1)")
    if prefixes:
        geometry.append("    (D : ConnectedDegreeZero C)")
    lines += ["/-- Equality with the complete moving-frame class on the three-point curve. -/",
              "theorem semisimple_inventory", *geometry,
              f"    : {applied} = (frame {target}).surfaceClass (certified {target})",
              f"      (curve {target} {d}) (curve_mem {target} {d}) 0 (Z 0 (Fin 3))",
              f"      ![Pi.single {i} 1, Pi.single {j} 1, Pi.single {k} 1] := by"]
    if prefixes:
        lines += [f"  rw [surface_three_point, hf3, three_point_class D G ({applied}),",
                  f"    integrate_inventory {args}]"]
    else:
        lines += ["  rw [surface_three_point, ← complete_cubic, zero_smul, realize_inventory]"]
    return lines, ["primitive_request", "complete_cubic", "integrate_inventory", "ordinary_inventory",
                   "semisimple_inventory"]


def assembly(query, data, frame, prefixes, packets, namespace, digest_hex):
    lines, audits = inventory.disposition_source(query, data, frame, prefixes, namespace, digest_hex)
    supported = [i for i, r in enumerate(data["loci"]) if r["status"] == "supported_candidate"]
    indices = ", ".join(map(str, supported))
    lines += [f"private def supportedIndices : List ℕ := [{indices}]",
              "theorem rational_source_binding :",
              "    supportedIndices.map (fun i ↦ (records.getD i default).id) = supportedIds ∧",
              "    (supportedIndices.all fun i ↦ i < records.length &&",
              "      ((records.getD i default).vertices.all fun v ↦ v.1 == 0)) = true := by decide +kernel"]
    audits.append("rational_source_binding")
    lines += ["variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}",
              "    (U : ForgetfulPushforward C I)",
              "    (Z : ∀ j (V : Type), [Fintype V] → StrataRealization C j V)"]
    name = "recordedClass" if data["complete_relative_to_native_enumeration"] else "supportedClass"
    space = f"C.H {query['genus']} (Fin {len(query['insertions'])})"
    terms = [f"(show {space} from {p}.stabilizedValue U Z)"
             for p in prefixes]
    sum_lemmas = ["List.sum_nil"]
    if prefixes:
        sum_lemmas.extend(["List.sum_cons", "add_zero"])
    if len(prefixes) > 2:
        sum_lemmas.append("add_assoc")
    lines += ["/-- Each recorded rational locus uses its own stabilization to the original marking set. -/",
              f"noncomputable def {name} : {space} :=",
              f"  ([{', '.join(terms)}] : List ({space})).sum",
              f"theorem realize_inventory : {name} " + ("U Z" if prefixes else "(C := C)") + " =",
              "    " + (" + ".join(terms) or "0") + " := by",
              f"  simp only [{name}, {', '.join(sum_lemmas)}]"]
    audits += ["realize_inventory"]
    if single_cover(query):
        extra, names = single_cover_source(query)
        lines.extend(extra)
        audits.extend(names)
    if primitive_triple(query, data):
        extra, names = triple_source(query, frame, prefixes, packets)
        lines.extend(extra)
        audits.extend(names)
    lines += ["end " + namespace, *("#print axioms " + namespace + "." + a for a in audits)]
    return "\n".join(lines), audits, name


def replay(query_raw, inventory_raw, classes, *, require_complete=False, output=None, expected_sha256=None):
    query, data = map(read, (query_raw, inventory_raw))
    digest_hex = hashlib.sha256(inventory_raw).hexdigest()
    require(expected_sha256 is None or expected_sha256 == digest_hex, "Inventory differs from the supplied digest")
    frame, report = coverage(query, data)
    complete = report["complete_relative_to_native_enumeration"]
    require(not require_complete or complete, "Recorded loci still have uncovered geometry")
    from gkm_rational_locus_replay import audited, generate

    namespace = "AxiomaticGW.GKM.RationalInventory_" + digest_hex[:16]
    imports = {"import AxiomaticGW.GKM.EquivariantCoefficients", "import AxiomaticGW.Surfaces.Queries",
               "import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport",
               "import AxiomaticGW.GKM.Fixtures.SurfaceFrames", "import AxiomaticGW.Tautological.StrataRealization",
               "import AxiomaticGW.CohFT.Tautological"}
    if single_cover(query):
        imports.add("import AxiomaticGW.GKM.SingleCoverInventory")
    if primitive_triple(query, report):
        imports.add("import AxiomaticGW.GKM.Fixtures.PrimitivePacketThreePoint")
    blocks, audits, prefixes, packets = [], [], [], []
    for row in report["loci"]:
        if row["status"] == "supported_candidate":
            path = classes / (row["id"] + ".json")
            require(path.is_file(), "Missing rational fixed-locus packet for " + row["id"])
            raw = path.read_bytes()
            packet = read(raw)
            source, prefix = generate(row["request"], packet, hashlib.sha256(raw).hexdigest())
            imports.update(line for line in source.splitlines() if line.startswith("import "))
            blocks.append("\n".join(line for line in source.splitlines() if not line.startswith("import ")))
            audits.append((prefix, audited(packet)))
            prefixes.append(prefix)
            packets.append(packet)
    block, names, name = assembly(query, report, frame, prefixes, packets, namespace, digest_hex)
    source = "\n".join(sorted(imports)) + "\n\nnoncomputable section\n" + "\n".join(blocks + [block]) + "\n"
    with tempfile.TemporaryDirectory(prefix="gkm-rational-inventory-replay-") as tmp:
        verify_stage(Path(tmp), "RationalInventory", source, audits + [(namespace, names)])
    if output:
        output.write_text(source)
    return {"status": "kernel_checked", "complete_relative_to_native_enumeration": complete,
            "counts": report["counts"], "inventory_sha256": digest_hex, "native_revision": data["source"]["revision"],
            "namespace": namespace, "class": name, "inventory_theorems": names,
            "audited_theorems": sum(len(a) for _, a in audits) + len(names),
            "enumeration_evidence": ("Lean-checked single-cover incidences in the pinned wall table"
                                     if single_cover(query) else "externally supplied native fixed_loci inventory")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("export", "replay"):
        cmd = modes.add_parser(mode)
        cmd.add_argument("query", type=Path)
        cmd.add_argument("inventory", type=Path)
        cmd.add_argument("--classes", required=True, type=Path)
        if mode == "export":
            cmd.add_argument("--producer", required=True, type=Path)
            cmd.add_argument("--check", action="store_true")
        else:
            cmd.add_argument("--expected-sha256", help="Independently obtained digest of the native enumeration")
            cmd.add_argument("--require-complete", action="store_true")
            cmd.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        query, data = args.query.read_bytes(), args.inventory.read_bytes()
        if args.mode == "export":
            result = export_classes(read(query), read(data), args.classes, args.producer, args.check)
        else:
            result = replay(query, data, args.classes, require_complete=args.require_complete,
                            expected_sha256=args.expected_sha256, output=args.lean_output)
    except (OSError, KeyError, ValueError, TypeError) as error:
        parser.exit(1, str(error) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
