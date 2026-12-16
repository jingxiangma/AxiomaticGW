#!/usr/bin/env python3
"""Replay every supported term of one native inventory as a single Lean class.

Pass --require-complete to require coverage of every recorded locus. Native
enumeration of the true fixed maps remains named external evidence. The Lean
source retains each individual toric replay and realizes their unnormalized sum.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import check_report, integer, polynomial, require
from export_gkm_inputs import ADMCYCLES_VERSION, PIN, SAGE_VERSION, digest
from gkm_genus_two_degree_zero import query_text
import gkm_locus_inventory as inventory
from gkm_packet_descendant import verify_stage
import gkm_stable_locus_replay as locus_replay
from gkm_stable_locus_factor_lean import FRAMES, fin, literal


def equal(a, b):
    """JSON equality with booleans and exact integers kept distinct."""
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


def verify_graph(request, frame):
    vertices, edges = request["vertices"], request["edges"]
    require(isinstance(vertices, list) and vertices and isinstance(edges, list), "Malformed locus incidence")
    images = {}
    for i, v in enumerate(vertices):
        require(set(v) == {"genus","image","marks"} and integer(v["genus"]) >= 0
                and 0 <= integer(v["image"]) < len(frame["points"]) and isinstance(v["marks"], list)
                and sorted(v["marks"]) == v["marks"], "Invalid fixed vertex")
        for m in v["marks"]:
            require(integer(m) not in images, "Repeated locus marking")
            images[m] = v["image"]
    require(sorted(images) == list(range(1, len(request["insertions"]) + 1)), "Missing locus marking")
    walls = {frozenset((w["source"], w["target"])): w["class"] for w in frame["edges"]}
    degree = [0]*len(request["class"])
    adjacent = [set() for _ in vertices]
    require(sorted(edges) == edges, "Edges are not in canonical order")
    for edge in edges:
        require(isinstance(edge, list) and len(edge) == 3, "Malformed locus edge")
        v, w, d = map(integer, edge)
        require(0 <= v < w < len(vertices) and d > 0, "Bad endpoints or cover degree")
        wall = walls.get(frozenset((vertices[v]["image"],vertices[w]["image"])))
        require(wall is not None, "Locus does not map to a wall")
        degree = [a+d*b for a,b in zip(degree,wall)]
        adjacent[v].add(w)
        adjacent[w].add(v)
    seen, stack = {0}, [0]
    while stack:
        new = adjacent[stack.pop()] - seen
        seen.update(new)
        stack.extend(new)
    require(len(seen) == len(vertices) and degree == request["class"] and
            sum(v["genus"] for v in vertices) + len(edges)+1-len(vertices) == request["genus"],
            "Locus connectivity, full curve or genus differs from the query")
    return images


def validate(query, data, *, require_complete=False):
    frames_raw = inventory.FRAME.read_bytes()
    frames = locus_replay.read(frames_raw)
    check_report(frames)
    frame = inventory.validate_query(query, frames)
    require(set(data) == {"schema_version","kind","query","source","sage","admcycles","frame_sha256",
                          "exporter_sha256","native_count","counts","complete_relative_to_native_enumeration",
                          "loci"} and integer(data["schema_version"]) == 1 and data["kind"] == inventory.KIND,
            "Wrong inventory version or fields")
    require(equal(query, data["query"]), "Inventory is bound to another query")
    require(equal(data["source"], locus_replay.read(PIN.read_bytes()))
            and data["sage"] == SAGE_VERSION and data["admcycles"] == ADMCYCLES_VERSION
            and data["frame_sha256"] == hashlib.sha256(frames_raw).hexdigest()
            and data["exporter_sha256"] == hashlib.sha256(Path(inventory.__file__).read_bytes()).hexdigest(),
            "Inventory source, native environment or target frame mismatch")
    require(isinstance(data["loci"],list), "Expected a locus list")
    ids, counts = [], Counter()
    for row in data["loci"]:
        require(set(row) == {"id","request","status","zero_marks","unsupported_geometry","rational_vertex_excess"},
                "Malformed inventory entry")
        r = row["request"]
        require(set(r) == set(query) | {"vertices","edges"} and equal({k:r[k] for k in query}, query),
                "Recorded locus belongs to another query")
        images = verify_graph(r, frame)
        key = digest({k:r[k] for k in ("target", "vertices", "edges")})
        require(key == row["id"], "Wrong native locus ID")
        ids.append(key)
        zeros = [m for m,(state,_) in enumerate(query["insertions"],1) if not polynomial(
            frame["basis_to_fixedpoint"][images[m]][frame["basis"].index(state)]["numerator"])]
        evidence = inventory.classify(r, zeros)
        require(equal({k:row[k] for k in evidence},evidence), "Unjustified class exclusion or classification")
        counts[evidence["status"]] += 1
    require(ids == sorted(set(ids)) and len(ids) == integer(data["native_count"]),
            "Duplicate, unordered or missing recorded locus")
    require(equal(data["counts"], {s:counts[s] for s in inventory.STATUS}) and
            data["complete_relative_to_native_enumeration"] is (counts["uncovered"] == 0),
            "Incorrect coverage or counts")
    require(not require_complete or not counts["uncovered"], "Recorded loci still have uncovered geometry")
    return frame


def disposition_source(query, data, frame, prefixes, namespace, digest_hex):
    state_data = {**query,"powers":[a for _,a in query["insertions"]],"labels":[s for s,_ in query["insertions"]]}
    q = query_text(state_data)
    v = len(frame["basis"])
    complete = data["complete_relative_to_native_enumeration"]
    rows = data["loci"]
    status = lambda s: [r["id"] for r in rows if r["status"] == s]
    strings = lambda xs: literal(json.dumps(x) for x in xs)
    states = [frame["basis"].index(s) for s,_ in query["insertions"]]
    held = {name: [(i, row) for i, row in enumerate(rows) if row["status"] == name]
            for name in inventory.STATUS}
    records = []
    for row in rows:
        r = row["request"]
        vertices = literal(f"({v['genus']},{v['image']},{literal(map(str,v['marks']))})" for v in r["vertices"])
        edges = literal(f"({a},{b},{d})" for a,b,d in r["edges"])
        records.append(f"⟨{json.dumps(row['id'])}, {vertices}, {edges}⟩")
    zeros, excesses = [], []
    for idx, row in held["zero_insertion"]:
        mark = row["zero_marks"][0]
        vertex, = (i for i, v in enumerate(row["request"]["vertices"]) if mark in v["marks"])
        zeros.append(f"({idx},{vertex},{mark})")
    for idx, row in held["zero_vertex_degree"]:
        excesses.append(f"({idx},{row['rational_vertex_excess'][0]['vertex']})")
    lines = [f"namespace {namespace}", "open AxiomaticGW AxiomaticGW.GKM.EquivariantCoefficients",
             f"def request : SurfaceQuery {locus_replay.SURFACES[query['target']]} := {q}",
             "/-- External provenance of the supplied native enumeration. -/",
             f'def nativeRevision : String := "{data["source"]["revision"]}"',
             f'def inventorySHA256 : String := "{digest_hex}"',
             "/-- Vertex fields are genus, fixed-point index and the one-based original markings. -/",
             "structure RecordedLocus where",
             "  id : String", "  vertices : List (ℕ × ℕ × List ℕ)", "  edges : List (ℕ × ℕ × ℕ)",
             "  deriving Inhabited",
             "def records : List RecordedLocus := " + literal(records),
             "def recordedIds : List String := records.map (·.id)"]
    for name, kind in [("zeroInsertionIds","zero_insertion"),("zeroDegreeIds","zero_vertex_degree"),
                       ("uncoveredIds","uncovered"),("supportedIds","supported_candidate")]:
        lines.append(f"def {name} : List String := " + strings(status(kind)))
    lines += ["/-- Every recorded native identifier appears in exactly one disposition. -/",
              "theorem recorded_partition : recordedIds.Nodup ∧",
              "    recordedIds.Perm (zeroInsertionIds ++ zeroDegreeIds ++ uncoveredIds ++ supportedIds) := by",
              "  decide +kernel",
              f"private def states : List (Fin {v}) := " + literal(fin(i) for i in states),
              "theorem state_binding : states = request.insertions.map",
              "    (fun a ↦ ExceptionalMarkedGraphSupport.stateIndex a.label) := by decide +kernel",
              "/-- Each witness selects a recorded locus, its vertex, and an original marking. -/",
              "def zeroReferences : List (ℕ × ℕ × ℕ) := " + literal(zeros),
              "theorem zero_reference_binding :",
              "    zeroReferences.map (fun (i,_,_) ↦ (records.getD i default).id) = zeroInsertionIds ∧",
              "    (zeroReferences.all fun (i,j,m) ↦",
              "      let r := records.getD i default",
              "      let vertex := r.vertices.getD j default",
              f"      decide (i < records.length ∧ j < r.vertices.length ∧ vertex.2.1 < {v} ∧",
              "        0 < m ∧ m ≤ states.length ∧ m ∈ vertex.2.2 ∧",
              "        (r.vertices.filter (fun p ↦ m ∈ p.2.2)).length = 1)) = true := by decide +kernel",
              "/-- A marked vertex of each actual excluded graph evaluates its own state to zero. -/",
              "theorem zero_insertions :",
              "    (zeroReferences.map (fun (i,j,m) ↦",
              "      let vertex := (records.getD i default).vertices.getD j default",
              f"      SurfaceFrames.{FRAMES[query['target']]}.request.restrictions",
              f"        (Fin.ofNat {v} vertex.2.1) (states.getD (m-1) 0))) =",
              "      List.replicate zeroInsertionIds.length (0 : Coefficient) := by rfl",
              "/-- Each pair identifies the graph and its over-decorated rational vertex. -/",
              "def excessReferences : List (ℕ × ℕ) := " + literal(excesses),
              "theorem zero_degree_bounds :",
              "    excessReferences.map (fun (i,_) ↦ (records.getD i default).id) = zeroDegreeIds ∧",
              "    (excessReferences.all fun (i,j) ↦",
              "      let r := records.getD i default",
              "      let vertex := r.vertices.getD j default",
              "      let marks := vertex.2.2",
              "      let arity := marks.length + (r.edges.filter (fun e ↦ e.1 == j)).length +",
              "        (r.edges.filter (fun e ↦ e.2.1 == j)).length",
              "      let total := (marks.map fun m ↦ (request.insertions.map (·.psi)).getD (m-1) 0).sum",
              "      decide (i < records.length ∧ j < r.vertices.length ∧ vertex.1 = 0 ∧",
              "        marks.Nodup ∧ (marks.all fun m ↦ 0 < m ∧ m ≤ request.insertions.length) = true ∧",
              "        3 ≤ arity ∧ arity - 3 < total)) = true := by decide +kernel"]
    audits = ["recorded_partition","state_binding","zero_reference_binding","zero_insertions","zero_degree_bounds"]
    if complete:
        lines += ["/-- Every recorded locus was covered or excluded at class level. -/",
                  "theorem complete_record : uncoveredIds = [] := rfl"]
        audits.append("complete_record")
    bindings = []
    for prefix, (index, row) in zip(prefixes, held["supported_candidate"]):
        record = f"(records.getD {index} default)"
        bindings.append(f"({prefix}.request = request ∧ {record}.id = {json.dumps(row['id'])} ∧ "
                        f"{prefix}.vertices = {record}.vertices.map (·.2) ∧ {prefix}.edges = {record}.edges)")
    require(len(prefixes) == len(held["supported_candidate"]), "Missing supported class binding")
    proof = "by decide +kernel"
    if len(bindings) > 1:
        proof = "⟨" + ", ".join(["by decide +kernel"] * len(bindings)) + "⟩"
    lines += ["theorem query_binding : " + (" ∧ ".join(bindings) or "True") + " := " + proof]
    audits += ["query_binding"]
    return lines, audits


def assembly(query, data, frame, prefixes, namespace, digest_hex):
    lines, audits = disposition_source(query, data, frame, prefixes, namespace, digest_hex)
    arity = f"(Fin {len(query['insertions'])})"
    complete = data["complete_relative_to_native_enumeration"]
    # Keep the empty supported sum a genuine zero in the same free module.
    module = f"(TautologicalStratum request.genus {arity} →₀ Coefficient)"
    raw = " + ".join(f"(show {module} from {p}.rawClass)" for p in prefixes) or "0"
    realized = " + ".join(f"(∑ i : Fin {p}.powers.length, {p}.assembled ({p}.rowPowers i) • "
                          f"Z.map (StrataModule.basis ({p}.rowStratum i)))" for p in prefixes) or "0"
    name = "recordedRawClass" if complete else "supportedRawClass"
    lines += ["/-- Sum over supported raw fixed-locus classes in the supplied record.",
              "Each summand already contains its localization weight. -/",
              f"noncomputable def {name} : TautologicalStratum request.genus {arity} →₀ Coefficient := {raw}",
              f"theorem realize_inventory {{C : StableCurveCohomology Coefficient}}",
              f"    (Z : StrataRealization C request.genus {arity}) :",
              f"    Finsupp.linearCombination Coefficient (fun s ↦ Z.map (StrataModule.basis s)) {name} =",
              f"      {realized} := by"]
    if not prefixes:
        lines += [f"  exact map_zero _"]
    elif len(prefixes) == 1:
        lines += ["  exact " + prefixes[0]+".realize_rawClass Z"]
    else:
        lemmas = []
        for i, prefix in enumerate(prefixes):
            key = f"term{i}"
            lemmas.append(key)
            lines += [f"  have {key} : Finsupp.linearCombination Coefficient",
                      f"      (fun s ↦ Z.map (StrataModule.basis s)) (show {module} from {prefix}.rawClass) =",
                      f"      ∑ i : Fin {prefix}.powers.length, {prefix}.assembled ({prefix}.rowPowers i) •",
                      f"        Z.map (StrataModule.basis ({prefix}.rowStratum i)) := {prefix}.realize_rawClass Z"]
        lines.append(f"  simp only [{name}, map_add, " + ", ".join(lemmas) + "]")
    audits += ["realize_inventory"]
    lines += ["end "+namespace, *("#print axioms "+namespace+"."+a for a in audits)]
    return "\n".join(lines), audits


def replay(query_raw, inventory_raw, classes, *, require_complete=False, output=None, expected_sha256=None):
    digest_hex = hashlib.sha256(inventory_raw).hexdigest()
    require(expected_sha256 is None or expected_sha256 == digest_hex, "Inventory differs from the supplied digest")
    query, data = map(locus_replay.read, (query_raw, inventory_raw))
    frame = validate(query, data, require_complete=require_complete)
    namespace = "AxiomaticGW.GKM.StableInventory_"+digest_hex[:16]
    imports = {"import AxiomaticGW.GKM.EquivariantCoefficients","import AxiomaticGW.Surfaces.Queries",
               "import AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport",
               "import AxiomaticGW.GKM.Fixtures.SurfaceFrames", "import AxiomaticGW.Tautological.StrataRealization"}
    blocks, audits, prefixes = [], [], []
    for row in data["loci"]:
        if row["status"] != "supported_candidate":
            continue
        stem = row["id"]
        req, report = classes/(stem+"-request.json"), classes/(stem+".json")
        require(req.is_file() and report.is_file(), "Missing class request or packet for "+stem)
        submitted = locus_replay.read(req.read_bytes())
        require(equal(submitted,row["request"]), "Materialized request differs from the inventory locus")
        raw = report.read_bytes()
        s, p = locus_replay.generate(submitted, locus_replay.read(raw), hashlib.sha256(raw).hexdigest())
        imports.update(line for line in s.splitlines() if line.startswith("import "))
        blocks.append("\n".join(line for line in s.splitlines() if not line.startswith("import ")))
        prefixes.append(p)
        audits.append((p,locus_replay.AUDITS))
    block, names = assembly(query, data, frame, prefixes, namespace, digest_hex)
    source = "\n".join(sorted(imports)) + "\n\nnoncomputable section\n" + "\n".join(blocks+[block]) + "\n"
    with tempfile.TemporaryDirectory(prefix="gkm-inventory-replay-") as tmp:
        verify_stage(Path(tmp),"StableInventory",source,audits+[(namespace,names)])
    if output:
        output.write_text(source)
    return {"status":"kernel_checked","complete_relative_to_native_enumeration":data["complete_relative_to_native_enumeration"],
            "counts": data["counts"], "inventory_sha256":digest_hex,"native_revision":data["source"]["revision"],
            "namespace":namespace,"class":("recordedRawClass" if data["complete_relative_to_native_enumeration"]
                                          else "supportedRawClass"),
            "enumeration_evidence":"externally supplied native fixed_loci inventory"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query",type=Path)
    parser.add_argument("inventory",type=Path)
    parser.add_argument("--classes",type=Path,required=True)
    parser.add_argument("--lean-output",type=Path)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--expected-sha256", help="Independent digest of the externally obtained native inventory")
    args=parser.parse_args()
    try:
        result=replay(args.query.read_bytes(),args.inventory.read_bytes(),args.classes,
                      require_complete=args.require_complete, output=args.lean_output, expected_sha256=args.expected_sha256)
    except (ValueError, OSError, KeyError, TypeError) as error:
        parser.exit(1, str(error)+"\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
