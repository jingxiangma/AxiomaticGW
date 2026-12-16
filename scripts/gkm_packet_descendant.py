#!/usr/bin/env python3
"""Bind one ordered, stable surface-descendant query to a verified finite Novikov calibration."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

import check_gkm_inputs as codec
import gkm_novikov_action as nov
import gkm_semisimple_action as jet
from gw_query import LABELS, checked_axioms, natural, replay_lean


def select(query, frame, *, require_full_order=True):
    codec.require(isinstance(query, dict) and set(query) == {"target", "genus", "class", "insertions"},
                  "Expected target, genus, class and ordered insertions")
    codec.require(query["target"] == frame["target"], "Query and calibration have different targets")
    genus = natural(query["genus"])
    codec.require(isinstance(query["class"], list) and len(query["class"]) == len(frame["curve_generators"]),
                  "Expected the full effective curve vector")
    beta = [natural(c) for c in query["class"]]
    codec.require(beta in frame["classes"], "Requested class exceeds the verified energy bound")
    marks = query["insertions"]
    codec.require(isinstance(marks, list) and all(isinstance(m, list) and len(m) == 2 and
                  isinstance(m[0], str) and m[0] in frame["surface_basis"] for m in marks),
                  "Expected ordered [surface basis label, cotangent power] insertions")
    powers = [natural(m[1]) for m in marks]
    codec.require(2*genus-2+len(marks) > 0, "The labelled curve arity must be stable")
    dimension = 3*genus-3+len(marks)
    if require_full_order:
        codec.require(dimension <= frame["order"], "The packet loop order is below the stable dimension")
    return {"indices": [frame["surface_basis"].index(m[0]) for m in marks], "powers": powers,
            "class_index": frame["classes"].index(beta), "dimension": dimension}


def query_source(calibration_namespace, query, frame, selected):
    """Keep the semantic named request independent of the table indices used in the descendant."""
    n, genus, size = len(query["insertions"]), query["genus"], frame["state_rank"]
    power_bound = max(selected["powers"], default=0)
    suffix = jet.sha(json.dumps(query, sort_keys=True, separators=(",", ":")).encode())[:16]
    ns = calibration_namespace + ".Query_" + suffix
    def vector(xs):
        return jet.vector(list(map(str, xs)))
    literal = "[" + ", ".join(f"⟨{LABELS[name]}, {power}⟩" for name, power in query["insertions"]) + "]"
    # SurfaceQuery expresses named insertions and the full curve independently
    # of the packet's finite-table selection and basis index convention.
    return "\n".join(["", f"namespace {ns}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients Matrix",
        "noncomputable section", f"abbrev Marks := Fin {n}", f"abbrev States := Fin {size} → Coefficient",
        f"def request : SurfaceQuery X := ⟨{genus}, {vector(query['class'])}, {literal}⟩",
        f"def curve : X.Curve := b{selected['class_index']}",
        f"def stateIndex : Marks → Fin {size} := {vector(selected['indices'])}",
        f"def powers : Marks → ℕ := {vector(selected['powers'])}",
        "def insertions (s : Marks) : States := Pi.single (stateIndex s) 1", "",
        "/-- The actual packet row and ordered coordinate insertions reproduce the held named request. -/",
        f"theorem request_binding : request = ⟨{genus}, curve, List.ofFn (fun s : Marks ↦",
        "    ⟨SmallQuantumGeneratorComparison.state X (stateIndex s), powers s⟩)⟩ := by decide +kernel",
        f"theorem stable : StableArity {genus} Marks := by norm_num only [StableArity, Marks, Fintype.card_fin]",
        f"theorem sufficient_order : StableArity.dimension {genus} Marks ≤ {frame['order']} := by decide +kernel",
        f"theorem retained : curve ∈ D.bounded {frame['energy_bound']} := by rw [← X.bounded_eq]; decide +kernel",
        f"theorem maximum_power : ∀ s, powers s ≤ {power_bound} := by decide +kernel", "",
        "variable {C : StableCurveCohomology Coefficient}",
        f"    (Z : StrataRealization C {genus} Marks) (psi : PsiClasses C) (integration : StableCurveIntegration C)",
        "    (cal : ℕ → X.Curve → States →ₗ[Coefficient] States)", "",
        "/-- The field-valued descendant for precisely this request, with named geometry and tail operators. -/",
        "def value : Coefficient :=",
        "  stableDescendant stable Z psi integration cal sufficient_order curve retained powers insertions", "",
        "variable {W : Type} [AddCommGroup W] [Module ℚ W] [Module.Free ℚ W] [Module.Finite ℚ W]",
        "    {CQ : StableCurveCohomology ℚ} {Ω : GromovWittenTheory ℚ W X.Curve D CQ}",
        "    {M : StableMapDescendants Ω} {IQ : StableCurveIntegration CQ}",
        "    {U : UnstableDescendantConventions M IQ} {G : StableMapIntersection U}",
        "    {St : StableMapStabilization G} {PQ : PsiClasses CQ}",
        "    (rel : States → W → Prop) (ordinaryStates : Marks → W)", "",
        "/-- Specialization to the ordinary descendant under its ancestor and two-point comparison hypotheses. -/",
        "theorem ordinary_comparison",
        "    (K : RationalTailIntersection G St PQ) (ha : ∀ s, rel (insertions s) (ordinaryStates s))",
        f"    (regular : ∀ b (hb : b ∈ D.bounded {frame['energy_bound']}) (e : Marks → ℕ)",
        "      (a : Marks → States) (v : Marks → W), (∀ s, rel (a s) (v s)) →",
        "      Specializes (PacketDescendant.ancestor frameCertified certified stable Z psi integration b hb e a)",
        f"        (Ω.ancestorInvariant PQ IQ {genus} Marks stable b e v))",
        f"    (tails : ∀ k, 0 < k → k ≤ {power_bound} → ∀ b ∈ D.bounded {frame['energy_bound']}, b ≠ 0 →",
        "      ∀ x y, rel x y → rel (cal k b x) (U.calibrationCoefficient k b y)) :",
        "    Specializes (value Z psi integration cal)",
        f"      (M.invariant IQ {genus} Marks stable curve powers ordinaryStates) :=",
        "  PacketDescendant.ordinary_descendant frameCertified certified stable sufficient_order Z psi integration",
        f"    cal K rel {power_bound} regular tails curve retained powers insertions ordinaryStates ha maximum_power", "",
        *[f"#print axioms {ns}.{d}" for d in AUDITED], "end", f"end {ns}", ""]), ns


AUDITED = ("request_binding", "stable", "sufficient_order", "retained", "maximum_power", "value", "ordinary_comparison")


def verify_stage(directory, module, source, audits, *, save_object=False):
    path = directory / (module + ".lean")
    path.write_text(source)
    run = replay_lean(path, module_root=directory, object_file=path.with_suffix(".olean") if save_object else None)
    if run.returncode or "sorryAx" in run.stdout:
        error = re.search(r": error(?:\([^\n)]*\))?:", run.stdout)
        detail = (run.stdout[error.start()+2:][:2200] if error else
                  run.stdout[-2200:] or "Lean produced no diagnostic output.")
        raise ValueError(f"Lean rejected {module} (exit code {run.returncode}).\n" + detail.strip())
    for owner, names in audits:
        for name in names:
            checked_axioms(run.stdout, owner + "." + name)


def cubic_query_extension(query, namespace):
    """Only the empty genus-two request at curve zero has this specialization."""
    if query["genus"] != 2 or query["insertions"] or any(query["class"]):
        return "", "", {}
    imports = "import AxiomaticGW.GKM.Fixtures.UnmarkedGenusTwoDescendant\n"
    source = f"""
namespace {namespace}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
noncomputable section
variable {{C : StableCurveCohomology Coefficient}}
  {{Z : ∀ g V, [Fintype V] → StrataRealization C g V}} {{G : GiventalSmallSplits.Geometry Z}}

-- Converting the concrete packet rank to Index X costs more than the default limit.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- The regular value of the complete submitted expression at the zero curve. -/
theorem unmarked_specialization (B : UnmarkedGenusTwo.Geometry G)
    (cal : ℕ → X.Curve → States →ₗ[Coefficient] States) :
    Specializes (value (Z 2 Marks) G.elliptic.psi G.elliptic.integration cal) 0 :=
  UnmarkedGenusTwo.specializes X B frameCertified certified cal sufficient_order retained
    powers insertions (native_genusTwoHodge B insertions)

#print axioms {namespace}.unmarked_specialization
end
end {namespace}
"""
    return imports, source, {"unmarked_specialization": namespace + ".unmarked_specialization",
                             "unmarked_ordinary_value": [0, 1]}


def packet_proof(target, raw_packet, packet, held, held_frame, *, native=False, native_plane=False,
                 native_cubic=False):
    """Construct the offline proof stages and preserve the source of the native calibration."""
    packet_module = None
    native_proof = {}
    stages = []
    is_blowup = native and target in ("X1", "X2")
    if native_cubic:
        import gkm_primitive_cubic as calibration
        import gkm_primitive_cubic_replay as cubic
        # nov.check compares the submitted packet to held. Independently
        # reconstruct held, then prove the actual submitted entries in Lean.
        calibration.check_native(target, held)
        source, prefix = cubic.certificate_source(packet, held)
        packet_module = "GWNativeCubic_" + jet.sha(raw_packet)[:16]
        names = (*nov.audited_theorems(held_frame["order"]), *cubic.AUDITS)
        stages = [(packet_module, source, [(prefix, names)])]
        native_proof = {name: prefix + "." + name for name in
                        ("native_cubic_transport", "native_cubic_connection",
                         "native_cubic_moment", "native_genusTwoHodge")}
        native_proof["geometric_comparison"] = "required"
    elif is_blowup:
        import gkm_blowup_primitive_binding as binding
        import gkm_blowup_primitive_calibration as blowup
        blowup.check_native(target, held, blowup.calibration(target))
        source, prefix = binding.certificate_source(packet, held)
        packet_module = "GWNativeBlowup_" + jet.sha(raw_packet)[:16]
        names = (*nov.audited_theorems(held_frame["order"]), *binding.AUDITED)
        stages = [(packet_module, source, [(prefix, names)])]
    elif native or native_plane:
        import gkm_plane_primitive_calibration as plane
        expected = plane.calibration()
        plane.check_native(held, expected)
        owner = "AxiomaticGW.GKM.PlanePrimitiveCalibration"
        native_module = "GWNativePlane_" + jet.sha(held)[:16]
        packet_module = "GWBoundPacket_" + jet.sha(raw_packet)[:16]
        source, prefix = plane.certified_source(expected, packet, held)
        packet_source, _ = plane.certified_source(expected, packet, held, native_import=native_module)
        # Release each stage's elaboration memory. The final query imports the
        # exact .oleans just produced, while the saved source is self-contained.
        names = (*nov.audited_theorems(held_frame["order"]), *plane.native_queries.AUDITED)
        stages = [(native_module, plane.lean_source(expected), [(owner, plane.AUDITS)]),
                  (packet_module, packet_source, [(prefix, names), (owner, ["exchanged_coefficients"])])]
        native_proof = {"native_coefficients": owner + ".exchanged_coefficients",
                        "native_elliptic_diagonal": owner + ".elliptic_diagonal"}
    else:
        source, prefix = nov.lean_source(packet, held)
    return source, prefix, packet_module, stages, native_proof


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--calibration", required=True, type=Path)
    parser.add_argument("--certificate", required=True, type=Path)
    origin = parser.add_mutually_exclusive_group()
    origin.add_argument("--native", action="store_true",
                        help="Bind the first positive jet to its native archive. For a one-marked elliptic "
                             "tau_1 in a primitive class, also certify its ordinary specialization "
                             "under the elliptic realization hypotheses.")
    origin.add_argument("--native-cubic", action="store_true",
                        help="Bind the first positive window to the normalized cubic candidate "
                             "and its moving-frame equations. At a retained primitive curve, test "
                             "one genus-two insertion of any positive cotangent power. The first "
                             "power also checks archived projector moments.")
    origin.add_argument("--native-plane", action="store_true",
                        help="Bind the plane's first positive jet to its archived native localization data")
    parser.add_argument("--compare-nonzero", action="store_true",
                        help="With --native-cubic, compose a frozen third descendant with its "
                             "ordinary reconstruction theorem and nonzero localization comparison.")
    args = parser.parse_args()
    codec.require(args.certificate.suffix == ".lean", "Certificate output must be a .lean file")
    raw_query, raw_packet, held = (p.read_bytes() for p in (args.request, args.packet, args.calibration))
    query = jet.decode(raw_query)
    held_frame = jet.decode(held)["request"]
    codec.require(not args.compare_nonzero or args.native_cubic, "--compare-nonzero requires --native-cubic")
    selected = select(query, held_frame, require_full_order=not args.native_cubic)
    if args.compare_nonzero:
        import gkm_nonzero_descendants as nonzero
        nonzero.require_case(query)
    packet = nov.check(raw_packet, query["target"], held_frame["order"], held_frame["energy_bound"], held)
    source, prefix, packet_module, stages, native_proof = packet_proof(
        query["target"], raw_packet, packet, held, held_frame,
        native=args.native, native_plane=args.native_plane, native_cubic=args.native_cubic)
    if args.native_cubic and selected["dimension"] > held_frame["order"]:
        # Only a positive cotangent kills the missing top degree. Keep the
        # first-moment archive separate from the higher-power tail formula.
        import gkm_primitive_cubic_query as moment
        if len(selected["powers"]) == 1 and selected["powers"][0] > 1:
            specialized, ns, receipt = moment.power_source(prefix, query, held_frame, selected)
            query_imports, query_audits = moment.POWER_IMPORTS, moment.POWER_AUDITS
        else:
            specialized, ns, receipt = moment.query_source(prefix, query, held_frame, selected)
            query_imports, query_audits = moment.IMPORTS, moment.AUDITS
        native_proof.update(receipt)
    else:
        specialized, ns = query_source(prefix, query, held_frame, selected)
        query_imports = "import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison\n"
        query_audits = AUDITED
        native_proof["descendant_expression"] = ns + ".value"
        if args.native_cubic:
            imports, extension, receipt = cubic_query_extension(query, ns)
            if extension:
                query_imports += imports
                specialized += extension
                query_audits += ("unmarked_specialization",)
                native_proof.update(receipt)
    if args.native or args.native_plane:
        import gkm_blowup_primitive_queries as comparisons
        specialized += comparisons.labelled_comparison_source(prefix, ns, query["genus"])
        query_audits = (*AUDITED, "native_value")
        native_proof.update(native_surface_class=prefix + ".native_surfaceClass",
                            native_descendant=ns + ".native_value")
        row = comparisons.elliptic_row(query)
        if row is not None:
            query_imports += comparisons.ELLIPTIC_IMPORTS
            specialized += comparisons.labelled_elliptic_source(ns, row, selected["indices"][0])
            query_audits += comparisons.ELLIPTIC_AUDITED
            native_proof.update({name: ns + "." + name for name in comparisons.ELLIPTIC_AUDITED})
            native_proof["native_elliptic_ordinary_value"] = row["ordinary"]
    if args.compare_nonzero:
        imports, extension, receipt = nonzero.packet_extension(query, ns)
        query_imports = imports + query_imports
        specialized += extension
        query_audits += nonzero.PACKET_AUDITS
        native_proof.update(receipt)
    source = query_imports + source + specialized
    with tempfile.TemporaryDirectory(prefix="gw-verified-packet-query-") as tmp:
        directory = Path(tmp)
        for module, fragment, audits in stages:
            verify_stage(directory, module, fragment, audits, save_object=True)
        if stages:
            imports = f"import {packet_module}\n" + query_imports
            verify_stage(directory, "Query", imports + specialized, [(ns, query_audits)])
        else:
            verify_stage(directory, "Query", source, [(prefix, nov.audited_theorems(held_frame["order"])), (ns, AUDITED)])
    args.certificate.write_text(source)
    print(json.dumps({"request": query, "request_sha256": jet.sha(raw_query), "packet_sha256": jet.sha(raw_packet),
                      "calibration_sha256": jet.sha(held), "stable_dimension": selected["dimension"],
                      "requested_power_bound": max(selected["powers"], default=0),
                      "request_binding": ns + ".request_binding",
                      "ordinary_comparison": ns + ".ordinary_comparison", **native_proof}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
