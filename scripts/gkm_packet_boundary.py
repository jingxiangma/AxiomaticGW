#!/usr/bin/env python3
"""Replay one input's signed coordinate on its ordered separating self-boundary.

Old markings follow the order of states. Sides 0 and 1 are the first and
second node branches. The output selector increments a branch or leaves the
decoration unchanged. The integer claim multiplies the actual curve weight.
"""
import argparse
import json
from pathlib import Path
import sys
import tempfile

import check_gkm_inputs as codec
import gkm_novikov_action as nov
import gkm_semisimple_action as jet
from gkm_packet_descendant import verify_stage
from gw_query import LABELS, natural


KEYS = {"target", "class", "states", "genera", "sides", "leg_psi", "flag_psi",
        "kappa", "output", "coefficient"}
AUDITED = ("request_binding", "genus_binding", "retained", "supported",
           "anchors", "output_binding", "signed_claim", "raw_coefficient", "weighted_contribution")
QUERY_IMPORTS = ("import AxiomaticGW.GKM.SurfacePacketSeparatingEdges\n"
                 "import AxiomaticGW.GKM.Fixtures.SmallQuantumGeneratorComparison\n")


def numbers(values, length, name):
    codec.require(isinstance(values, list) and len(values) == length, f"Invalid {name} length")
    return [natural(value) for value in values]


def select(query, frame):
    codec.require(isinstance(query, dict) and set(query) == KEYS, "Expected an ordered self-boundary request")
    codec.require(query["target"] == frame["target"], "Request and calibration have different targets")
    beta = numbers(query["class"], len(frame["curve_generators"]), "full effective curve class")
    codec.require(beta in frame["classes"], "Requested class exceeds the retained curve window")
    states = query["states"]
    codec.require(isinstance(states, list) and all(isinstance(s, str) and s in frame["surface_basis"]
                  and s in LABELS for s in states), "Expected ordered named surface-basis states")
    g = numbers(query["genera"], 2, "ordered vertex genera")
    sides = numbers(query["sides"], len(states), "old marking sides")
    codec.require(all(v in (0, 1) for v in sides), "Old marking sides must be 0 or 1")
    p = numbers(query["leg_psi"], len(states), "old cotangent powers")
    b = numbers(query["flag_psi"], 2, "ordered node cotangent powers")
    codec.require(isinstance(query["kappa"], list) and len(query["kappa"]) == 2,
                  "Expected two ordered positive-kappa lists")
    kappa_degree = 0
    for row in query["kappa"]:
        codec.require(isinstance(row, list), "Expected a list of kappa index/multiplicity pairs")
        last = 0
        for pair in row:
            j, power = numbers(pair, 2, "positive kappa index/multiplicity")
            codec.require(j > last and power > 0, "Expected increasing positive kappa indices with positive powers")
            last = j
            kappa_degree += j * power
    codec.require(query["output"] in ("left", "right", "unchanged"), "Unknown ordered output selector")
    codec.integer(query["coefficient"])
    counts = [sides.count(v) for v in (0, 1)]
    codec.require(all(2*g[v]+counts[v]+1 >= 3 for v in (0, 1)), "Unstable separating component")
    codec.require(all(counts[v] or (g[v] > 0 and g[1-v] == 0) for v in (0, 1)),
                  "Each side must be distinguished by an old mark or by carrying all positive genus")
    codimension = 1 + sum(p) + sum(b) + kappa_degree
    codec.require(codimension <= frame["order"], "Input codimension exceeds the packet order")
    return {"class_index": frame["classes"].index(beta), "codimension": codimension,
            "state_indices": [frame["surface_basis"].index(s) for s in states],
            "factor_dimensions": [3*g[v]-3+counts[v]+1 for v in (0, 1)]}


def vector(xs):
    return jet.vector([str(x) for x in xs])


def kappa_row(row):
    return " + ".join(f"Finsupp.single ({j} : ℕ+) {power}" for j, power in row) or "0"


def query_source(prefix, query, frame, sel):
    n = len(query["states"])
    size = frame["state_rank"]
    ns = prefix + ".Boundary_" + jet.sha(json.dumps(query, sort_keys=True, separators=(",", ":")).encode())[:16]
    genera, sides = query["genera"], query["sides"]
    kr = vector(kappa_row(row) for row in query["kappa"])
    held_names = "[" + ", ".join(LABELS[s] for s in query["states"]) + "]"
    witnesses = []
    for v in (0, 1):
        if v in sides:
            witnesses.append(f"  · exact Or.inl ⟨({sides.index(v)} : Marks), rfl⟩")
        else:
            witnesses.extend(["  · right", "    constructor", "    · decide +kernel",
                              "    · intro w hw", "      change Fin 2 at w",
                              "      fin_cases w <;> first | rfl | exact (hw rfl).elim"])
    target = {"left": "indices input + Finsupp.single (.flag first) 1",
              "right": "indices input + Finsupp.single (.flag second) 1", "unchanged": "indices input"}[query["output"]]
    output_flags = list(query["flag_psi"])
    if query["output"] != "unchanged":
        output_flags[("left", "right").index(query["output"])] += 1
    branch = {"left": ", first", "right": ", second", "unchanged": ""}[query["output"]]
    # This independent list witnesses which numbered flag gained a power,
    # including when the two signed coefficients are identical.
    extra = ", Finsupp.add_apply" if query["output"] != "unchanged" else ""
    signed = str(query["coefficient"])
    kdegree = sum(j * power for row in query["kappa"] for j, power in row)
    kappa_simp = []
    if any(not row for row in query["kappa"]):
        kappa_simp.append("Finsupp.sum_zero_index")
    if any(query["kappa"]):
        kappa_simp.append("Finsupp.sum_single_index")
        kappa_simp.append("Nat.mul_zero")
    if any(len(row) > 1 for row in query["kappa"]):
        kappa_simp.append("Finsupp.sum_add_index' (fun j : ℕ+ ↦ Nat.mul_zero j.val) (fun j x y ↦ Nat.mul_add j.val x y)")
    shifts = {"left": "Ne.symm shifts", "right": "shifts", "unchanged": "Finsupp.single_eq_zero"}[query["output"]]
    return "\n".join([
        f"namespace {ns}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients Matrix",
        "open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction",
        "open GiventalRefinementPacket GiventalRefinementOrbits GiventalRefinementTerms",
        "open GiventalRefinementDecoration GiventalCoincidentSplit", "noncomputable section",
        f"abbrev Marks := Fin {n}", f"def curve : X.Curve := b{sel['class_index']}",
        f"def stateIndex : Marks → Fin {size} := {vector(sel['state_indices'])}",
        f"def insertions (s : Marks) : Fin {size} → Series := Pi.single (stateIndex s) 1",
        f"def sides : Marks → Fin 2 := {vector(sides)}", f"def genera : Fin 2 → ℕ := {vector(genera)}",
        "def incidence : StableGraphCode Marks where",
        "  vertexCount := 2", "  edgeCount := 1", "  vertexCount_pos := by decide",
        "  legVertex := sides", "  endpoint := fun _ b ↦ b", "  genus := genera",
        "  connected := by", "    intro v w", "    fin_cases v <;> fin_cases w",
        "    · exact .refl", "    · exact .single ⟨0, Or.inl ⟨rfl,rfl⟩⟩",
        "    · exact .single ⟨0, Or.inr ⟨rfl,rfl⟩⟩", "    · exact .refl",
        "  stable := by decide +kernel", "",
        "def input : DecoratedStableGraph Marks where", "  graph := incidence",
        f"  legPsiPower := {vector(query['leg_psi'])}", f"  halfEdgePsiPower := fun _ ↦ {vector(query['flag_psi'])}",
        f"  kappaPower := {kr}", "",
        f"theorem request_binding : X = SurfaceTarget{nov.SURFACES[query['target']]} ∧ curve = ({vector(query['class'])} : X.Curve) ∧",
        f"    List.ofFn (fun j : Marks ↦ SmallQuantumGeneratorComparison.state X (stateIndex j)) = {held_names} ∧",
        f"    input.graph.legVertex = ({vector(sides)} : Marks → Fin 2) ∧ input.graph.genus = {vector(genera)} ∧",
        f"    input.legPsiPower = {vector(query['leg_psi'])} ∧",
        f"    (∀ b, input.halfEdgePsiPower (0 : Fin 1) b = {vector(query['flag_psi'])} b) ∧",
        f"    input.kappaPower = {kr} := by", "  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, fun _ ↦ rfl, rfl⟩",
        f"theorem genus_binding : input.graph.totalGenus = {sum(genera)} := by decide +kernel",
        f"theorem retained : curve ∈ D.bounded {frame['energy_bound']} := by rw [← X.bounded_eq]; decide +kernel",
        "abbrev first : Flag input := ((0 : Fin 1), 0)", "abbrev second : Flag input := ((0 : Fin 1), 1)",
        "theorem oneEdge (j : Fin input.graph.edgeCount) : j = first.1 := @Subsingleton.elim (Fin 1) _ j 0",
        "theorem separating : atFlag input first ≠ atFlag input (mate first) := Fin.zero_ne_one",
        "theorem anchors : Anchored input := by", "  intro v", "  change Fin 2 at v", "  fin_cases v", *witnesses,
        f"theorem supported : input.codimension ≤ {frame['order']} := by",
        f"  have kp : input.kappaCodimension = {kdegree} := by",
        f"    change (∑ v : Fin 2, (({kr} : Fin 2 → (ℕ+ →₀ ℕ)) v).sum (fun j n ↦ j.val * n)) = _",
        "    rw [Fin.sum_univ_two]",
        f"    change (({kappa_row(query['kappa'][0])} : ℕ+ →₀ ℕ).sum (fun j n ↦ j.val * n)) +",
        f"      (({kappa_row(query['kappa'][1])} : ℕ+ →₀ ℕ).sum (fun j n ↦ j.val * n)) = _",
        f"    simp only [{', '.join(kappa_simp)}]", "    all_goals decide +kernel",
        f"  have legs : input.legPsiCodimension = {sum(query['leg_psi'])} := by decide +kernel",
        f"  have flags : input.halfEdgePsiCodimension = {sum(query['flag_psi'])} := by decide +kernel",
        "  change 1 + input.kappaCodimension + input.legPsiCodimension + input.halfEdgePsiCodimension ≤ _",
        "  calc", f"    _ = {sel['codimension']} := by rw [kp, legs, flags]", "    _ ≤ _ := by decide +kernel",
        f"def requested : Symbol input →₀ ℕ := {target}",
        "theorem output_binding :",
        f"    (∀ s, requested (.leg s) = ({vector(query['leg_psi'])} : Marks → ℕ) s) ∧",
        f"    (∀ b, requested (.flag ((0 : Fin 1), b)) = ({vector(output_flags)} : Fin 2 → ℕ) b) ∧",
        f"    (∀ (v : Fin 2) (j : ℕ+), requested (.kappa v j) = ({kr} : Fin 2 → (ℕ+ →₀ ℕ)) v j) := by",
        "  classical", "  refine ⟨?_, ?_, ?_⟩", "  · intro s",
        "    change requested (.leg s) = input.legPsiPower s",
        f"    simp [requested, indices_leg{extra}]", "  · intro b",
        f"    fin_cases b <;> simp [requested, indices_flag{branch}{extra}] <;> rfl",
        "  · intro v j", "    change requested (.kappa v j) = input.kappaPower v j",
        f"    simp [requested, indices_kappa{extra}]",
        "abbrev cut := boundary input first oneEdge", "abbrev stratum := TautologicalStratum.mk input rfl",
        "abbrev output := term (bare input.graph) first requested",
        "def weight : Coefficient := frameCertified.surfaceTermWeight certified curve retained stratum insertions", "",
        "open Classical in", "def signedValue : ℚ :=",
        "  -((if indices input + Finsupp.single (.flag first) 1 = requested then 1 else 0) +",
        "    (if indices input + Finsupp.single (.flag (mate first)) 1 = requested then 1 else 0))",
        f"theorem signed_claim : signedValue = ({signed} : ℚ) := by",
        "  classical", "  have diff : (Variable.flag first : Symbol input) ≠ .flag second :=",
        "    fun e ↦ Fin.zero_ne_one (congrArg Prod.snd (Variable.flag.inj e))",
        "  have shifts : (Finsupp.single (.flag first) 1 : Symbol input →₀ ℕ) ≠ Finsupp.single (.flag second) 1 :=",
        "    fun e ↦ diff (Finsupp.single_left_injective Nat.one_ne_zero e)",
        f"  simp [signedValue, requested, show mate first = second from rfl, {shifts}]",
        f"theorem raw_coefficient : rawBasis stratum cut output = ({signed} : ℚ) :=",
        "  (rawBasis_self_coefficient input first oneEdge separating anchors requested).trans signed_claim", "",
        "/-- Contribution of this single submitted input, in its requested curve class. -/",
        "theorem weighted_contribution : (weight • extend Coefficient (rawBasis stratum cut)) output =",
        f"    weight * algebraMap ℚ Coefficient ({signed} : ℚ) :=",
        "  (frameCertified.surface_boundary_self_coordinate certified curve retained input first oneEdge",
        "    separating anchors insertions requested).trans (congrArg (fun z : ℚ ↦ weight * algebraMap ℚ Coefficient z) signed_claim)",
        *[f"#print axioms {ns}.{name}" for name in AUDITED], "end", f"end {ns}", ""]), ns


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--calibration", required=True, type=Path)
    parser.add_argument("--certificate", required=True, type=Path)
    args = parser.parse_args()
    codec.require(args.certificate.suffix == ".lean", "Certificate output must be a .lean file")
    raw_query, raw_packet, raw_calibration = (p.read_bytes() for p in (args.request, args.packet, args.calibration))
    query = jet.decode(raw_query)
    frame = jet.decode(raw_calibration)["request"]
    selected = select(query, frame)
    packet = nov.check(raw_packet, query["target"], frame["order"], frame["energy_bound"], raw_calibration)
    packet_source, prefix = nov.lean_source(packet, raw_calibration)
    specialized, ns = query_source(prefix, query, frame, selected)
    module = "GWBoundaryPacket_" + jet.sha(raw_packet)[:16]
    with tempfile.TemporaryDirectory(prefix="gw-verified-boundary-") as tmp:
        directory = Path(tmp)
        verify_stage(directory, module, packet_source, [(prefix, nov.audited_theorems(frame["order"]))], save_object=True)
        verify_stage(directory, "Query", QUERY_IMPORTS + "import " + module + "\n" + specialized, [(ns, AUDITED)])
    args.certificate.write_text(QUERY_IMPORTS + packet_source + "\n" + specialized)
    print(json.dumps({"request": query, "request_sha256": jet.sha(raw_query), "packet_sha256": jet.sha(raw_packet),
                      "calibration_sha256": jet.sha(raw_calibration), "input_codimension": selected["codimension"],
                      "factor_dimensions": selected["factor_dimensions"], "raw_coefficient": ns + ".raw_coefficient",
                      "weighted_contribution": ns + ".weighted_contribution", "request_binding": ns + ".request_binding",
                      "output_binding": ns + ".output_binding"}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        sys.exit(1)
