#!/usr/bin/env python3
"""Kernel-check a rational fixed locus, including unstable ends and bivalent vertices.

The proof retains all native covers and marks, checks path contractions and all
upstairs smoothing rows, then pushes away the appended auxiliary markings.
"""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

from check_gkm_inputs import check_report, integer, polynomial, require
from export_gkm_inputs import ADMCYCLES_VERSION, PIN, SAGE_VERSION
from gkm_genus_two_degree_zero import query_text
from gkm_packet_descendant import verify_stage
from gkm_semisimple_action import coefficient_source
from gkm_stable_locus_class import FRAME
from gkm_stable_locus_factor_lean import FACTOR_IMPORTS, factor_source
from gkm_stable_locus_strata import STRATA_IMPORTS, strata_source
import gkm_stable_locus_replay as stable
from gkm_rational_locus_class import NORMALIZATION, SCHEMA, contraction, validate_request


AUDITS = (*stable.AUDITS, "vertex_types", "paths_cover_map", "path_contractions",
          "smoothing_labels", "expanded_incidence", "unstable_factors", "stabilizedValue_eq_sum",
          "stabilizedValue_integral", "stabilizedValue_pairing")
COROLLA_AUDITS = ("corolla_stratum", "corolla_weights", "integrate_stabilizedValue")
KINDS = {"stable": ".stable", "marked_end": ".markedEnd", "unmarked_end": ".unmarkedEnd",
         "bivalent": ".bivalent", "node": ".node"}


CONTRACTIONS = """
private def oldCount := request.insertions.length
private def upstairsCount := oldCount + auxiliary.length
private def owner (h : ℕ) : ℕ :=
  let e := edges.getD (h/2) (vertices.length,vertices.length,0)
  if h%2 = 0 then e.1 else e.2.1
private def mate (h : ℕ) := if h%2 = 0 then h+1 else h-1
private def incident (v : ℕ) := (List.range (2*edges.length)).filter (fun h ↦ owner h == v)
private def marks (v : ℕ) := (vertices.getD v (vertices.length,[])).2
private def actualKind (v : ℕ) : VertexKind :=
  match (incident v).length, (marks v).length with
  | 1, 0 => .unmarkedEnd
  | 1, 1 => .markedEnd
  | 2, 0 => .bivalent
  | _, _ => .stable
private def ofKind (k : VertexKind) := (List.range vertices.length).filter (fun v ↦ actualKind v == k)
theorem vertex_types : kinds = (List.range vertices.length).map actualKind ∧
    stableVertices = ofKind .stable ∧
    (ofKind .stable).all (fun v ↦ 3 ≤ (incident v).length + (marks v).length) = true ∧
    auxiliary = (List.range (ofKind .unmarkedEnd).length).map (fun j ↦ oldCount+j+1) := by decide +kernel

private def firstVertex (p : RecordedPath) := owner (p.steps.headD (2*edges.length))
private def lastFlag (p : RecordedPath) := mate (p.steps.getLastD (2*edges.length))
private def lastVertex (p : RecordedPath) := owner (lastFlag p)
private def ordinaryPath (p : RecordedPath) := p.kind == .node
private def truePaths := paths.filter ordinaryPath
private def validPath (p : RecordedPath) : Bool :=
  !p.steps.isEmpty && (actualKind (firstVertex p) == .stable) &&
  ((p.steps.zip p.steps.tail).all fun (a,b) ↦
    (owner (mate a) == owner b) && (actualKind (owner b) == .bivalent)) &&
  match p.kind with
  | .node => actualKind (lastVertex p) == .stable && p.labels.length == 2
  | .markedEnd => actualKind (lastVertex p) == .markedEnd && p.labels == marks (lastVertex p)
  | .unmarkedEnd => actualKind (lastVertex p) == .unmarkedEnd &&
      p.labels == [oldCount + (ofKind .unmarkedEnd).idxOf (lastVertex p) + 1]
/-- Every original covered edge occurs once, including edges removed from the upper graph. -/
theorem paths_cover_map : ((paths.flatMap (·.steps)).map (· / 2)).Perm (List.range edges.length) := by
  decide +kernel
theorem path_contractions : paths.all validPath = true ∧
    nodes = truePaths.map (fun p ↦ (p.labels[0]!,p.labels[1]!)) ∧
    nodes = (List.range truePaths.length).map (fun i ↦ (upstairsCount+2*i+1,upstairsCount+2*i+2)) :=
  by decide +kernel

private def assignedFlags := paths.flatMap fun p ↦
  [(p.steps.headD (2*edges.length),p.labels[0]!)] ++
    (if ordinaryPath p then [(lastFlag p,p.labels[1]!)] else [])
theorem smoothing_labels : stableFlagLabels = (List.range (2*edges.length)).map
    (fun h ↦ (assignedFlags.lookup h).getD 0) ∧
    (List.range (2*edges.length)).all
      (fun h ↦ (stableFlagLabels[h]! != 0) == (actualKind (owner h) == .stable)) = true := by decide +kernel
private def localFlags (v : ℕ) := (incident v).map (fun h ↦ stableFlagLabels[h]!)
private def upperMarkGroups := stableVertices.map fun v ↦
  ((List.range upstairsCount).map (·+1)).filter (fun m ↦ (marks v ++ localFlags v).contains m)
private def upperEndpoints := truePaths.map fun p ↦
  (stableVertices.idxOf (firstVertex p),stableVertices.idxOf (lastVertex p))
theorem expanded_incidence : legs.length = stableVertices.length ∧
    ((stableVertices.zip legs).all fun (v,l) ↦ l.isPerm (marks v ++ localFlags v)) = true ∧
    (legs.flatten.Perm ((List.range (upstairsCount+2*nodes.length)).map (·+1))) := by decide +kernel
theorem request_incidence : request.genus + vertices.length = edges.length+1 ∧
    List.ofFn request.beta = (List.range (List.ofFn request.beta).length).map
      (fun j ↦ ((edges.zip walls).map fun (e,w) ↦ e.2.2 * w.getD j 0).sum) := by decide +kernel
"""

SUPPORT = """
private def oldPowers := request.insertions.map (·.psi)
private def localChoices (v : ℕ) : List (List (ℕ × ℕ)) :=
  let assigned := marks v
  let flags := localFlags v
  let used := (assigned.map fun j ↦ oldPowers.getD (j-1) 0).sum
  let dim := assigned.length+flags.length-3
  if used ≤ dim then (choices flags.length (dim-used)).map (flags.zip ·) else []
private def enumerated : List (List ℕ) :=
  let stableOld := stableVertices.flatMap fun v ↦ (marks v).map (fun j ↦ (j,oldPowers.getD (j-1) 0))
  if active then (combine (stableVertices.map localChoices)).map fun a ↦
    (List.range (upstairsCount+2*nodes.length)).map (fun i ↦ ((stableOld++a).lookup (i+1)).getD 0)
  else []
theorem support_complete : powers.Perm enumerated ∧ powers.Nodup ∧
    codimensions = powers.map (fun p ↦ nodes.length+p.sum) := by decide +kernel
"""

PUSH = """
private theorem targetStable : StableArity request.genus (Fin request.insertions.length) := by
  simp only [StableArity, Fintype.card_fin]
  decide +kernel
variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I)
    (Z : ∀ j (V : Type), [Fintype V] → StrataRealization C j V)

/-- Realize the expanded graph sum and forget exactly the auxiliary terminal flags. -/
def stabilizedValue : C.H request.genus (Fin request.insertions.length) :=
  StableLocusStabilization.push U targetStable auxiliary.length
    (Finsupp.linearCombination Coefficient (fun x ↦ (Z _ _).map (StrataModule.basis x)) rawClass)

theorem stabilizedValue_eq_sum :
    stabilizedValue U Z = ∑ i : Fin powers.length, assembled (rowPowers i) •
      StableLocusStabilization.push U targetStable auxiliary.length
        ((Z _ _).map (StrataModule.basis (rowStratum i))) := by
  refine (congrArg (StableLocusStabilization.push U targetStable auxiliary.length)
    (realize_rawClass (Z _ _))).trans ?_
  exact StableLocusStabilization.push_sum U targetStable auxiliary.length
    (fun i ↦ assembled (rowPowers i)) (fun i ↦ (Z _ _).map (StrataModule.basis (rowStratum i)))

/-- The fundamental integral of the genuine forgetful pushforward equals its upstairs integral. -/
theorem stabilizedValue_integral :
    I.integrate _ _ targetStable (stabilizedValue U Z) =
      I.integrate _ _ ((StableArity.equiv (ExtraMarkings.finEquiv auxiliary.length request.insertions.length)).mp
        (targetStable.extraMarkings auxiliary.length))
        (Finsupp.linearCombination Coefficient (fun x ↦ (Z _ _).map (StrataModule.basis x)) rawClass) :=
  StableLocusStabilization.integrate_push_one U targetStable auxiliary.length _

/-- Pull a test on the stabilized curve through all forgotten flags before pairing. -/
theorem stabilizedValue_pairing (a : C.H request.genus (Fin request.insertions.length)) :
    I.integrate _ _ targetStable (a * stabilizedValue U Z) =
      I.integrate _ _ ((StableArity.equiv (ExtraMarkings.finEquiv auxiliary.length request.insertions.length)).mp
        (targetStable.extraMarkings auxiliary.length))
        (StableLocusStabilization.pull targetStable auxiliary.length a *
          (show C.H request.genus (Fin (request.insertions.length + auxiliary.length)) from
            Finsupp.linearCombination Coefficient (fun x ↦ (Z _ _).map (StrataModule.basis x)) rawClass)) :=
  StableLocusStabilization.integrate_push U targetStable auxiliary.length a _
"""


def audited(packet):
    return AUDITS if packet["contraction"]["nodes"] else AUDITS + COROLLA_AUDITS


def corolla_source(request, packet):
    """For a single contracted component derive the integral from the actual labelled class."""
    aux = packet["contraction"]["auxiliary"]
    n = len(request["insertions"]) + len(aux)
    return f"""
open PointTarget
private theorem stableExpanded : StableArity 0 (Fin {n}) := by
  simp only [StableArity, Fintype.card_fin]
  decide +kernel

theorem corolla_stratum (i : Fin powers.length) :
    rowStratum i = TautologicalStratum.oneVertex 0 (Fin {n}) stableExpanded 0
      (rowGraph i).legPsiPower := by
  have h : ∀ j : Fin powers.length, (rowGraph j).isomorphic?
      (DecoratedStableGraph.oneVertex 0 (Fin {n}) stableExpanded 0
        (rowGraph j).legPsiPower) = true := by decide +kernel
  exact TautologicalStratum.mk_eq_mk_of_isomorphic?
    (stabilizedIncidence.toGraph_totalGenus incidence_valid)
    (DecoratedStableGraph.oneVertex_totalGenus 0 _ stableExpanded 0 _) (h i)

theorem corolla_weights : ∀ i : Fin powers.length,
    genusZeroPsiValue {n} (rowGraph i).legPsiPower = integralWeight (rowPowers i) := by
  decide +kernel

/-- Integrating this stabilized class recovers the submitted native integral.
The only vertex integral used is the rational cotangent formula. -/
theorem integrate_stabilizedValue (P : PsiClasses C) (G : GenusZeroPsiFormula P I)
    (hp : (Z 0 (Fin {n})).LegPsiCompatible P stableExpanded)
    (hf : (Z 0 (Fin {n})).map (StrataModule.basis (.fundamental _ _ stableExpanded)) = 1) :
    I.integrate _ _ targetStable (stabilizedValue U Z) = nativeIntegral := by
  rw [stabilizedValue_integral]
  refine (congrArg (I.integrate 0 (Fin {n}) stableExpanded)
    (realize_rawClass (Z _ _))).trans ?_
  change I.integrate 0 (Fin {n}) stableExpanded
    (∑ i : Fin powers.length, assembled (rowPowers i) •
      (Z 0 (Fin {n})).map (StrataModule.basis (rowStratum i))) = nativeIntegral
  simp only [map_sum, map_smul, ← all_coefficients, corolla_stratum,
    StableLocusStabilization.integrate_corolla stableExpanded _ P G hp hf,
    corolla_weights, smul_eq_mul]
  rw [← List.sum_ofFn, ← product_integral]
  rfl
"""


def validate(request, packet):
    raw = FRAME.read_bytes()
    frame = stable.read(raw)
    check_report(frame)
    _, target = validate_request(request, frame)
    require(set(packet) == {"schema_version", "kind", "proof_status", "normalization", "source", "sage",
            "admcycles", "exporter_sha256", "coefficient_field", "factors", "frame_sha256", "request",
            "contraction", "terms", "automorphism_denominator", "native_integral"}, "Unknown locus fields")
    require(packet["source"] == stable.read(PIN.read_bytes()) and
            packet["frame_sha256"] == hashlib.sha256(raw).hexdigest(), "Changed native pin or frame")
    exporter = Path(__file__).with_name("gkm_rational_locus_class.py")
    require(packet["exporter_sha256"] == hashlib.sha256(exporter.read_bytes()).hexdigest(),
            "Changed native exporter")
    require((packet["kind"], integer(packet["schema_version"]), packet["proof_status"], packet["normalization"],
             packet["coefficient_field"], packet["sage"], packet["admcycles"]) ==
            (SCHEMA, 1, "candidate_data", NORMALIZATION, "Frac(QQ[x,y])", SAGE_VERSION, ADMCYCLES_VERSION),
            "Unrecognized rational locus exchange")
    require(json.dumps(packet["request"], sort_keys=True) == json.dumps(request, sort_keys=True),
            "Separate request differs from the export")
    data = contraction(request)
    require(json.dumps(packet["contraction"], sort_keys=True) == json.dumps(data, sort_keys=True),
            "Expanded incidence differs from contracting the submitted paths")
    factors = packet["factors"]
    nv, ne = len(request["vertices"]), len(request["edges"])
    require(set(factors) == {"moving_edges", "tangent_normalization", "insertions", "vertex_eulers",
                             "flag_weights", "unstable_numerators"} and
            len(factors["vertex_eulers"]) == len(factors["unstable_numerators"]) == nv and
            len(factors["flag_weights"]) == 2*ne, "Incomplete native factor table")
    walls = stable.validate_native_factors(request, target, factors, packet["native_integral"])
    for value in factors["unstable_numerators"]:
        stable.fraction(value)
    require(integer(packet["automorphism_denominator"]) > 0 and isinstance(packet["terms"], list),
            "Invalid automorphism order or coefficient table")
    length = len(request["insertions"]) + len(data["auxiliary"]) + 2*len(data["nodes"])
    for row in packet["terms"]:
        require(set(row) == {"coefficient", "psi", "codimension"} and
                isinstance(row["psi"], list) and len(row["psi"]) == length and
                all(integer(p) >= 0 for p in row["psi"]) and integer(row["codimension"]) >= 0,
                "Malformed expanded cotangent profile")
        stable.fraction(row["coefficient"])
    return walls, target


def incidence_source(request, packet, walls):
    data = packet["contraction"]
    state = request["insertions"]
    actual = query_text({**request, "powers": [p for _, p in state], "labels": [s for s, _ in state]})
    rows = packet["terms"]
    text = stable.list_text
    paths = text(f'⟨{text(p["steps"])},{KINDS[p["kind"]]},{text(p["labels"])}⟩' for p in data["paths"])
    return [
        f"def request : SurfaceQuery {stable.SURFACES[request['target']]} := {actual}",
        "def vertices : List (ℕ × List ℕ) := " + text(
            f"({v['image']},{text(sorted(v['marks']))})" for v in request["vertices"]),
        "def edges : List (ℕ × ℕ × ℕ) := " + text(f"({v},{w},{d})" for v,w,d in request["edges"]),
        "def walls : List (List ℕ) := " + text(text(w) for w in walls),
        "def legs : List (List ℕ) := " + text(text(g) for g in data["legs"]),
        "def nodes : List (ℕ × ℕ) := " + text(f"({a},{b})" for a,b in data["nodes"]),
        "def powers : List (List ℕ) := " + text(text(r["psi"]) for r in rows),
        "def codimensions : List ℕ := " + text(r["codimension"] for r in rows),
        f"def aut : ℕ := {packet['automorphism_denominator']}",
        "inductive VertexKind | stable | markedEnd | unmarkedEnd | bivalent deriving BEq, DecidableEq",
        "inductive PathKind | node | markedEnd | unmarkedEnd deriving BEq, DecidableEq",
        "structure RecordedPath where\n  steps : List ℕ\n  kind : PathKind\n  labels : List ℕ",
        "def kinds : List VertexKind := " + text(KINDS[k] for k in data["vertex_types"]),
        "def stableVertices : List ℕ := " + text(data["stable_vertices"]),
        "def stableFlagLabels : List ℕ := " + text(data["stable_flag_labels"]),
        "def auxiliary : List ℕ := " + text(data["auxiliary"]),
        "def paths : List RecordedPath := " + paths]


UNSTABLE_EQUATION = """
private def unstableEquation (v : ℕ) : Coefficient × Coefficient :=
  let weight := fun j ↦ flags.getD ((incident v).getD j flags.length) 0
  match actualKind v with
  | .stable => (1,1)
  | .unmarkedEnd => (weight 0,1)
  | .markedEnd => ((-weight 0) ^ (oldPowers.getD ((marks v).headD 1 - 1) 0),1)
  | .bivalent => (1,weight 0 + weight 1)
"""


def unstable_source(request, packet, scalar):
    flags = packet["factors"]["flag_weights"]
    kinds = packet["contraction"]["vertex_types"]
    incident = [[] for _ in kinds]
    for e, (u,v,_) in enumerate(request["edges"]):
        incident[u].append(scalar(flags[2*e]))
        incident[v].append(scalar(flags[2*e+1]))
    lines = [UNSTABLE_EQUATION]
    for i, (kind, weights) in enumerate(zip(kinds, incident)):
        num, den = "1", "1"
        if kind == "unmarked_end":
            num = weights[0]
        elif kind == "marked_end":
            mark, = request["vertices"][i]["marks"]
            power = request["insertions"][mark-1][1]
            num = f"(-({weights[0]}))^{power}"
        elif kind == "bivalent":
            den = f"({weights[0]}) + ({weights[1]})"
        held = scalar(packet["factors"]["unstable_numerators"][i])
        lines += [f"private theorem unstable_{i} : unstableNumerators.getD {i} 0 * (unstableEquation {i}).2",
                  f"    = (unstableEquation {i}).1 := by",
                  f"  change ({held}) * ({den}) = ({num})", "  first | rfl | locus_arithmetic"]
    lines += ["theorem unstable_factors : ∀ i : Fin vertices.length,",
              "    unstableNumerators.getD i.val 0 * (unstableEquation i.val).2 = (unstableEquation i.val).1 := by",
              "  intro i", "  fin_cases i"] + [f"  · exact unstable_{i}" for i in range(len(kinds))]
    return lines


def generate(request, packet, digest):
    walls, target = validate(request, packet)
    data, factors, rows = (packet[k] for k in ("contraction", "factors", "terms"))
    expanded = {**packet, "legs": data["legs"], "nodes": data["nodes"]}
    prefix = "AxiomaticGW.GKM.RationalLocus_" + digest[:16]
    inputs = [factors[k] for k in ("moving_edges", "tangent_normalization", "insertions")]
    unstable = factors["unstable_numerators"]
    flag, euler = factors["flag_weights"], factors["vertex_eulers"]
    units = inputs + unstable + flag + euler
    values = units + [r["coefficient"] for r in rows] + [packet["native_integral"]]
    cert, scalar, names = coefficient_source(values, [v["numerator"] for v in units if polynomial(v["numerator"])])
    active = all(polynomial(v["numerator"]) for v in inputs+unstable)
    text = stable.list_text
    imports = ("AxiomaticGW.GKM.StableLocusStabilization", "AxiomaticGW.GKM.EquivariantCoefficients",
               "AxiomaticGW.Surfaces.Queries", *STRATA_IMPORTS, *FACTOR_IMPORTS, "Mathlib.Tactic.FinCases",
               "Mathlib.Tactic.FieldSimp", "Mathlib.Tactic.Ring", "Mathlib.Tactic.NormNum")
    if not data["nodes"]:
        imports += ("AxiomaticGW.Tautological.GraphIsomorphisms",)
    lines = [*("import " + name for name in imports), "", "noncomputable section", "open AxiomaticGW",
             "open AxiomaticGW.GKM.EquivariantCoefficients", "namespace " + prefix, "",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 16000",
             *incidence_source(request, packet, walls), f"def active := {str(active).lower()}",
             CONTRACTIONS, stable.AUTOMORPHISMS, stable.CHOICES, stable.COMBINE, SUPPORT, stable.INTEGRAL_WEIGHT,
             *cert]
    amplitude = stable.product_text(map(scalar, inputs))
    named = ", ".join(names.values())
    nonzero = ", ".join(n + "_ne" for n in names.values())
    lines += [f"def amplitude : Coefficient := {amplitude}",
              "def eulers : List Coefficient := " + text(map(scalar,euler)),
              "def flags : List Coefficient := " + text(map(scalar,flag)),
              "def unstableNumerators : List Coefficient := " + text(map(scalar,unstable)),
              "def coefficients : List Coefficient := " + text(scalar(r["coefficient"]) for r in rows),
              "theorem row_table_size : coefficients.length = powers.length := rfl",
              "def rowPowers (i : Fin powers.length) := powers[i.val]!",
              "def rowCoefficient (i : Fin powers.length) := coefficients.getD i.val 0",
              "def assembled (p : List ℕ) : Coefficient := amplitude * unstableNumerators.prod /",
              "  (aut * eulers.prod * (((flags.zip stableFlagLabels).filter (fun t ↦ t.2 != 0)).map",
              "    (fun (w,l) ↦ w^(p.getD (l-1) 0+1))).prod)",
              "theorem amplitude_support : active = true ↔ amplitude * unstableNumerators.prod ≠ 0 := by",
              f"  norm_num [active, amplitude, unstableNumerators, {nonzero}]",
              'local macro "locus_arithmetic" : tactic => `(tactic|',
              f"  ((try field_simp [{nonzero}]) <;> (try ring_nf) <;>",
              f"   (try simp only [{named}]) <;> (try field_simp) <;> ring))", "",
              *unstable_source(request, packet, scalar)]
    numer = f"({amplitude}) * ({stable.lean_list_product(list(map(scalar,unstable)))})"
    euler_product = stable.lean_list_product(list(map(scalar,euler)))
    for i, row in enumerate(rows):
        smooth = stable.lean_list_product([f"({scalar(w)})^{row['psi'][label-1]+1}"
                                           for w,label in zip(flag, data["stable_flag_labels"]) if label])
        denom = f"((({packet['automorphism_denominator']} : ℕ) : Coefficient) * ({euler_product}) * ({smooth}))"
        lines += [f"private theorem row_{i} : rowCoefficient ⟨{i},by decide⟩ =",
                  f"    assembled (rowPowers ⟨{i},by decide⟩) := by",
                  f"  change ({scalar(row['coefficient'])}) = ({numer}) / {denom}", "  locus_arithmetic"]
    lines += [*stable.all_rows_source(len(rows)), *stable.integral_source(expanded, scalar),
              factor_source(request,target,packet,scalar), stable.individual_factors(request,target,packet,scalar),
              strata_source(request, expanded, contraction=data), PUSH]
    if not data["nodes"]:
        lines.append(corolla_source(request, packet))
    lines.append("end " + prefix)
    lines += ["#print axioms " + prefix + "." + name for name in audited(packet)]
    return "\n".join(lines) + "\n", prefix


def replay(request_raw, report_raw, output=None):
    digest = hashlib.sha256(report_raw).hexdigest()
    packet = stable.read(report_raw)
    source, namespace = generate(stable.read(request_raw), packet, digest)
    names = audited(packet)
    with tempfile.TemporaryDirectory(prefix="gkm-rational-locus-") as tmp:
        verify_stage(Path(tmp), "RationalLocusReplay", source, [(namespace, names)])
    if output:
        output.write_text(source)
    return {"status": "kernel_checked", "namespace": namespace, "report_sha256": digest, "theorems": list(names)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("report", type=Path)
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    try:
        result = replay(args.request.read_bytes(), args.report.read_bytes(), args.lean_output)
    except (ValueError, TypeError, KeyError, OSError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
