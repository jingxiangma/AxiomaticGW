"""Bind a labelled fixed-locus amplitude to the pinned toric multiple-cover and state tables."""

from gkm_stable_locus_factors import normal_weight, wall_factors

FACTOR_IMPORTS = (
    "AxiomaticGW.GKM.SurfaceEdgeProduct",
    "AxiomaticGW.GKM.Fixtures.SurfaceEdgeReplay",
    "AxiomaticGW.GKM.Fixtures.ExceptionalMarkedGraphSupport",
)
FACTOR_AUDITS = ("toric_incidence", "moving_edges_canonical", "moving_edges", "tangent_normalization",
                 "ordered_insertions", "amplitude_eq_toric")
FRAMES = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}


def literal(xs):
    return "[" + ", ".join(xs) + "]"


def fin(n):
    text = "0"
    for _ in range(n):
        text = f"(Fin.succ {text})"
    return text


def factor_source(request, target, packet, scalar):
    frame = FRAMES[request["target"]]
    n, r = len(target["basis"]), len(target["edges"])
    tables = f"CurveReplay.{frame}.tables"
    surface = f"SurfaceFrames.{frame}.request"
    arcs = request["edges"]
    vertices = request["vertices"]
    covers = wall_factors(request, target)
    orientations = []
    for (i, degree, _), (v, _, _) in zip(covers, arcs):
        backwards = vertices[v]["image"] != target["edges"][i]["source"]
        orientations.append(f"(({i}, ⟨{degree}, by decide⟩), {str(backwards).lower()})")
    points = {m: v["image"] for v in vertices for m in v["marks"]}
    valences = [sum((v == i) + (w == i) for v, w, _ in arcs) for i in range(len(vertices))]
    fac = packet["factors"]
    moving, tangent, states = (scalar(fac[k]) for k in ("moving_edges", "tangent_normalization", "insertions"))
    lines = ["open SurfaceLocalizationEdge CurveConventionCertificate",
             f"def orientedCovers : List ((Fin {r} × ℕ+) × Bool) := " + literal(orientations),
             f"def fixedValences : List (Fin {n} × ℕ) := " +
             literal(f"({fin(v['image'])}, {k})" for v, k in zip(vertices, valences)),
             f"def markImages : List (Fin {n}) := " + literal(fin(points[j+1]) for j in range(len(points))),
             f"def orderedColumns : List (Fin {n}) := " + literal(fin(target["basis"].index(a)) for a, _ in request["insertions"]),
             "theorem toric_incidence :",
             "    (edges.map fun (v,w,d) ↦ ((vertices.getD v (" + str(n) + ", [])).1,",
             "      (vertices.getD w (" + str(n) + ", [])).1, d)) =",
             "      orientedCovers.map (fun ((j,d), rev) ↦",
             f"        let edge := {tables}.edges j",
             "        if rev then (edge.target.val, edge.source.val, d.val)",
             "        else (edge.source.val, edge.target.val, d.val)) ∧",
             "    fixedValences.map (fun (p,k) ↦ (p.val,k)) = vertices.mapIdx (fun i v ↦ (v.1,",
             "      ((edges.filter fun e ↦ e.1 == i).length + (edges.filter fun e ↦ e.2.1 == i).length))) ∧",
             "    markImages.length = request.insertions.length ∧",
             "    orderedColumns = request.insertions.map (fun a ↦ ExceptionalMarkedGraphSupport.stateIndex a.label) ∧",
             "    (markImages.mapIdx fun i p ↦ (i+1,p.val)).Perm",
             "      (vertices.flatMap fun v ↦ v.2.map fun j ↦ (j,v.1)) := by decide +kernel",
             f"def toricTangent : Coefficient := (fixedValences.map fun (p,k) ↦ {surface}.euler p ^ k).prod",
             "def toricInsertions : Coefficient :=",
             "  ((markImages.zip orderedColumns).map fun (p,a) ↦",
             f"    {surface}.restrictions p a).prod"]

    def vector(w):
        return "![" + ", ".join(str(a) for a in w) + "]"

    adjacent = {frozenset((w["source"], w["target"])): w for w in target["edges"]}
    unique = list(dict.fromkeys((i, degree) for i, degree, _ in covers))
    for i, d in unique:
        wall = target["edges"][i]
        (_, _, degree), = wall["normal_bundles"]
        w, norm = vector(wall["weight"]), vector(normal_weight(wall, adjacent))
        u = f"(character {w} / (({d} : ℕ) : Coefficient))"
        k = degree * d
        normal_num = "1" if k >= 0 else f"(∏ j : Fin {-k-1}, (character {norm} + (j.val + 1 : Coefficient) * {u}))"
        normal_den = "1" if k < 0 else f"(∏ j : Fin {k+1}, (character {norm} - (j.val : Coefficient) * {u}))"
        lines += [f"private theorem cover_{i}_{d} : wallFraction {tables} ({i}, ⟨{d}, by decide⟩) =",
                  f"    ((-1 : Coefficient)^{d} * {normal_num},",
                  f"     ((Nat.factorial {d} : Coefficient)^2 * {u}^(2*{d})) * {normal_den}) := by",
                  f"  let edge := {tables}.edges {i}",
                  f"  have hw : edge.weight = {w} := by decide +kernel",
                  f"  have hn : edgeWeight {tables} edge.source edge.normalSource = {norm} := by decide +kernel",
                  f"  have ha : edge.normalDegree = {degree} := by decide +kernel",
                  f"  change coverFraction ⟨{d}, by decide⟩ (character edge.weight)",
                  f"    (character (edgeWeight {tables} edge.source edge.normalSource)) edge.normalDegree = _",
                  "  rw [hw, hn, ha]", "  rfl"]
    # Both conditional factors and the order of the cover list come directly from the table.
    projection = {"X0": ".1", "X1": ".2.1", "X2": ".2.2"}[request["target"]]
    lines += ["theorem moving_edges_canonical :",
              f"    movingProduct {tables} (orientedCovers.map Prod.fst) = some ({moving}) := by",
              "  apply movingProduct_of_cross",
              f"  · exact fun z _ ↦ (SurfaceEdgeReplay.all_cover_degrees z.2){projection} z.1",
              "  · simp only [orientedCovers, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil" +
              "".join(f", cover_{i}_{d}" for i, d in unique) + "]",
              "    first | (norm_num [character, Fin.prod_univ_succ, Nat.factorial]; done)",
              "          | (norm_num [character, Fin.prod_univ_succ, Nat.factorial]; locus_arithmetic)",
              "theorem moving_edges :",
              f"    (orientedCovers.mapM (orientedEdge {tables})).map List.prod = some ({moving}) := by",
              "  rw [oriented_product, moving_edges_canonical]",
              f"theorem tangent_normalization : toricTangent = ({tangent}) := by",
              f"  simp only [toricTangent, fixedValences, {surface},",
              "    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.cons_val_succ,",
              "    Matrix.cons_val_zero]",
              "  first | rfl | locus_arithmetic",
              f"theorem ordered_insertions : toricInsertions = ({states}) := by"]
    if points:
        lines += [f"  simp only [toricInsertions, orderedColumns, markImages, {surface},",
                  "    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, List.prod_cons,",
                  "    List.prod_nil, Matrix.of_apply, Matrix.cons_val_succ, Matrix.cons_val_zero]",
                  "  first | rfl | locus_arithmetic"]
    else:
        lines += ["  change (1 : Coefficient) = _", "  locus_arithmetic"]
    lines += ["theorem amplitude_eq_toric :",
              f"    ((orientedCovers.mapM (orientedEdge {tables})).map List.prod).map",
              "      (fun m ↦ m * toricTangent * toricInsertions) = some amplitude := by",
              "  rw [moving_edges, tangent_normalization, ordered_insertions]",
              "  rfl"]
    return "\n".join(lines)
