#!/usr/bin/env python3
"""Compare the raw one-marked F1 genus-two columns at 2E in Sage/admcycles.

This is an exploration tool. Both calculations use the held degree-zero
projectors. Only the graph action uses positive-degree calibration entries.
Converting the elliptic Hodge twists to their classical graph expansions
is a geometric step for the Lean proof, especially on Mbar_{1,3}.
"""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import factorial, prod
import os
from pathlib import Path
import tempfile

from export_admcycles_hodge_certificate import dependencies, require
from export_gkm_hodge_cubic import automorphisms, verify_graph_frame
import gkm_hirzebruch_marked_binding as binding
import gkm_hirzebruch_two_cubic as cubic


CALIBRATION_SHA = "c2766a9e157da07b29e2b71c0191b244ba591bd7cf1ff2750d07768efa5636a1"
ARCHIVE_SHA = "27af1fd0bed2742fd5fbdb6a017b51101cecb7f871b9b29863be3f5fa302c634"
COLORS = range(4)


def inputs():
    raw = (cubic.DIRECTORY / "gkm-hirzebruch-two-cubic.json").read_bytes()
    archive = binding.marked.ARCHIVE.read_bytes()
    require(sha256(raw).hexdigest() == CALIBRATION_SHA, "Calibration bytes changed")
    require(sha256(archive).hexdigest() == ARCHIVE_SHA, "Marked archive bytes changed")
    request = cubic.check_native(raw)["request"]
    loci = binding.marked.validate(archive, request=request)
    rows = json.loads(raw)["rows"]
    ray = [row for row in rows if row["class"][1] == 0]
    require([r["class"] for r in ray] == [[0, 0], [1, 0], [2, 0]], "Wrong exceptional ray")
    return ray, loci


def raw_graphs():
    """Reconstruct each full-stable column in the native admcycles order."""
    from admcycles import TautologicalRing, admcycles
    from sage.all import QQ, identity_matrix

    admcycles.set_online_lookup(False)
    admcycles.set_online_lookup_default(False)
    require(all(not f.go_online for f in (admcycles.generating_indices, admcycles.genstobasis,
                                           admcycles.FZ_conjecture_holds)), "Online lookup active")
    shared, source = dependencies()
    ring = TautologicalRing(2, 1, moduli="st", base_ring=QQ)
    for degree, size in enumerate((1, 4, 17, 49)):
        graphs = []
        for column in identity_matrix(QQ, size).rows():
            element = ring.from_vector(column, degree)
            parts, _ = source.encode_class(element, degree, QQ, shared.rational)
            terms = parts[degree]["terms"]
            require(element.vector(degree) == column and len(terms) == 1
                    and terms[0]["coefficient"] == [1, 1], "Nonunit column")
            graphs.append(terms[0]["graph"])
        verify_graph_frame(graphs, degree)
        yield degree, graphs


def components(graph, removed):
    """Return the connected component of each vertex after cutting the given edges."""
    parts = [{v} for v in range(len(graph["genus"]))]
    for e, (i, j) in enumerate(graph["endpoints"]):
        if e not in removed:
            merged = parts[i] | parts[j]
            for v in merged:
                parts[v] = merged
    return parts


def remove_factors(graph, factors):
    """Distribute a product of global kappa and external psi factors over a graph.

    None means psi at the leg. A pair (d, vertices) means the sum of kappa_d
    over those components. Repeated removals retain the ordered multiplicity.
    """
    if not factors:
        yield graph
        return
    first, *rest = factors
    if first is None:
        power, = graph["leg_psi"]
        if power:
            yield from remove_factors(dict(graph, leg_psi=[power-1]), rest)
        return
    degree, vertices = first
    for v in vertices:
        if graph["kappa"][v][degree-1]:
            new = [row[:] for row in graph["kappa"]]
            new[v][degree-1] -= 1
            yield from remove_factors(dict(graph, kappa=new), rest)


def calculators(ray, archive, *, omit_middle=False):
    """Work in QQ(x,y)[q]/q^3, where q records the entire exceptional class."""
    from sage.all import PolynomialRing, QQ
    field = PolynomialRing(QQ, "x,y").fraction_field()
    x, y = field.gens()
    q = PolynomialRing(field, "q").gen()

    def rational(entry):
        def polynomial(key):
            return sum(QQ(n)/m * x**i * y**j for (i, j), (n, m) in entry[key])
        return field(polynomial("numerator")) / polynomial("denominator")

    @lru_cache(None)
    def get(*keys):
        def lookup(row):
            for key in keys:
                row = row[key]
            return rational(row)
        return sum(q**d * lookup(row) for d, row in enumerate(ray) if not (omit_middle and d == 1))

    metric = [get("metric", i) for i in COLORS]
    inverse = [get("inverse_metric", i) for i in COLORS]

    @lru_cache(None)
    def translation(i, powers):
        # Logarithm from ordered forgotten markings through total degree three.
        a, b, c = (get("translation", n, i) for n in (2, 3, 4))
        factors = (a, b+a*a/2, c+a*b+a**3/3)
        return prod(w**n / factorial(n) for w, n in zip(factors, powers)).truncate(3)

    @lru_cache(None)
    def adjoint(n, i, j):
        return ((-1)**n * inverse[i] * get("r_matrix", n, j, i) * metric[j]).truncate(3)

    @lru_cache(None)
    def insertion(n, i, j):
        return sum(adjoint(n, i, k) * get("surface_to_projector", k, j) for k in COLORS).truncate(3)

    @lru_cache(None)
    def edge(p, r, i, j):
        # Divide the two-leg numerator by the sum of the cotangent variables.
        total = sum((-1)**a * get("r_matrix", p+1+a, k, i) * metric[k]
                    * get("r_matrix", r-a, k, j) for a in range(r+1) for k in COLORS)
        return ((-1)**(p+r) * inverse[i] * inverse[j] * total).truncate(3)

    def packet(graph):
        """Extract q^2 after coloring the entire graph, including the moving insertion."""
        vertices = range(len(graph["genus"]))
        mark, = graph["leg_vertices"]
        sums = [field.zero() for _ in COLORS]
        for colors in product(COLORS, repeat=len(vertices)):
            z = q.parent().one()
            for (v, w), (a, b) in zip(graph["endpoints"], graph["half_psi"]):
                z = (z * edge(a, b, colors[v], colors[w])).truncate(3)
            if not z:
                continue
            for v, i in enumerate(colors):
                z = (z * metric[i] * inverse[i]**graph["genus"][v]
                     * translation(i, tuple(graph["kappa"][v]))).truncate(3)
            for j in COLORS:
                sums[j] += (z * insertion(graph["leg_psi"][0], colors[mark], j))[2]
        return [a / automorphisms(graph) for a in sums]

    def external(i, n, weight):
        # At a cut, the classical inverse leg multiplies a smoothing pole.
        return sum(adjoint(n-k, i, i)[0] * weight**(-k) for k in range(n+1))

    def classical(graph, colors, cut=(), omit=None, mark_weight=None, ends=()):
        """Weight after cutting, using only degree-zero calibration entries."""
        mark, = graph["leg_vertices"]
        power, = graph["leg_psi"]
        z = field.one()
        if omit is None:
            i = colors[mark]
            z *= adjoint(power, i, i)[0] if mark_weight is None else external(i, power, mark_weight)
        for v, i in enumerate(colors):
            if v != omit:
                z *= (metric[i][0] * inverse[i][0]**graph["genus"][v]
                      * translation(i, tuple(graph["kappa"][v]))[0])
        for e, ((v, w), (a, b)) in enumerate(zip(graph["endpoints"], graph["half_psi"])):
            if e not in cut:
                z *= edge(a, b, colors[v], colors[w])[0]
        for e, side, weight in ends:
            i = colors[graph["endpoints"][e][side]]
            z *= external(i, graph["half_psi"][e][side], weight)
        return z

    def trees(graph, p, w):
        """Slots 0 to 6. In particular kappa_0 is 3 on the marked genus-two space."""
        vertices = range(len(graph["genus"]))
        colors = [p] * len(vertices)

        def monomial(power, *indices):
            factors = [None] * power + [(k, vertices) for k in indices if k]
            return 3**indices.count(0) * sum(classical(h, colors) for h in remove_factors(graph, factors))

        sums = [field.zero()] * 7
        for n in range(4):
            psi, kappa = monomial(n), monomial(0, n)
            center = sum(monomial(0, j, n-j) for j in range(n+1)) + (n+3)*kappa
            leaf = sum(monomial(j, n-j) for j in range(n+1)) + psi
            row = [(2/w)**(n+1)*kappa, (2/w)**n*psi, kappa/w**(n+1), psi/w**n,
                   psi/w**n, center/w**(n+2), leaf/w**(n+1)]
            sums = [v+d for v, d in zip(sums, row)]
        return [a / inverse[p][0] for a in sums]

    def fixed(graph, p, opposite, w):
        """Count ordered cuts in the marked graph before dividing by its automorphisms."""
        sums = trees(graph, p, w) + [field.zero()] * 8
        mark, = graph["leg_vertices"]
        vertices = range(len(graph["genus"]))
        for e, ends in enumerate(graph["endpoints"]):
            parts = components(graph, {e})
            for b, (v, t) in enumerate((ends, ends[::-1])):
                if parts[v] == parts[t]:
                    sums[13] += classical(graph, [p]*len(vertices), [e], ends=[(e, b, w), (e, 1-b, w)])
                    continue
                if mark not in parts[v]:
                    continue

                def split(term, i, j, left, right, leg=None):
                    colors = [i if k in parts[v] else j for k in vertices]
                    return classical(term, colors, [e], mark_weight=leg,
                                     ends=[(e, b, left), (e, 1-b, right)])

                sums[7] += split(graph, p, opposite, w/2, -w/2)
                # The section plus kappa_0 gives 2 or 3 on the contracted side.
                sums[8] += 2/(-w) * split(graph, p, opposite, w, -w)
                sums[9] += 3/(-w) * split(graph, opposite, p, -w, w)
                for d in (1, 2):
                    for term in remove_factors(graph, [(d, parts[t])]):
                        sums[8] += (-w)**(-1-d) * split(term, p, opposite, w, -w)
                    for term in remove_factors(graph, [(d, parts[v])]):
                        sums[9] += (-w)**(-1-d) * split(term, opposite, p, -w, w)
                sums[10] += split(graph, opposite, p, -w, w, -w)
                sums[12] += split(graph, opposite, opposite, -w, -w)

        # A surviving trivalent center has two choices for the first incident edge.
        hits = [(e, b) for e, edge_ends in enumerate(graph["endpoints"])
                for b, v in enumerate(edge_ends) if v == mark]
        if graph["genus"][mark] == 0 and len(hits) == 2 and hits[0][0] != hits[1][0]:
            cut = [e for e, _ in hits]
            parts = components(graph, cut)
            i, j = [graph["endpoints"][e][1-b] for e, b in hits]
            color, z, slot = (p, w, 14) if parts[i] == parts[j] else (opposite, -w, 11)
            sums[slot] += 2 * classical(graph, [color]*len(vertices), cut, omit=mark,
                                        ends=[(e, 1-b, z) for e, b in hits])
        return sums

    factors = {}
    for r, slot, row in binding.marked.ordered_rows(archive):
        a = rational(row["edge_contribution"]) * rational(row["tangent_normalization"])
        for terms in row["vertex_terms"]:
            a *= rational(binding._constant(terms)["coefficient"])
        factors[r, slot] = [a * rational(z) / row["automorphism_denominator"] for z in row["insertions"]]

    def fan(graph, *, halve_loop=False):
        sums = [field.zero()] * 4
        for r, p, opposite, w in ((True, 3, 1, y-x), (False, 1, 3, x-y)):
            for slot, z in enumerate(fixed(graph, p, opposite, w)):
                if halve_loop and slot == 13:
                    z /= 2
                sums = [a+z*b for a, b in zip(sums, factors[r, slot])]
        return [a / automorphisms(graph) for a in sums]

    return packet, fan


def check():
    from importlib.metadata import version as installed
    from sage.version import version
    require(version == "10.9" and installed("admcycles") == "1.4", "Review Sage/admcycles versions")
    ray, archive = inputs()
    packet, fan = calculators(ray, archive)
    no_middle, _ = calculators(ray, archive, omit_middle=True)
    results = []
    for degree, graphs in raw_graphs():
        middle_changes = 0
        loop_changes = 0
        for index, graph in enumerate(graphs):
            expected = packet(graph)
            actual = fan(graph)
            for j in COLORS:
                require(actual[j] == expected[j], f"Mismatch in degree {degree}, column {index}, state {j}")
            # Negative controls affect only one side of the comparison.
            middle_changes += sum(a != b for a, b in zip(expected, no_middle(graph)))
            if degree:
                loop_changes += sum(a != b for a, b in zip(actual, fan(graph, halve_loop=True)))
        require(middle_changes > 0, "Missing E+E went undetected")
        require(degree == 0 or loop_changes > 0, "Extra parallel-loop symmetry went undetected")
        results.append(dict(codimension=degree, columns=len(graphs), matched=4*len(graphs),
                            changed_without_E_plus_E=middle_changes, changed_with_extra_half=loop_changes))
    return dict(target="X1", genus=2, markings=1, curve=[2, 0], calibration_sha256=CALIBRATION_SHA,
                archive_sha256=ARCHIVE_SHA, status="exploration", kernel_checked=False, results=results)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="gkm-marked-columns-") as temporary:
        for key in ("DOT_SAGE", "ADMCYCLES_CACHE_DIR", "MPLCONFIGDIR", "XDG_CACHE_HOME"):
            location = Path(temporary) / key
            location.mkdir()
            os.environ[key] = str(location)
        (Path(os.environ["DOT_SAGE"]) / "admcycles").mkdir()
        print(json.dumps(check(), indent=2, sort_keys=True))
