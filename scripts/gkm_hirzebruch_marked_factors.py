"""Exact restricted products in the marked 2E cubic proof.

The Python calculation proposes short right-hand sides for Lean. Each proof
starts from the imported moving packet and checks the coefficient of an
entire vertex, signed leg or ordered edge at 0, E or 2E. No Sage data or
fixed-locus weights enter the proposals.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, lcm

from check_gkm_inputs import RationalFunction as RF
from gkm_blowup_primitive_binding import factor_proofs
from gkm_hirzebruch_two_cubic_binding import SERIES_COEFFICIENTS
from gkm_novikov_action import jet, packet
from gkm_plane_primitive_calibration import quotient, reduced


CURVES = ("(0 : X.Curve)", "![1, 0]", "![2, 0]")
WALL = (1, 3)
LABELS = (0, 2)
VERTICES = ((0, 0, 0, 0), (0, 1, 0, 0),
            (1, 0, 0, 0), (1, 1, 0, 0), (1, 2, 0, 0), (1, 0, 1, 0),
            (2, 0, 0, 0), (2, 1, 0, 0), (2, 2, 0, 0), (2, 0, 1, 0),
            (2, 0, 0, 1), (2, 1, 1, 0), (2, 3, 0, 0))
FLAGS = ((0, 0), (0, 1), (1, 0), (0, 2), (2, 0), (1, 1))


def mul(*factors):
    """Convolve on the exceptional ray, including both positive factors."""
    acc = (RF.constant(1), RF.constant(0), RF.constant(0))
    for f in factors:
        acc = tuple(reduced(sum(acc[k] * f[n-k] for k in range(n+1))) for n in range(3))
    return acc


def add(*terms):
    return tuple(reduced(sum(cs)) for cs in zip(*terms))


def scale(c, f):
    return tuple(reduced(c * z) for z in f)


def display(z):
    """Write a reduced rational function with the three tangent characters factored."""
    if not z.numerator:
        return "0"
    multiplier = lcm(*(c.denominator for c in z.numerator.values()))
    den = z.denominator
    parts = []
    for factor, name in (({(1, 0): 1}, "x"), ({(0, 1): 1}, "y"),
                         ({(1, 0): 1, (0, 1): -1}, "(x-y)")):
        n = 0
        while (q := quotient(den, factor)) is not None:
            den = q
            n += 1
        if n:
            parts.append(name if n == 1 else name + "^" + str(n))
    if den != {(0, 0): 1}:
        raise ValueError("Non-character denominator after reduction")
    if multiplier != 1:
        parts.insert(0, str(multiplier))
    num = []
    for (i, j), c in sorted(z.numerator.items(), reverse=True):
        xs = [str(int(multiplier*c))]
        if i:
            xs.append("x" if i == 1 else f"x^{i}")
        if j:
            xs.append("y" if j == 1 else f"y^{j}")
        num.append("*".join(xs))
    top = "(" + " + ".join(num).replace("+ -", "- ") + ")"
    return top + " / (" + " * ".join(parts) + ")" if parts else top


def factors(rows):
    """Enumerate the decorated factors used by the 49 ordered monomials."""
    @lru_cache(None)
    def get(*keys):
        def entry(row):
            for key in keys:
                row = row[key]
            return RF.from_json(row)
        return tuple(entry(row) for row in rows)

    colors = range(4)
    g = [get("metric", i) for i in colors]
    h = [get("inverse_metric", i) for i in colors]

    def r(n, i, j):
        return get("r_matrix", n, i, j)

    for i in WALL:
        a, b, c = (get("translation", n, i) for n in (2, 3, 4))
        u = add(b, scale(Fraction(1, 2), mul(a, a)))
        v = add(c, mul(a, b), scale(Fraction(1, 3), mul(a, a, a)))
        for genus, m, n, p in VERTICES:
            val = mul(g[i], *([h[i]]*genus + [a]*m + [u]*n + [v]*p))
            expr = f"HirzebruchTwoMarkedJetCubic.vertex norm inverseNorm T {i} {genus} {m} {n} {p}"
            yield f"v{i}{genus}{m}{n}{p}", expr, scale(Fraction(1, factorial(m)), val)

    for p, i, j in product(range(4), WALL, LABELS):
        # The adjoint still sums over the original four fixed points.
        terms = (mul(h[i], r(p, k, i), g[k], get("surface_to_projector", k, j)) for k in colors)
        expr = f"HirzebruchTwoMarkedJetCubic.leg norm inverseNorm R (fun r ↦ P r {j}) {p} {i}"
        yield f"l{p}{i}{j}", expr, scale((-1)**p, add(*terms))

    for (p, q), i, j in product(FLAGS, WALL, WALL):
        if (p, q) == (2, 0) and i != j:
            continue  # Only the self-loop in column 26 uses this orientation.
        terms = (scale((-1)**(p+q+a), mul(h[i], h[j], r(p+1+a, k, i), g[k], r(q-a, k, j)))
                 for a in range(q+1) for k in colors)
        expr = f"GiventalMetricEdge.edge norm inverseNorm R {p} {q} {i} {j}"
        yield f"e{p}{q}{i}{j}", expr, add(*terms)


def leaves(row):
    for i in range(4):
        yield f"norm {i}", row["metric"][i]
        for j in LABELS:
            yield f"P {i} {j}", row["surface_to_projector"][i][j]
        for p, j in product(range(4), WALL):
            yield f"R {p} {i} {j}", row["r_matrix"][p][i][j]
    for i in WALL:
        yield f"inverseNorm {i}", row["inverse_metric"][i]
        for p in (2, 3, 4):
            yield f"T {p} {i}", row["translation"][p][i]


def lookups(rows, report, held):
    entries = [(f"{expr} {b}", z) for b, row in zip(CURVES, rows) for expr, z in leaves(row)]
    defs, scalar, _ = jet.coefficient_source([z for _, z in entries], [])
    header = "\n".join(line for line in defs if line.startswith("private def "))
    proofs, simps = factor_proofs(header, report, held)
    lines = [header, *proofs]
    for idx, (expr, z) in enumerate(entries):
        lines.append(f"private theorem lookup{idx} : {expr} = {scalar(z)} := rfl")
        simps.append(f"lookup{idx}")
    return "\n".join(lines), ", ".join(simps)


MACRO = """private theorem zero_series_coeff (b : X.Curve) : (0 : Series) b = 0 := rfl

private theorem three_coeff (b : X.Curve) : (3 : Series) b = if b = 0 then 3 else 0 := by
  have h : (3 : Series) = 2 + 1 := by norm_num
  rw [h, HirzebruchTwoWindow.TwoMarked.add_coeff, two_coeff, GiventalNovikovJet.coeff_one]
  split <;> norm_num

private theorem reciprocal_coeff (n : ℕ) (b : X.Curve) :
    (HirzebruchTwoMarkedJetCubic.reciprocal n) b =
      if b = 0 then (n : Coefficient)⁻¹ else 0 := by
  unfold HirzebruchTwoMarkedJetCubic.reciprocal
  by_cases hb : b = 0
  · subst b
    rw [if_pos rfl, NovikovSeries.coeff_C_zero, map_inv₀, map_natCast]
  · rw [if_neg hb]
    exact NovikovSeries.coeff_C_ne D hb _

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

local macro "factor_arithmetic" : tactic => `(tactic|
  (simp +decide only [HirzebruchTwoMarkedJetCubic.vertex, HirzebruchTwoMarkedJetCubic.leg,
      HirzebruchTwoMarkedJetCubic.shift, GiventalMetricEdge.edge, GiventalMetricEdge.numerator,
      Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_four, Nat.reduceAdd,
      Nat.reduceSub, ↓reduceIte, false_and, true_and, pow_zero, pow_one, pow_two, pow_three,
      one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, zero_mul, mul_zero,
      neg_mul, mul_neg, neg_neg, neg_zero, zero_series_coeff, reciprocal_coeff, two_coeff, three_coeff,
      GiventalNovikovJet.coeff_one, HirzebruchTwoWindow.TwoMarked.mul_double,
      HirzebruchTwoWindow.TwoMarked.mul_first, HirzebruchTwoWindow.TwoMarked.mul_constant,
      HirzebruchTwoWindow.TwoMarked.add_coeff, HirzebruchTwoWindow.TwoMarked.sub_coeff, neg_coeff]
   all_goals
     try simp +decide only [LOOKUPS, mul_zero, zero_mul, zero_div, zero_add, add_zero,
       one_mul, mul_one, neg_zero, Nat.cast_ofNat]
   all_goals
     (try rw [← neg_sub x y]) <;>
       (try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero,
         neg_x_add_y_ne_zero, neg_y_add_x_ne_zero]) <;> ring1))

"""


def factor_stages(raw, packet_ns):
    """Bind each coefficient to the imported jet namespace by definitional equality."""
    held = jet.decode(raw)
    report = packet("X1", 3, 2, raw)
    rows = [row for row in report["rows"] if row["class"][1] == 0]
    if [row["class"] for row in rows] != [[0, 0], [1, 0], [2, 0]]:
        raise ValueError("Expected the ordered exceptional ray 0, E, 2E")
    declarations, rules = lookups(rows, report, held)
    table = list(factors(rows))
    for label, group in (("Vertices", "v"), ("Legs", "l"), ("Edges", "e")):
        owner = packet_ns + "." + label
        lines = ["import HirzebruchCubic", "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedCubicSupport",
                 "", f"namespace {owner}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients",
                 f"open {packet_ns} (X D Series norm inverseNorm P R T)", "noncomputable section",
                 declarations, SERIES_COEFFICIENTS, MACRO.replace("LOOKUPS", rules)]
        audits = []
        for name, expr, vals in table:
            if not name.startswith(group):
                continue
            for n, (b, val) in enumerate(zip(CURVES, vals)):
                audits.append(f"{name}_{n}")
                lines += [f"theorem {name}_{n} : {expr} {b} = {display(val)} := by", "  factor_arithmetic", ""]
        lines += [f"#print axioms {owner}.{name}" for name in audits]
        lines += ["end", f"end {owner}", ""]
        yield "Hirzebruch" + label, "\n".join(lines), [(owner, tuple(audits))]



COLUMN_PROOF = """import HirzebruchVertices
import HirzebruchLegs
import HirzebruchEdges

namespace PACKET.Columns
open EquivariantCoefficients
open HirzebruchTwoWindow.TwoMarked (mul_first mul_double mul_constant)
open HirzebruchTwoMarkedCubicSupport (restrictedEntry)
open HirzebruchTwoMarkedCubicWeights (weights)
open HirzebruchTwoMarkedContraction (colorSum)
open HirzebruchTwoMarkedCubicContraction (count monomial)
open HirzebruchTwoMarkedJetCubic (product)
open GenusTwoClassicalCubicRows (profiles)
open Vertices Legs Edges
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

private def read2 (s : Series) : EquivariantCoefficients.Coefficient := s ![2, 0]

private theorem expand_entry (j : Fin 4) (d : Fin 49) :
    restrictedEntry P norm inverseNorm R T j d =
      colorSum (count d) (fun i l k : Fin 2 ↦
        read2 (product norm inverseNorm R T (fun r ↦ P r j)
          (![1, 3] i) (![1, 3] l) (![1, 3] k) d)) /
        ((profiles d).symmetry : EquivariantCoefficients.Coefficient) := rfl

-- Expose the index so that only the requested graph product is expanded.
private theorem mk_index (j : Fin 4) (i k l : Fin 4) (d : Fin 49) :
    product norm inverseNorm R T (fun r ↦ P r j) i k l d =
      monomial (HirzebruchTwoMarkedJetCubic.vertex norm inverseNorm T)
        (HirzebruchTwoMarkedJetCubic.leg norm inverseNorm R (fun r ↦ P r j))
        (GiventalMetricEdge.edge norm inverseNorm R) i k l ⟨d.val, d.isLt⟩ := rfl


local macro "column_arithmetic" : tactic => `(tactic|
  (rw [expand_entry]
   dsimp only [count, profiles, Matrix.cons_val, Fin.reduceFinMk]
   simp +decide only [colorSum, ↓reduceIte, Fin.sum_univ_two, Matrix.cons_val, Fin.reduceFinMk,
     Nat.cast_one, Nat.cast_ofNat, div_one]
   simp only [mk_index, Fin.val_zero, Fin.val_one, Fin.coe_ofNat_eq_mod, Nat.reduceMod, monomial,
     Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
   simp +decide only [GiventalNovikovJet.coeff_one, ↓reduceIte, read2, mul_double, mul_first, mul_constant, FACTORS, zero_mul, mul_zero, add_zero,
     zero_add, one_mul, mul_one]))

local macro "finish_column" : tactic => `(tactic|
  (simp +decide only [Pi.single_apply, Matrix.cons_val, Fin.reduceFinMk,
     ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, mul_one, one_mul]
   field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero]
   ring1))
"""


def column_stage(packet_ns, stages):
    """Prove all ordered sums on the two surviving basis elements."""
    owner = packet_ns + ".Columns"
    rules = [name for _, _, audits in stages for _, names in audits for name in names]
    lines = [COLUMN_PROOF.replace("PACKET", packet_ns).replace("FACTORS", ", ".join(rules))]
    for j, d in product(LABELS, range(49)):
        # Traverse the weight vector before plugging in the flat coordinates.
        # Expanding all 49 numerators here makes kernel reduction extremely slow.
        index = f"(0 : Fin {49-d})" + ".succ" * d
        select = (f"show ({d} : Fin 49) = {index} by rfl,\n    " if d else "")
        select += "Matrix.cons_val_succ, " * d + "Matrix.cons_val_zero"
        lines += [f"private theorem column_{j}_{d} : restrictedEntry P norm inverseNorm R T {j} {d} =",
                  f"    weights (Pi.single {j} 1) {d} := by", "  column_arithmetic",
                  "  rw [weights]", f"  rw [{select}]", "  finish_column", ""]
    for j in LABELS:
        lines += [f"theorem columns_{j} (d : Fin 49) : restrictedEntry P norm inverseNorm R T {j} d =",
                  f"    weights (Pi.single {j} 1) d := by", "  fin_cases d"]
        lines.extend(f"  · exact column_{j}_{d}" for d in range(49))
        lines.append("")
    lines += ["theorem restricted_entries (i : Fin 2) (d : Fin 49) :",
              "    restrictedEntry P norm inverseNorm R T (![0, 2] i) d =",
              "      weights (Pi.single (![0, 2] i) 1) d := by",
              "  fin_cases i", "  · exact columns_0 d", "  · exact columns_2 d", ""]
    names = ("columns_0", "columns_2", "restricted_entries")
    lines.extend(f"#print axioms {owner}.{name}" for name in names)
    lines += [f"end {owner}", ""]
    return "HirzebruchColumns", "\n".join(lines), [(owner, names)]
