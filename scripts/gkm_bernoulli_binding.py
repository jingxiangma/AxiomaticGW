"""Emit finite Lean proofs identifying literal fixed-point jets with the toric Bernoulli loop."""

from fractions import Fraction
import json
from math import comb, factorial

import check_gkm_inputs as codec
from export_gkm_certificate import polynomial_text, rational_text


def bernoulli_plus(order):
    """Mathlib's positive-B₁ sequence, computed by its finite rational recurrence."""
    values = []
    for n in range(order + 1):
        values.append(1 - sum((Fraction(comb(n, k), n - k + 1) * values[k]
                               for k in range(n)), Fraction(0)))
    return values


def monomial_text(coefficients, degree, clear=False, keep_powers=False):
    """Homogeneous polynomial in inverse weights or its Euler-cleared numerator."""
    terms = []
    for i, q in sorted(coefficients.items()):
        if not q:
            continue
        factors = [f"({rational_text(q)})"] if keep_powers or q != 1 else []
        for symbol, exponent in (("u", i), ("v", degree - i)):
            exponent = degree - exponent if clear else exponent
            base = symbol if clear else symbol + "⁻¹"
            if keep_powers:
                factors.append(f"{base} ^ {exponent}")
            elif exponent:
                factors.append(f"{base} ^ {exponent}" if exponent > 1 else base)
        terms.append(" * ".join(factors) or "1")
    return " + ".join(terms) or "0"


def taylor_source(order):
    """Certify each logarithm and its convolution powers before combining the factorial terms."""
    bs = bernoulli_plus(order + 1)
    lines = ['local macro "native_polynomial " simplify:tactic : tactic => `(tactic| ($simplify <;> ring))',
             "section", "open ClassicalBernoulliLoop", "variable {K : Type*} [Field K] [CharZero K] (u v : K)", ""]
    for n, b in enumerate(bs):
        previous = ", ".join(f"nativeB{k}" for k in range(n))
        previous = ", " + previous if previous else ""
        lines += [f"private theorem nativeB{n} : bernoulli' {n} = {rational_text(b)} := by",
                  f"  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose{previous}]", ""]
    logs = []
    for n in range(order + 1):
        log = -bs[n + 1] / (n * (n + 1)) if n % 2 else Fraction(0)
        logs.append(log)
        expr = monomial_text({0: log, n: log}, n)
        if n % 2 == 0:
            lines.append("omit [CharZero K] in")
        lines += [f"private theorem nativeLog{n} : logWeight u v {n} = {expr} := by"]
        if n % 2:
            lines += [f"  rw [logWeight, if_pos (by decide), bernoulli]",
                      f"  native_polynomial norm_num [nativeB{n+1}]", ""]
        else:
            lines += ["  rw [logWeight, if_neg (by decide)]", ""]
        pairs = ", ".join(f"({k}, {n-k})" for k in range(n+1))
        lines += [f"private theorem nativePairs{n} : Finset.HasAntidiagonal.antidiagonal ({n} : ℕ) =",
                  f"    {{{pairs}}} := by decide +kernel", ""]
    powers = []
    for k in range(order + 1):
        row = []
        for n in range(order + 1):
            polynomial = {}
            if k == 0 and n == 0:
                polynomial[0] = Fraction(1)
            elif k:
                for j in range(1, n + 1, 2):
                    for index, value in powers[k-1][n-j].items():
                        for i in (index, index+j):
                            polynomial[i] = polynomial.get(i, Fraction(0)) + value * logs[j]
            row.append(polynomial)
            name = f"nativePower{k}_{n}"
            if k == 0 or n == 0:
                lines.append("omit [CharZero K] in")
            lines += [f"private theorem {name} : powerWeight u v {k} {n} =",
                      f"    {monomial_text(polynomial, n)} := by"]
            if k == 0:
                lines += ["  norm_num [powerWeight]", ""]
            else:
                simp = [f"nativePower{k-1}_{d}" for d in range(n+1)] + [f"nativeLog{d}" for d in range(n+1)]
                lines += [f"  rw [powerWeight, nativePairs{n}]",
                          "  native_polynomial norm_num [Finset.sum_insert, " + ", ".join(simp) + "]", ""]
        powers.append(row)
    for n in range(order + 1):
        polynomial = {}
        for k in range(n+1):
            for index, value in powers[k][n].items():
                polynomial[index] = polynomial.get(index, Fraction(0)) + value / factorial(k)
        simp = ", ".join(f"nativePower{k}_{n}" for k in range(n+1))
        lines += [f"private theorem nativeTaylor{n} : taylor u v {n} =",
                  f"    {monomial_text(polynomial, n, keep_powers=True)} := by",
                  f"  native_polynomial norm_num [taylor, Finset.sum_range_succ, Nat.factorial, {simp}]", ""]
        if n:
            lines += [f"private def nativeNumerator{n} {{K : Type*}} [Field K] (u v : K) : K :=",
                      "    " + monomial_text(polynomial, n, clear=True, keep_powers=True), "",
                      f"private theorem nativeCleared{n} (hu : u ≠ 0) (hv : v ≠ 0) :",
                      f"    taylor u v {n} * (u * v) ^ {n} = nativeNumerator{n} u v := by",
                      f"  rw [nativeTaylor{n}]; unfold nativeNumerator{n}"]
            term_count = sum(bool(c) for c in polynomial.values())
            rules = ["add_mul"] if term_count > 1 else []
            if not term_count:
                rules.append("zero_mul")
            for i, c in sorted(polynomial.items()):
                if not c:
                    continue
                scalar = rational_text(c)
                lines += [f"  have term{i} : (({scalar} : K) * u⁻¹ ^ {i} * v⁻¹ ^ {n-i}) * (u*v)^{n} =",
                          f"      ({scalar} : K) * u ^ {n-i} * v ^ {i} :=",
                          f"    clear_inverse_monomial u v _ hu hv {i} {n-i}"]
                rules.append(f"term{i}")
            lines += ["  simp only [" + ", ".join(rules) + "]", ""]
    return lines + ["end", ""]


def character_text(weight, first, second):
    a, b = weight
    return f"((({a} : ℤ) : K) * {first} + (({b} : ℤ) : K) * {second})"


def diagonal_source(report, surface, denominators, k):
    """Match literal fractions by polynomial identities on free variables before substitution."""
    size = len(report["points"])
    if not k:
        return [f"private theorem nativeDiagonal0 (i : Fin {size}) :",
                f"    R 0 i i = PowerSeries.coeff 0 (ClassicalBernoulliLoop.entry {surface} i) := by",
                "  rw [← ClassicalBernoulliLoop.taylor_eq, nativeTaylor0]",
                "  fin_cases i <;> jet_arithmetic", ""]
    lines, cases = [], []
    origin = report["calibration_source"]
    for i in range(size):
        datum = report["r_matrix"][k][i][i]
        weights = [origin["tangent_characters"][i][j] for j in origin["fan_to_native"][i]]
        U, V = [character_text(w, "X", "Y") for w in weights]
        numerator = " ".join(polynomial_text(datum["numerator"]).split())
        denominator = " ".join(polynomial_text(datum["denominator"]).split())
        A = numerator.replace("x", "X").replace("y", "Y")
        B = denominator.replace("x", "X").replace("y", "Y")
        euler = codec.character(weights[0]) * codec.character(weights[1])
        power = codec.RationalFunction.constant(1)
        for _ in range(k):
            power = power * euler
        name = f"nativeRow{k}_{i}"
        P = f"nativeNumerator{k} {U} {V}"
        q = f"({U} * {V})^{k}"
        lines += [f"private theorem {name} {{K : Type*}} [Field K] [CharZero K] (X Y : K) :",
                  f"    ({A}) * {q} = {P} * ({B}) := by"]
        if codec.RationalFunction(codec.polynomial(datum["denominator"])) == power:
            lines += [f"  have hd : ({B}) = {q} := by native_polynomial norm_num",
                      f"  have hn : ({A}) = {P} := by native_polynomial norm_num [nativeNumerator{k}]",
                      "  rw [hn, hd]", ""]
        else:
            lines += [f"  native_polynomial norm_num [nativeNumerator{k}]", ""]
        den_name = denominators.get(json.dumps(datum["denominator"], separators=(",", ":")))
        den = den_name or "1"
        hb = den_name + "_ne" if den_name else "one_ne_zero"
        u = f"(EllipticClassicalDiagonal.tangent {surface} {i} 0)"
        v = f"(EllipticClassicalDiagonal.tangent {surface} {i} 1)"
        cases += [f"  · calc _ = ({numerator}) / {den} := by " + ("rfl" if den_name else "rw [div_one] <;> rfl"),
                  f"         _ = _ := ClassicalBernoulliLoop.entry_eq_of_cross_mul {surface} {i} {k} _ {den}",
                  f"           (nativeNumerator{k} {u} {v}) {hb}",
                  f"           (nativeCleared{k} {u} {v} (EllipticClassicalDiagonal.tangent_ne_zero {surface} {i} 0)",
                  f"             (EllipticClassicalDiagonal.tangent_ne_zero {surface} {i} 1))",
                  f"           ({name} x y)"]
    lines += [f"private theorem nativeDiagonal{k} (i : Fin {size}) :",
              f"    R {k} i i = PowerSeries.coeff {k} (ClassicalBernoulliLoop.entry {surface} i) := by",
              "  fin_cases i", *cases, ""]
    return lines


def translation_steps(report, denominators):
    """Compare literal signed fractions without ever reducing a large rational in the torus field."""
    order, size = report["order"], len(report["points"])
    lines = []
    for k in range(1, order + 1):
        direct = k % 2 == 1
        sign = "" if direct else "-"
        cases = []
        for i in range(size):
            rv = report["r_matrix"][k][i][i]
            tv = report["translation"][k + 1][i]
            if direct and tv == rv:
                cases.append("  · rfl")
                continue
            nums = [" ".join(polynomial_text(v["numerator"]).split()) for v in (tv, rv)]
            dens = [" ".join(polynomial_text(v["denominator"]).split()) for v in (tv, rv)]
            A, B = (x.replace("x", "X").replace("y", "Y") for x in nums)
            L, M = (x.replace("x", "X").replace("y", "Y") for x in dens)
            ident = f"nativeTranslationRow{k}_{i}"
            lines += [f"private theorem {ident} {{K : Type*}} [Field K] [CharZero K] (X Y : K) :",
                      f"    ({A}) * ({M}) = {sign}({B}) * ({L}) := by"]
            if L == M:
                lines += [f"  have h : ({A} : K) = {sign}({B}) := by native_polynomial norm_num", "  rw [h]", ""]
            else:
                lines += ["  native_polynomial norm_num", ""]
            names = [denominators.get(json.dumps(v["denominator"], separators=(",", ":"))) for v in (tv, rv)]
            l, m = (v or "1" for v in names)
            hl, hm = (v + "_ne" if v else "one_ne_zero" for v in names)
            first_step = "rfl" if names[0] else "(div_one _).symm"
            last_step = "rfl" if direct else "neg_div _ _"
            if not names[1]:
                last_step = "div_one _"
            cases += [f"  · calc _ = ({nums[0]}) / {l} := {first_step}",
                      f"         _ = {sign}({nums[1]}) / {m} := (div_eq_div_iff {hl} {hm}).2 ({ident} x y)",
                      f"         _ = {sign}R {k} {i} {i} := {last_step}"]
        lines += [f"private theorem nativeShift{k} (i : Fin {size}) : T {k+1} i = {sign}R {k} i i := by",
                  "  fin_cases i", *cases, ""]
    lines += [f"private theorem nativeTStep (k : Fin {order+1}) (i : Fin {size}) :",
              "    T (k.val + 1) i = (if k.val = 0 then 1 else 0) - (-1 : Coefficient)^k.val * R k i i := by",
              "  fin_cases k", "  · fin_cases i <;> jet_arithmetic"]
    for k in range(1, order + 1):
        sign = "" if k % 2 else "-"
        lines += [f"  · have parity (z : Coefficient) : {sign}z = (if ({k} : ℕ) = 0 then 1 else 0) -",
                  f"        (-1 : Coefficient)^{k} * z := by norm_num",
                  f"    exact (nativeShift{k} i).trans (parity (R {k} i i))"]
    return lines + [""]


def bernoulli_binding_source(report, surface, denominators):
    """Generate all R and T coefficient identifications for this native packet."""
    order = report["order"]
    size = len(report["points"])
    off_diagonal = [entry for matrix in report["r_matrix"] for i, row in enumerate(matrix)
                    for j, entry in enumerate(row) if i != j]
    literal_zeros = all(not codec.polynomial(v["numerator"])
                        and v["denominator"] == [[[0, 0], [1, 1]]] for v in off_diagonal)
    off_diagonal_proof = "first | exact (h rfl).elim | rfl"
    if not literal_zeros:
        off_diagonal_proof += " | jet_arithmetic"
    lines = taylor_source(order)
    for k in range(order + 1):
        lines += diagonal_source(report, surface, denominators, k)
    lines += ["/-- Each literal coefficient equals the specified toric loop through the requested order. -/",
              f"theorem classical_matrix (k : Fin {order+1}) : R k =",
              f"    GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix {surface}) k := by",
              "  funext i j", "  by_cases h : i = j", "  · subst j",
              "    simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply_eq]",
              "    fin_cases k"]
    lines += [f"    · exact nativeDiagonal{k} i" for k in range(order+1)]
    split = "fin_cases k <;>" if order else "fin_cases k;"
    lines += ["  · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix,",
              "      Matrix.diagonal_apply_ne _ h, map_zero]",
              f"    {split} fin_cases i <;> fin_cases j <;> {off_diagonal_proof}", "",
              *translation_steps(report, denominators),
              "/-- The literal flat-unit column is the shifted parameter reversal of the complete toric loop. -/",
              f"theorem classical_translation (k : Fin {order+2}) : T k =",
              f"    GiventalJet.vectorCoeff (ClassicalBernoulliLoop.translation {surface}) k := by",
              "  refine Fin.cases ?_ (fun n ↦ ?_) k",
              "  · funext i",
              f"    change T 0 i = PowerSeries.coeff 0 (ClassicalBernoulliLoop.translation {surface} i)",
              "    rw [ClassicalBernoulliLoop.translation, PowerSeries.coeff_zero_X_mul]",
              "    fin_cases i <;> jet_arithmetic",
              "  · funext i",
              f"    have hr : R n i i = PowerSeries.coeff n (ClassicalBernoulliLoop.entry {surface} i) := by",
              "      simpa only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, Matrix.diagonal_apply_eq]",
              "        using congrFun (congrFun (classical_matrix n) i) i",
              f"    change T (n.val + 1) i = PowerSeries.coeff (n.val + 1) (ClassicalBernoulliLoop.translation {surface} i)",
              "    rw [ClassicalBernoulliLoop.translation_coeff_succ, nativeTStep n i, hr]", ""]
    return lines
