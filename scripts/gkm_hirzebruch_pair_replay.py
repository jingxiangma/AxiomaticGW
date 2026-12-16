"""Offline replay of the unpruned two-marked elliptic source at twice E."""
from fractions import Fraction
import re

from check_gkm_inputs import integer
from gw_query import LABELS, validate as validate_surface_query
from gkm_hirzebruch_degrees import DEGREE_AUDITS, degree_module, oriented
import gkm_hirzebruch_pair_validation as validation
import gkm_hirzebruch_two_binding as proof
import gkm_semisimple_action as jet
from gkm_hirzebruch_elliptic_replay import _finish, _incidence, main, replay_stages
from gkm_stable_locus_factor_lean import literal


CALIBRATION = """
open HirzebruchTwoWindow

private theorem pair_zero : (0 : X.Curve) = b0 := rfl
private theorem pair_ex : (![1, 0] : X.Curve) = b1 := rfl
private theorem pair_double : (![2, 0] : X.Curve) = b3 := rfl

theorem double_columns : DoubleColumns P := by
  intro i j
  rw [pair_double]
  fin_cases i <;> fin_cases j <;> native_arith

theorem double_off : DoubleOffDiagonal R := by
  intro i k h
  rw [pair_double]
  fin_cases i <;> fin_cases k <;> first | exact (h rfl).elim | native_arith

theorem pair_wall : TwoMarked.WallTest R := by
  constructor
  · intro i j h h₁ h₂
    rw [Matrix.map_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change R 1 i j b0 = 0 ∧ R 1 i j b1 = 0 ∧ R 1 i j b3 = 0
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact (h₁ rfl).elim
      | exact (h₂ rfl).elim
      | exact ⟨rfl,rfl,rfl⟩
  · intro i j h h₁ h₂
    rw [Matrix.map_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change R 2 i j b0 = 0 ∧ R 2 i j b1 = 0 ∧ R 2 i j b3 = 0
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact (h₁ rfl).elim
      | exact (h₂ rfl).elim
      | exact ⟨rfl,rfl,rfl⟩
  · change TwoMarked.obstruction (R 1) (R 2) 0 = 0 ∧
      TwoMarked.obstruction (R 1) (R 2) ![1, 0] = 0 ∧
      TwoMarked.obstruction (R 1) (R 2) ![2, 0] = 0
    simp only [TwoMarked.obstruction, TwoMarked.add_coeff, TwoMarked.sub_coeff,
      ↓TwoMarked.mul_two, ↓TwoMarked.mul_twelve, TwoMarked.mul_double, TwoMarked.mul_first,
      TwoMarked.mul_constant]
    simp only [pair_zero, pair_ex, pair_double]
    exact ⟨by native_arith, by native_arith, by native_arith⟩

theorem pair_psi_zero (j l : Fin 4) : pairDivisor P R j l = 0 := by
  simp only [pairDivisor, triple, pair_zero, pair_ex, pair_double]
  fin_cases j <;> fin_cases l <;> native_arith"""
COLUMNS = ("double_columns", "double_off", "pair_wall", "pair_psi_zero")


def calibration_source(raw):
    source, ns = proof.certificate_source(raw)
    ending = f"end\nend {ns}\n"
    if not source.endswith(ending):
        raise ValueError("Missing the Novikov certificate namespace")
    extra = "\n".join(f"#print axioms {ns}.{theorem}" for theorem in COLUMNS)
    names = (*proof.exchange.audited_theorems(2), *proof.AUDITS, *COLUMNS)
    imports = """import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTrace
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTraceWeights
"""
    return imports + source.removesuffix(ending) + "\n" + CALIBRATION + f"\n{extra}\n" + ending, ns, names


ROW_AUDITS = ("incidence_binding", "complete", "distinct_rows", "total_zero", "insertions",
              "raw_terms", "normalized")


def archive_source(archive, packet, request, ns):
    rows = [row for _, _, row in validation.ordered_rows(packet)]
    inputs = [v for row in rows for state in row["insertions"] for v in state]
    inputs.extend(term["coefficient"] for row in rows for term in row["terms"])
    inputs.extend(v for row in packet["native_integral"] for v in row)
    header, scalar, _ = jet.coefficient_source(inputs, [])
    proofs, factors = proof.factor_proofs("\n".join(header), {"request": request}, inputs)

    def terms(row):
        return literal(f"({v['hodge']}, {v['flags']}, {scalar(v['coefficient'])})" for v in row["terms"])

    def matrix(entries):
        return jet.vector([jet.vector(list(map(scalar, vector))) for vector in entries])

    owner = ns + ".Pair_" + jet.sha(archive)[:16]
    tables, orders, checks = [], [], []
    for k, row in enumerate(rows):
        r, i = ("false" if k < 20 else "true"), k % 20
        tables.append(f"private def row{k} : List (ℕ × List (List ℕ) × Coefficient) := {terms(row)}")
        order = literal(f"({v['hodge']}, {v['flags']})" for v in row["terms"])
        orders.append(f"private theorem orders{k} : TwoMarked.orders {r} {i} = {order} := by decide +kernel")
        simps = ", ".join(f for f in factors if f"({f.removesuffix('_characters')})" in tables[-1])
        checks.extend([
            f"private theorem checked{k} : row{k} = TwoMarked.expansion {r} "
            f"(wallWeight {r}) (transverse {r}) {i} := by",
            f"  simp +decide [row{k}, TwoMarked.expansion, orders{k}, TwoMarked.sign, "
            f"TwoMarked.moving, TwoMarked.denominator, wallWeight, transverse, {simps}]",
            "  clear_smoothing",
        ])
    source = "\n".join(["import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRaw",
        "import Mathlib.Tactic.FinCases", "import Mathlib.Tactic.FieldSimp", "import Mathlib.Tactic.Ring",
        f"namespace {owner}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients HirzebruchTwoWindow",
        "noncomputable section", "set_option maxHeartbeats 0", *header, *proofs, "",
        f'def archiveSHA256 : String := "{jet.sha(archive)}"',
        "def rows : List SingleCoverInventory.Incidence := " + literal(map(_incidence, rows)),
        "theorem incidence_binding : rows = TwoMarked.enumerate := by decide +kernel",
        "theorem complete : TwoMarked.Complete rows := TwoMarked.covers (by rw [incidence_binding])",
        "theorem distinct_rows : rows.Nodup := incidence_binding.symm ▸ TwoMarked.distinct", "",
        oriented("ins", "Fin 2 → Fin 4 → Coefficient", [matrix(row["insertions"]) for row in rows]),
        "def total : Fin 4 → Fin 4 → Coefficient := " + matrix(packet["native_integral"]),
        "theorem total_zero (j l : Fin 4) : total j l = 0 := by fin_cases j <;> fin_cases l <;> rfl",
        "theorem insertions (r : Bool) (i : Fin 20) (j : Fin 4) :",
        "    let e := TwoMarked.images (if r then 3 else 1) (if r then 1 else 3) i",
        "    ins r i 0 j = SurfaceFrames.OneBlowup.request.restrictions e.1 j ∧",
        "    ins r i 1 j = SurfaceFrames.OneBlowup.request.restrictions e.2 j := by",
        "  cases r <;> fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩", "",
        'local macro "clear_smoothing" : tactic => `(tactic|',
        "  (split_ands <;> field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring))",
        *tables, *orders, *checks, "",
        oriented("terms", "List (ℕ × List (List ℕ) × Coefficient)", [f"row{k}" for k in range(40)]),
        "theorem raw_terms (r : Bool) (i : Fin 20) :",
        "    terms r i = TwoMarked.expansion r (wallWeight r) (transverse r) i := by",
        "  cases r <;> fin_cases i",
        *(f"  · exact checked{k}" for k in range(40)), "",
        "theorem normalized (r : Bool) (i : Fin 20) :",
        "    TwoMarked.leading terms r i * TwoMarked.denominator (wallWeight r) i =",
        "      TwoMarked.moving (wallWeight r) (transverse r) i := TwoMarked.leading_eq terms raw_terms r i",
        ""])
    return _finish(source, owner, ROW_AUDITS), owner, ROW_AUDITS


def _weights(row):
    factors = []
    for term in row["terms"]:
        n = 24
        for vertex, flags in zip(row["vertices"], term["flags"]):
            g = vertex["genus"]
            if g or flags:
                n *= validation._moment(g, len(vertex["marks"]) + len(flags),
                                        g * term["hodge"], flags)
        if int(n) != n:
            raise ValueError("Unexpected nonintegral multiplicity after scaling by 24")
        factors.append(str(int(n)))
    return literal(factors)


def degree_source(packet, request, owner):
    """Bind every ordered matrix, its vertex degrees and graph multiplicity in Lean."""
    rows = [row for _, _, row in validation.ordered_rows(packet)]
    source, ns = degree_module(rows, request, owner, _weights, pair=True)
    return _finish(source, ns, DEGREE_AUDITS), ns, DEGREE_AUDITS


CLASS_AUDITS = ("graph_leading", "graph_terms", "term_degree", "locus_degree", "raw_class", "raw_descendants",
                "unique_support", "tail_support", "tail_matrix", "extends_measured",
                "tail_laws", "tail_limit", "submitted_class", "submitted_primary",
                "all_class", "all_integrals", "all_query", "two_exceptional_psi",
                "graph_tips", "source_transfer", "source_class", "source_integrals", "source_query",
                "imported_class", "imported_integrals", "source_import", "imported_query")

BRIDGE = """
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients HirzebruchTwoWindow
open _root_.AxiomaticGW.GKM.EquivariantCalibrationReplay (accepted request)
open _root_.AxiomaticGW.GKM.EllipticPairStabilization (stable)
noncomputable section

/-- Recompute the Hodge and flag coefficients of the entire ordered list. -/
theorem graph_terms (r : Bool) (i : Fin 20) :
    terms r i = (TwoMarked.orders r i).map fun p ↦
      (p.1, p.2, graphCoefficient r (TwoMarked.incidence r i) p.1 p.2.flatten.sum
        (oppositeParity r (TwoMarked.incidence r i) p.2)) :=
  (raw_terms r i).trans (TwoMarked.expansion_graph r i)

/-- Read the first coefficient from the graph, without integrating or using a primary value. -/
theorem graph_leading (r : Bool) (i : Fin 20) :
    TwoMarked.leading terms r i = graphConstant r (TwoMarked.incidence r i) := by
  rw [TwoMarked.constant_eq]
  have hw : (wallWeight r : Coefficient) ≠ 0 := Units.ne_zero _
  refine (eq_div_iff ?_).mpr (normalized r i)
  fin_cases i <;> simp +decide [TwoMarked.denominator, hw]

/-- Coverage and uniqueness on the actual submitted incidence list. -/
theorem unique_support {v e : ℕ} (B : FixedGraphSupport CurveReplay.OneBlowup.tables v e)
    (hb : B.degree = b3) (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v) (marks : Fin 2 → Fin v) :
    ∃! r, r ∈ rows ∧ TwoMarked.Represents B g marks r :=
  TwoMarked.covers_unique (by rw [incidence_binding]) B hb g hg marks

/-- The labelled two-point supports used by the attachment operators. -/
theorem tail_support {v e : ℕ} (B : FixedGraphSupport CurveReplay.OneBlowup.tables v e)
    (hb : B.degree = b3) (g : Fin v → ℕ) (hg : (∑ i, g i) + e + 1 = v) (marks : Fin 2 → Fin v) :
    g = 0 ∧ ∃! r, r ∈ TwoPoint.enumerate ∧ TwoPoint.Represents B marks r :=
  TwoPoint.covers_of_genus_zero (List.Perm.refl _) B hb g hg marks

/-- Assemble the two-point matrix from rational vertex and edge factors,
with no use of numerical descendants as input. -/
theorem tail_matrix (seed : ↥GenusTwoVertexHodgeReduction.seeds → ℚ) (n : ℕ) :
    TwoPoint.pairedNative? seed n = some (doubleFixed n) :=
  TwoPoint.pairedNative_eq seed n

/-- A single calibration extending all measured orders. -/
theorem extends_measured (k : ℕ) (hk : k ≤ 3) (b : X.Curve) :
    allCalibration k b = calibration k b :=
  allCalibration_eq k hk b

/-- Verify the anticanonical equations on the extended calibration itself. -/
theorem tail_laws : TailEquations allCalibration := tail_equations

/-- Ordinary limits on the full positive support at every attaching order. -/
theorem tail_limit (k : ℕ) (hk : 0 < k) (b : X.Curve) (hb : b ∈ D.bounded 2)
    (hn : b ≠ 0) (i j : Fin 4) :
    Specializes (allCalibration k b (Pi.single j 1) i)
      (SurfaceDescendant.reconstructedCalibrationMatrix X k b
        (SmallQuantumGeneratorComparison.state X i) (SmallQuantumGeneratorComparison.state X j)) :=
  allCalibration_specializes k hk b hb hn i j

variable {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)

/-- Identify the exact archived row and remove only its moving powers. -/
theorem graph_tips (r : Bool) (i : Fin 20) (d : Fin 2 → ℕ) :
    ∃ row, rows[(if r then 20 else 0) + i.val]? = some row ∧
      TwoMarked.powerRow G.forget G.sep G.irr G.psi terms r i d =
        (TwoMarked.tipFactor r (wallWeight r) row 0 ^ d 0 *
          TwoMarked.tipFactor r (wallWeight r) row 1 ^ d 1) •
        TwoMarked.powerRow G.forget G.sep G.irr G.psi terms r i (TwoMarked.retained r row d) := by
  refine ⟨TwoMarked.incidence r i, ?_, TwoMarked.powerRow_tips G.forget G.sep G.irr G.psi terms r i d⟩
  rw [incidence_binding]
  cases r <;> fin_cases i <;> rfl

include L in
/-- Integrate a single archived decoration on its actual labelled source. -/
theorem term_degree (r : Bool) (i : Fin 20) (h : ℕ) (flags : List (List ℕ)) (c : Coefficient)
    (hp : (h, flags, c) ∈ terms r i) :
    G.integration.integrate 1 _ stable (TwoMarked.pushTerm G.forget G.sep G.irr G.psi i
        (TwoMarked.activePowers r i h flags)) * 24 = (TwoMarked.numerator r i h flags : Coefficient) := by
  rw [raw_terms, TwoMarked.expansion] at hp
  obtain ⟨⟨d, e⟩, he, eq⟩ := List.mem_map.mp hp
  cases eq
  exact TwoMarked.integrate_pushTerm L r i (h, flags) he

include L in
/-- The integral agrees with the native entry before summing the forty supports. -/
theorem locus_degree (r : Bool) (i : Fin 20) (j l : Fin 4) :
    G.integration.integrate 1 _ stable ((ins r i 0 j * ins r i 1 l) •
      TwoMarked.pushRow G.forget G.sep G.irr G.psi terms r i) = Degrees.recorded r i j l := by
  rw [map_smul, smul_eq_mul, TwoMarked.integrate_pushRow L terms raw_terms,
    Degrees.matrix_entries, TwoMarked.scalarTerm]

include L ops detect

/-- Actual source tensor, before taking degree. -/
theorem submitted_class (x y : Fin 4 → Coefficient) :
    frameCertified.flatTensor certified b3 double_mem 1 Z ![x, y] =
      TwoMarked.fromRows G.forget G.sep G.irr G.psi (TwoMarked.leading terms) ins x y ∧
    frameCertified.flatTensor certified b3 double_mem 1 Z ![x, y] =
      (x 2 * y 2) • (1 : C.H 1 (Fin 2)) := by
  have h := TwoMarked.primary_rows frameCertified certified (native_generator 0) G L ops detect
    double_columns double_off pair_wall pair_psi_zero (TwoMarked.leading terms) ins normalized
    insertions x y
  exact ⟨h, h.trans (TwoMarked.fromRows_eq G L detect _ _ normalized insertions x y)⟩

/-- Agreement with the sum of all ordered geometric monomials. -/
theorem raw_class (x y : Fin 4 → Coefficient) :
    frameCertified.flatTensor certified b3 double_mem 1 Z ![x, y] =
      TwoMarked.pushClass G.forget G.sep G.irr G.psi terms ins x y :=
  (submitted_class G L ops detect x y).1.trans
    (TwoMarked.pushClass_eq L terms raw_terms ins x y).symm

omit detect in
/-- Check the actual archived integral and the independent reconstruction. -/
theorem submitted_primary (j l : Fin 4) :
    let z := G.integration.integrate 1 _ stable (frameCertified.flatTensor certified b3
      double_mem 1 Z ![Pi.single j 1, Pi.single l 1])
    z = total j l ∧
    z = (∑ i, TwoMarked.scalarTerm terms ins false i j l) +
      (∑ i, TwoMarked.scalarTerm terms ins true i j l) ∧ Specializes z 0 ∧
      SurfaceGenusOne.queryValue? (TwoMarked.primaryQuery j l) = some 0 := by
  have h := TwoMarked.packet_integral frameCertified certified G L ops pair_wall
    ![Pi.single j 1, Pi.single l 1]
  have eq := h.trans (total_zero j l).symm
  exact ⟨eq, eq.trans (Degrees.from_expansion j l).symm, TwoMarked.primary_specializes j l h⟩

variable (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)

include hL in
/-- Both labelled powers can exceed the order of the input jet. -/
theorem all_class (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.packetTransfer frameCertified certified Z G.psi (by decide) a b x y =
      TwoMarked.localizedClass G (TwoMarked.leading terms) ins H allCalibration a b x y :=
  TwoMarked.descendant_rows frameCertified certified (native_generator 0) G L ops detect
    double_columns double_off pair_wall pair_psi_zero (TwoMarked.leading terms) ins normalized
    insertions H hL allCalibration tail_laws (extends_measured 1 (by decide) _)
    (extends_measured 1 (by decide) _) a b x y

include hL in
/-- Transfer the class computed from the full raw expansion at any two powers. -/
theorem raw_descendants (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.packetTransfer frameCertified certified Z G.psi (by decide) a b x y =
      TwoMarked.transferFromPrimary G H allCalibration
        (TwoMarked.pushClass G.forget G.sep G.irr G.psi terms ins) a b x y := by
  have e : TwoMarked.pushClass G.forget G.sep G.irr G.psi terms ins =
      TwoMarked.fromRows G.forget G.sep G.irr G.psi (TwoMarked.leading terms) ins :=
    funext fun u ↦ funext fun v ↦ TwoMarked.pushClass_eq L terms raw_terms ins u v
  rw [e]
  exact all_class G L ops detect H hL a b x y

include hL in
theorem all_integrals (a b : ℕ) (x y : Fin 4 → Coefficient) :
    stableDescendant stable Z G.psi G.integration allCalibration (by decide)
      b3 double_mem ![a, b] ![x, y] =
    G.integration.integrate 1 _ stable
      (TwoMarked.localizedClass G (TwoMarked.leading terms) ins H allCalibration a b x y) := by
  rw [← all_class G L ops detect H hL, TwoMarked.integrate_packetTransfer]
  rfl

include hL in
/-- The packet has the independent ordinary limit at both original powers. -/
theorem all_query (a b : ℕ) (j l : Fin 4) :
    ∃ c : ℚ, Specializes (stableDescendant stable Z G.psi G.integration allCalibration
      (by decide) b3 double_mem ![a, b] ![Pi.single j 1, Pi.single l 1]) c ∧
      SurfaceGenusOne.queryValue? (⟨1, b3,
        [⟨SmallQuantumGeneratorComparison.state X j, a⟩,
         ⟨SmallQuantumGeneratorComparison.state X l, b⟩]⟩ : SurfaceQuery X) = some c :=
  TwoMarked.pair_result frameCertified certified Z G.psi G.integration (by decide)
    (TwoMarked.zero_specializes frameCertified certified (native_generator 0) G L H hL ops detect)
    (TwoMarked.first_moments frameCertified certified (native_generator 0) G L H hL ops detect)
    (TwoMarked.double_moments frameCertified certified (native_generator 0) G L ops detect
      double_columns double_off pair_wall pair_psi_zero) a b j l

omit ops detect in
include hL in
/-- Raise the two marked powers on the original sources before stabilizing.
This step does not require top-degree detection. -/
theorem source_transfer (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins x y ![a, b] =
      TwoMarked.transferFromPrimary G H allCalibration
        (TwoMarked.pushClass G.forget G.sep G.irr G.psi terms ins) a b x y :=
  TwoMarked.source_transfer G L terms ins raw_terms insertions x y H hL a b

include hL in
/-- Compare the calibrated packet to the archived sum at the original powers. -/
theorem source_class (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.packetTransfer frameCertified certified Z G.psi (by decide) a b x y =
      TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins x y ![a, b] :=
  (raw_descendants G L ops detect H hL a b x y).trans (source_transfer G L H hL a b x y).symm

include hL in
theorem source_integrals (a b : ℕ) (x y : Fin 4 → Coefficient) :
    stableDescendant stable Z G.psi G.integration allCalibration (by decide)
      b3 double_mem ![a, b] ![x, y] =
    G.integration.integrate 1 _ stable
      (TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins x y ![a, b]) := by
  rw [← source_class G L ops detect H hL, TwoMarked.integrate_packetTransfer]
  rfl

include hL in
/-- Specialize the integrated sum with the original curve, labels and powers. -/
theorem source_query (a b : ℕ) (j l : Fin 4) :
    ∃ c : ℚ, Specializes (G.integration.integrate 1 _ stable
      (TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins
        (Pi.single j 1) (Pi.single l 1) ![a, b])) c ∧
      SurfaceGenusOne.queryValue? (⟨1, b3,
        [⟨SmallQuantumGeneratorComparison.state X j, a⟩,
         ⟨SmallQuantumGeneratorComparison.state X l, b⟩]⟩ : SurfaceQuery X) = some c := by
  rw [← source_integrals G L ops detect H hL]
  exact all_query G L ops detect H hL a b j l

include hL in
/-- Both positive tails contribute to this exact nonzero test. -/
theorem two_exceptional_psi :
    stableDescendant stable Z G.psi G.integration allCalibration (by decide)
      b3 double_mem ![1, 1] ![Pi.single 2 1, Pi.single 2 1] = 5 / 24 ∧
    SurfaceGenusOne.queryValue? (⟨1, b3,
      [⟨SmallQuantumGeneratorComparison.state X 2, 1⟩,
       ⟨SmallQuantumGeneratorComparison.state X 2, 1⟩]⟩ : SurfaceQuery X) = some (5 / 24) := by
  refine ⟨?_, TwoMarked.regression_ordinary⟩
  have q := TwoMarked.regression_integral frameCertified certified (native_generator 0) G L
    H hL ops detect double_columns double_off pair_wall pair_psi_zero
  rw [TwoMarked.integrate_packetTransfer] at q
  exact q

variable (F : FixedPointClassInput (accepted X) D C)
    (primary : ∀ c, c = 0 ∨ c = b1 ∨ c = b3 → ∀ hc : c ∈ D.bounded 2, ∀ i : Fin 2 → Fin 4,
      F.family.omega 1 _ stable c (fun s ↦ (request X).restrictions.col (i s)) =
        frameCertified.flatTensor certified c hc 1 Z (fun s ↦ Pi.single (i s) 1))
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient)) (law : TailEquations cal)
    (he : cal 1 b1 = calibration 1 b1) (hb : cal 1 b3 = calibration 1 b3)

include primary law he hb
omit L ops detect in
/-- A separate geometric input must identify all three primary tensors. -/
theorem imported_class (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.packetTransfer frameCertified certified Z G.psi (by decide) a b x y =
      TwoMarked.transferClass G.psi cal (F.inBasis.omega 1 _ stable 0)
        (F.inBasis.omega 1 _ stable b1) (F.inBasis.omega 1 _ stable b3) a b x y :=
  TwoMarked.packetTransfer_import frameCertified certified Z G.psi (by decide)
    cal law he hb F primary a b x y

include hL in
/-- Compare an independently supplied CohFT reduction to the original marked sources. -/
theorem source_import (a b : ℕ) (x y : Fin 4 → Coefficient) :
    TwoMarked.transferClass G.psi cal (F.inBasis.omega 1 _ stable 0)
        (F.inBasis.omega 1 _ stable b1) (F.inBasis.omega 1 _ stable b3) a b x y =
      TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins x y ![a, b] :=
  (imported_class G F primary cal law he hb a b x y).symm.trans
    (source_class G L ops detect H hL a b x y)

omit L ops detect in
theorem imported_integrals (a b : ℕ) (x y : Fin 4 → Coefficient) :
    stableDescendant stable Z G.psi G.integration allCalibration (by decide)
      b3 double_mem ![a, b] ![x, y] =
    CurveClassCohFT.reduce D F.inBasis cal G.psi G.integration 1 stable Finset.univ.toList
      b3 ![a, b] 0 ![x, y] := by
  have e := TwoMarked.integrate_packetTransfer frameCertified certified Z G.psi G.integration
    (by decide) a b x y
  rw [imported_class G F primary cal law he hb] at e
  exact e.symm.trans (TwoMarked.integrate_import G.psi G.integration F cal a b x y)

include hL in
/-- The imported reduction specializes to the same full ordinary query. -/
theorem imported_query (a b : ℕ) (j l : Fin 4) :
    ∃ c : ℚ, Specializes (CurveClassCohFT.reduce D F.inBasis cal G.psi G.integration 1 stable
      Finset.univ.toList b3 ![a, b] 0 ![Pi.single j 1, Pi.single l 1]) c ∧
      SurfaceGenusOne.queryValue? (⟨1, b3,
        [⟨SmallQuantumGeneratorComparison.state X j, a⟩,
         ⟨SmallQuantumGeneratorComparison.state X l, b⟩]⟩ : SurfaceQuery X) = some c := by
  rw [← imported_integrals G F primary cal law he hb, source_integrals G L ops detect H hL]
  exact source_query G L ops detect H hL a b j l
"""


def bind_claim(raw, pin, value, basis, owner):
    """Bind a version-one inventory query and a proposed ordinary value."""
    if raw is None and pin is None and value is None:
        return "", (), {}
    if raw is None or not isinstance(value, str) or not re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", value):
        raise ValueError("Supply a query and its exact integer or rational claim")
    digest = jet.sha(raw)
    if pin is not None and digest != pin:
        raise ValueError("Wrong query digest")
    query = jet.decode(raw)
    if not isinstance(query, dict) or integer(query.get("schema_version")) != 1:
        raise ValueError("Expected a version-one query")
    q, _, _ = validate_surface_query({k: v for k, v in query.items() if k != "schema_version"})
    if (q["target"], q["class"], q["genus"], len(q["insertions"])) != ("X1", [2, 0], 1, 2):
        raise ValueError("Expected two ordered insertions at genus one on X1 in class [2, 0]")
    (x, a), (y, b) = q["insertions"]
    j, l = basis.index(x), basis.index(y)
    c = Fraction(value)
    literal = f"({c.numerator} / {c.denominator} : ℚ)"
    ns = "Claim_" + digest[:16]
    names = tuple(ns + "." + n for n in ("ordinary", "source", "imported"))
    info = {"query": query, "query_sha256": digest, "ordinary_value": [c.numerator, c.denominator],
            "declarations": [owner + "." + n for n in names]}
    return f"""
namespace {ns}

def query : SurfaceQuery .hirzebruchOne :=
  ⟨1, ![2, 0], [⟨{LABELS[x]}, {a}⟩, ⟨{LABELS[y]}, {b}⟩]⟩

omit L ops detect primary law he hb in
theorem ordinary : SurfaceGenusOne.queryValue? query = some {literal} := by
  decide +kernel

omit L ops detect primary law he hb in
private theorem identify (z : Coefficient)
    (h : ∃ c : ℚ, Specializes z c ∧ SurfaceGenusOne.queryValue? query = some c) :
    Specializes z {literal} := by
  obtain ⟨c, hs, heq⟩ := h
  rw [ordinary] at heq
  exact (Option.some.inj heq).symm ▸ hs

omit primary law he hb in
include hL in
theorem source :
    Specializes (G.integration.integrate 1 _ stable
      (TwoMarked.powerClass G.forget G.sep G.irr G.psi terms ins
        (Pi.single {j} 1) (Pi.single {l} 1) ![{a}, {b}])) {literal} :=
  identify _ (source_query G L ops detect H hL {a} {b} {j} {l})

include hL in
theorem imported :
    Specializes (CurveClassCohFT.reduce D F.inBasis cal G.psi G.integration 1 stable
      Finset.univ.toList b3 ![{a}, {b}] 0 ![Pi.single {j} 1, Pi.single {l} 1]) {literal} :=
  identify _ (imported_query G L ops detect H hL F primary cal law he hb {a} {b} {j} {l})

end {ns}
""", names, info


def bridge_source(owner, extra="", names=()):
    source = ("import Hirzebruch\nimport PairDegrees\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairComparison\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTips\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairSource\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairOrdinary\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTermDegrees\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailSupport\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailWeights\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFirst\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairMoments\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairResult\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairZero\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairRegression\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoDecorations\n"
              f"namespace {owner}\n") + BRIDGE
    return _finish(source + extra, owner, CLASS_AUDITS + names)


def prepare(raw, archive, *, calibration_sha256=None, archive_sha256=None,
            query=None, query_sha256=None, claim=None):
    """Build a proof only for this pinned producer, curve and primary archive."""
    for data, pin, label in ((raw, calibration_sha256, "calibration"), (archive, archive_sha256, "archive")):
        if pin is not None and jet.sha(data) != pin:
            raise ValueError(f"Wrong {label} digest")
    held = jet.decode(raw)
    source, ns, names = calibration_source(raw)
    packet = validation.validate(archive, held["request"])
    inventory, owner, checks = archive_source(archive, packet, held["request"], ns)
    extra, names_for_claim, requested = bind_claim(query, query_sha256, claim, packet["basis"], owner)
    degrees, volume, weights = degree_source(packet, held["request"], owner)
    stages = [
        ("Hirzebruch", source, [(ns, names)]),
        ("PairLoci", inventory, [(owner, checks)]),
        ("PairDegrees", degrees, [(volume, weights)]),
        ("Pair", bridge_source(owner, extra, names_for_claim), [(owner, CLASS_AUDITS + names_for_claim)]),
    ]
    receipt = {"target": "X1", "class": [2, 0], "genus": 1, "powers": [0, 0],
               "basis": ["unit", "H", "E1", "pt"], "calibration_sha256": jet.sha(raw),
               "archive_sha256": jet.sha(archive), "provenance": held["provenance"],
               "geometric_applicability": "required",
               "geometric_inputs": ["elliptic sewing and cotangent volume identities",
                                    "top operations and detection by integration in degree two",
                                    "Hodge polynomial with lambda_1 equal to psi on Mbar_1,1 for descendants",
                                    "for imports, primary restriction columns at 0, E and 2E, both primary "
                                    "attaching operators and the anticanonical equations"],
               "multiplicities": volume + ".multiplicities",
               "matrix_entries": volume + ".matrix_entries",
               "matrix_sum": volume + ".from_expansion",
               "graph_leading": owner + ".graph_leading", "graph_terms": owner + ".graph_terms",
               "term_degree": owner + ".term_degree", "locus_degree": owner + ".locus_degree",
               "raw_class": owner + ".raw_class",
               "two_exceptional_psi": owner + ".two_exceptional_psi",
               "primary_class": owner + ".submitted_class",
               "ordinary_specialization": owner + ".submitted_primary",
               "support": owner + ".unique_support",
               "all_powers": {"powers": "all ordered pairs of nonnegative integers",
                              "class_comparison": owner + ".all_class",
                              "integrals": owner + ".all_integrals", "queries": owner + ".all_query",
                              "raw_descendants": owner + ".raw_descendants",
                              "graph_tips": owner + ".graph_tips",
                              "imported_query": owner + ".imported_query",
                              "source_transfer": owner + ".source_transfer",
                              "source_class": owner + ".source_class",
                              "source_integrals": owner + ".source_integrals",
                              "source_query": owner + ".source_query",
                              "source_import": owner + ".source_import",
                              "imported_class": owner + ".imported_class",
                              "imported_integrals": owner + ".imported_integrals",
                              "tail_support": owner + ".tail_support",
                              "tail_matrix": owner + ".tail_matrix",
                              "measured_agreement": owner + ".extends_measured",
                              "recurrence": owner + ".tail_laws", "ordinary_tail": owner + ".tail_limit"},
               "lean_sha256": {name + ".lean": jet.sha(src.encode()) for name, src, _ in stages}}
    if requested:
        receipt["requested"] = requested
    return stages, receipt


def replay(raw, archive, output, **pins):
    return replay_stages(prepare, raw, archive, output, **pins)


if __name__ == "__main__":
    main(replay, __doc__, with_claim=True)
