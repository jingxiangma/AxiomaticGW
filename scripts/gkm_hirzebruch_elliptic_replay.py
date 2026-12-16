"""Offline class comparison at twice the exceptional curve of F1."""
import argparse
import json
from pathlib import Path
import tempfile

from gkm_hirzebruch_degrees import DEGREE_AUDITS, degree_module
import gkm_hirzebruch_elliptic_validation as validation
import gkm_semisimple_action as jet
import gkm_hirzebruch_two_binding as proof
from gkm_packet_descendant import verify_stage
from gkm_stable_locus_factor_lean import literal

CALC = """/-- The complete moving trace at 2E, tested on the requested basis. -/
theorem double_trace_zero (j : Fin 4) : (∑ i, P i j b3) = 0 := by
  fin_cases j <;> native_arith

/-- All three ordered curve splittings occur in the psi and raw-loop terms. -/
private def cross (i k t j : Fin 4) : Coefficient :=
  R 1 i k b0 * P t j b3 + R 1 i k b1 * P t j b1 + R 1 i k b3 * P t j b0

theorem double_psi_zero (j : Fin 4) :
    (∑ i, ∑ k, (cross i k i j - cross i k k j)) + 12 * ∑ i, cross i i i j = 0 := by
  unfold cross
  fin_cases j <;> native_arith"""
COLUMNS = ("double_trace_zero", "double_psi_zero")


def calibration_source(raw):
    source, ns = proof.certificate_source(raw)
    ending = f"end\nend {ns}\n"
    if not source.endswith(ending):
        raise ValueError("Missing the Novikov certificate namespace")
    extra = "\n".join(f"#print axioms {ns}.{theorem}" for theorem in COLUMNS)
    names = (*proof.exchange.audited_theorems(2), *proof.AUDITS, *COLUMNS)
    return source.removesuffix(ending) + "\n" + CALC + f"\n{extra}\n" + ending, ns, names


def _incidence(row):
    vertices = literal(f"({v['genus']}, {v['image']}, {v['marks']})" for v in row["vertices"])
    edges = literal(str(tuple(edge)) for edge in row["edges"])
    return f"({vertices}, {edges})"


def _by_orientation(name, types, rows, entry):
    parts = [jet.vector([entry(row) for row in rows[k:k+8]]) for k in (0, 8)]
    return f"def {name} : Bool → Fin 8 → {types}\n  | false => {parts[0]}\n  | true => {parts[1]}"


def row_source(archive, request, ns):
    packet = validation.validate(archive, request)
    rows = [row for _, _, row in validation.ordered_rows(packet)]
    inputs = [value for row in rows for value in row["insertions"]]
    inputs.extend(term["coefficient"] for row in rows for term in row["terms"])
    inputs.extend(packet["native_integral"])
    header, scalar, _ = jet.coefficient_source(inputs, [])
    proofs, factors = proof.factor_proofs("\n".join(header), {"request": request}, inputs)

    def terms(row):
        return literal(f"({v['hodge']}, {v['flags']}, {scalar(v['coefficient'])})" for v in row["terms"])

    def orders(row):
        return literal(f"({v['hodge']}, {v['flags']})" for v in row["terms"])

    def states(row):
        return jet.vector(list(map(scalar, row["insertions"])))

    owner = ns + ".Elliptic_" + jet.sha(archive)[:16]
    order_lemmas = [f"private theorem orders{i} : orders {i} = {orders(row)} := by decide +kernel"
                    for i, row in enumerate(rows[:8])]
    simps = ", ".join([*factors, *(f"orders{i}" for i in range(8))])
    source = "\n".join(["import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFan",
        "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoSupport",
        "import Mathlib.Tactic.FinCases", "import Mathlib.Tactic.FieldSimp", "import Mathlib.Tactic.Ring",
        f"namespace {owner}", "open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients HirzebruchTwoWindow",
        "noncomputable section", "set_option maxHeartbeats 0", *header, *proofs, "",
        f'def archiveSHA256 : String := "{jet.sha(archive)}"',
        "def rows : List SingleCoverInventory.Incidence := " + literal(map(_incidence, rows)),
        "theorem incidence_binding : rows = HirzebruchTwoWindow.enumerate := by decide +kernel",
        "theorem complete : Complete rows := covers (by rw [incidence_binding])",
        "theorem distinct_rows : rows.Nodup := incidence_binding.symm ▸ HirzebruchTwoWindow.distinct", "",
        _by_orientation("ins", "Fin 4 → Coefficient", rows, states),
        _by_orientation("terms", "List (ℕ × List ℕ × Coefficient)", rows, terms),
        "def total : Fin 4 → Coefficient := " + jet.vector(list(map(scalar, packet["native_integral"]))),
        "theorem total_zero (j : Fin 4) : total j = 0 := by fin_cases j <;> rfl",
        "theorem insertions (r : Bool) (i : Fin 8) (j : Fin 4) :",
        "    ins r i j = atMark (restriction r j) (restriction (!r) j) i := by",
        "  cases r <;> fin_cases i <;> fin_cases j <;> rfl", "",
        *order_lemmas, "",
        "theorem raw_terms (r : Bool) (i : Fin 8) :",
        "    terms r i = expansion (wallWeight r) (transverse r) i := by",
        "  cases r <;> fin_cases i <;>",
        f"    simp +decide [terms, expansion, moving, leadingDenominator, wallWeight, transverse, {simps}] <;>",
        "    split_ands <;> field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring", "",
        "theorem normalized (r : Bool) (i : Fin 8) :",
        "    leading terms r i * leadingDenominator (wallWeight r) i =",
        "      moving (wallWeight r) (transverse r) i := leading_eq terms raw_terms r i", ""])
    return source, owner


ROW_AUDITS = ("incidence_binding", "complete", "distinct_rows", "total_zero", "insertions",
              "raw_terms", "normalized", "canonical")


def _finish(source, owner, names):
    checks = "\n".join(f"#print axioms {owner}.{theorem}" for theorem in names)
    return source + f"\n{checks}\nend\nend {owner}\n"


def archive_source(archive, request, ns):
    source, owner = row_source(archive, request, ns)
    source += """
variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (ψ : PsiClasses C)

/-- Restore the actual geometric smoothing factors from the checked rows. -/
def recorded (a : Fin 4 → Coefficient) := fromRows U N ψ (leading terms) ins a

theorem canonical (a : Fin 4 → Coefficient) :
    recorded U N ψ a = fan U N ψ a :=
  fromRows_eq U N ψ (leading terms) ins normalized insertions a
"""
    return _finish(source, owner, ROW_AUDITS), owner, ROW_AUDITS


def _weights(row):
    vertex = next((v for v in row["vertices"] if v["genus"]), None)
    if vertex is None:
        return "[24]"  # Ordered rational normalization of the parallel cycle.
    marks = len(vertex["marks"])
    return literal(str(24 * validation._moment(marks + len(t["flags"]), t["hodge"], t["flags"]))
                   for t in row["terms"])


def degree_source(packet, request, owner):
    rows = [row for _, _, row in validation.ordered_rows(packet)]
    source, ns = degree_module(rows, request, owner, _weights, pair=False)
    return _finish(source, ns, DEGREE_AUDITS), ns, DEGREE_AUDITS


CLASS_AUDITS = ("graph_leading", "graph_terms", "term_degree", "locus_degree", "raw_class", "raw_descendants",
                "unique_support", "columns", "submitted_class", "submitted_primary", "imported_primary",
                "packet_first", "first_comparison", "imported_first",
                "measured_class", "measured_query", "measured_import",
                "tail_support", "tail_matrix", "extends_measured", "all_class", "all_query", "all_import",
                "tail_laws", "tail_limit", "recurrence_import")

BRIDGE = """
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients HirzebruchTwoWindow
open Matrix
open _root_.AxiomaticGW.GKM.EquivariantCalibrationReplay (accepted tables request)
open _root_.AxiomaticGW.GenusOnePsi (stableArity)
noncomputable section

/-- Recompute the Hodge and flag coefficients of the entire ordered list. -/
theorem graph_terms (r : Bool) (i : Fin 8) :
    terms r i = (orders i).map fun p ↦
      (p.1, p.2, graphCoefficient r (incidence r i) p.1 p.2.sum 0) :=
  (raw_terms r i).trans (OneMarked.expansion_graph r i)

/-- Read the first coefficient from the graph, without integrating or using a primary value. -/
theorem graph_leading (r : Bool) (i : Fin 8) :
    leading terms r i = graphConstant r (incidence r i) := by
  rw [OneMarked.constant_eq]
  have hw : (wallWeight r : Coefficient) ≠ 0 := Units.ne_zero _
  refine (eq_div_iff ?_).mpr (normalized r i)
  fin_cases i <;> simp +decide [leadingDenominator, hw]

/-- Exactly one row per labelled support. Relabellings of the same graph need not be unique. -/
theorem unique_support {v e : ℕ} (B : FixedGraphSupport CurveReplay.OneBlowup.tables v e)
    (hb : B.degree = b3) (g : Fin v → ℕ) (hg : (∑ i, g i) + e = v) (marks : Fin 1 → Fin v) :
    ∃! r, r ∈ rows ∧ Represents B g marks r :=
  covers_unique (by rw [incidence_binding]) B hb g hg marks

theorem columns : (∀ j, doubleTrace P j = 0) ∧ (∀ j, doublePsi P R j = 0) :=
  ⟨double_trace_zero, double_psi_zero⟩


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

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)
    {S : SeparatingPushforward C I} (G : EllipticPairVolumes.Geometry U S N ψ)

include G in
/-- Check the degree of each source monomial before multiplying by its moving factor. -/
theorem term_degree (r : Bool) (i : Fin 8) (h : ℕ) (flags : List ℕ) (c : Coefficient)
    (hp : (h, flags, c) ∈ terms r i) :
    I.integrate 1 _ stableArity (OneMarked.pushTerm U N ψ i (h, flags)) * 24 =
        (OneMarked.weight i (h, flags) : Coefficient) := by
  rw [raw_terms, expansion] at hp
  obtain ⟨⟨d, e⟩, he, eq⟩ := List.mem_map.mp hp
  cases eq
  exact OneMarked.integrate_pushTerm G i (h, flags) he

include G in
/-- Recover each scalar entry at the original restriction column. -/
theorem locus_degree (r : Bool) (i : Fin 8) (j : Fin 4) :
    I.integrate 1 _ stableArity (ins r i j • OneMarked.pushRow U N ψ terms r i) =
      Degrees.recorded r i j := by
  rw [map_smul, smul_eq_mul, OneMarked.integrate_pushRow G terms raw_terms,
    Degrees.matrix_entries, OneMarked.scalarTerm]

include J

include G in
/-- Compare both coefficients for the given packet and all sixteen contributions. -/
theorem submitted_class (a : Fin 4 → Coefficient) :
    frameCertified.flatTensor certified b3 double_mem 1 Z (fun _ ↦ a) = recorded U N ψ a :=
  (double_agreement U N ψ G frameCertified certified Z J columns.1 columns.2 a).trans
    (canonical U N ψ a).symm

include G in
/-- Stabilize the entire archived expansion, including lower-degree monomials. -/
theorem raw_class (a : Fin 4 → Coefficient) :
    frameCertified.flatTensor certified b3 double_mem 1 Z (fun _ ↦ a) =
      OneMarked.pushClass U N ψ terms ins a :=
  (submitted_class Z ψ U N J G a).trans (OneMarked.pushClass_eq G terms raw_terms ins a).symm

include G in
/-- The exact packet, stabilized class and producer agree on the four labelled primaries.
Take the ordinary limit only on the total. -/
theorem submitted_primary (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (j : Fin 4) :
    let result := stableDescendant stableArity Z ψ I cal (by decide) b3 double_mem 0
      (fun _ ↦ Pi.single j 1)
    result = I.integrate 1 _ stableArity (recorded U N ψ (Pi.single j 1)) ∧
      result = total j ∧ Specializes result 0 := by
  have he := double_descendant U N ψ frameCertified certified Z J columns.2 cal (Pi.single j 1)
  dsimp only [stableDescendant, b3]
  rw [he, total_zero, canonical, fan_zero U N ψ G, map_zero]
  exact ⟨rfl, rfl, by simpa only [map_zero] using
    (specializes_of_eq_polynomial (f := 0) 0 (map_zero _).symm)⟩

include G in
/-- Importing a geometric family requires the localization identity on each
restriction column. The numerical totals do not supply that identity. -/
theorem imported_primary (B : FixedPointClassInput (accepted X) D C)
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity b3
      (fun _ ↦ (request X).restrictions.col j) = recorded U N ψ (Pi.single j 1)) :
    B.inBasis.omega 1 _ stableArity b3 = frameCertified.flatTensor certified b3 double_mem 1 Z := by
  apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin 4))
  intro i
  have e : i = fun _ ↦ i 0 := funext fun k ↦ congrArg i (Subsingleton.elim k 0)
  rw [e]
  simp only [Pi.basisFun_apply]
  change B.family.omega 1 _ stableArity b3
    (fun _ ↦ (tables X).restrictions *ᵥ Pi.single (i 0) 1) = _
  rw [(accepted X).restrictions_eq, Matrix.mulVec_single_one, localization,
    submitted_class Z ψ U N J G]

/-- The first positive tail already sees the interior E+E splitting.
This assertion concerns the submitted packet and the energy-two tail table. -/
theorem packet_first (a : Fin 4 → Coefficient) :
    firstClass frameCertified certified Z ψ a = (-a 2) • (1 : C.H 1 (Fin 1)) ∧
    stableDescendant stableArity Z ψ I calibration (by decide) b3 double_mem 1 (fun _ ↦ a) = 0 :=
  ⟨first_class frameCertified certified (native_generator 0) Z ψ U N J columns.1 a,
    first_descendant frameCertified certified (native_generator 0) Z ψ U N J columns.1 a⟩

include G in
/-- Reuse the certified inventory with the cotangent at the original marking,
before forgetting the smoothing flags. -/
theorem first_comparison (a : Fin 4 → Coefficient) :
    let value := stableDescendant stableArity Z ψ I calibration (by decide) b3 double_mem 1 (fun _ ↦ a)
    let native := firstFromRows U ψ (leading terms) ins a
    firstClass frameCertified certified Z ψ a = native ∧
      value = I.integrate 1 _ stableArity native ∧ Specializes value 0 := by
  have eq := firstFromRows_eq U ψ G.laws (TwoFlagLaws.ofGeometry G) (leading terms) ins
    normalized insertions a
  obtain ⟨hc, hv⟩ := packet_first Z ψ U N J a
  dsimp only
  rw [eq, ← hc, integrate_first]
  refine ⟨rfl, rfl, ?_⟩
  rw [hv]
  simpa only [map_zero] using (specializes_of_eq_polynomial (f := 0) 0 (map_zero _).symm)

include G in
/-- For a supplied CohFT one needs primary data at the two smaller
summands and only the first paired operators on the exceptional ray. -/
theorem imported_first (B : FixedPointClassInput (accepted X) D C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (lower : ∀ b, b = 0 ∨ b = b1 → ∀ hb : b ∈ D.bounded 2, ∀ j : Fin 4,
      B.family.omega 1 _ stableArity b (fun _ ↦ (request X).restrictions.col j) =
        frameCertified.flatTensor certified b hb 1 Z (fun _ ↦ Pi.single j 1))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity b3
      (fun _ ↦ (request X).restrictions.col j) = recorded U N ψ (Pi.single j 1))
    (exceptional : ∀ i j : Fin 4, B.inBasis.pairing.form (Pi.single i 1)
      (cal 1 b1 (Pi.single j 1)) = EquivariantCalibrationReplay.paired X 0 0 i j)
    (twice : ∀ i j : Fin 4, B.inBasis.pairing.form (Pi.single i 1)
      (cal 1 b3 (Pi.single j 1)) = doublePaired 0 i j) (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D B.inBasis cal ψ I 1 stableArity Finset.univ.toList b3 1 0
      (fun _ ↦ a) = I.integrate 1 _ stableArity (firstFromRows U ψ (leading terms) ins a) := by
  refine Eq.trans (reduce_double frameCertified certified B stableArity Z ψ I (by decide)
    cal ?_ 1 (by decide) ?_ ?_ 1 (fun _ ↦ a) (fun _ ↦ le_rfl))
    (first_comparison Z ψ U N J G a).2.1
  · intro b hb mem i
    have e : i = fun _ ↦ i 0 := funext fun k ↦ congrArg i (Subsingleton.elim k 0)
    rw [e]
    rcases hb with h | h | rfl
    · exact lower b (.inl h) mem (i 0)
    · exact lower b (.inr h) mem (i 0)
    · exact (localization (i 0)).trans (submitted_class Z ψ U N J G _).symm
  · intro k hk
    have h : k = 0 := by omega
    subst k
    exact exceptional
  · intro k hk
    have h : k = 0 := by omega
    subst k
    exact twice

include G

/-- Both coefficients of the stabilized class at each measured tail order. -/
theorem measured_class (a : Fin 4 → Coefficient) (m : Fin 4) :
    doublePacket frameCertified certified Z ψ a m =
      doubleLoci U N ψ (leading terms) ins a m :=
  double_comparison frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions a m

/-- Bind the marked state and power to both the equivariant expression
and the executable ordinary reconstruction at the same curve. -/
theorem measured_query (m j : Fin 4) :
    let result := stableDescendant stableArity Z ψ I calibration (by decide) b3 double_mem
      (fun _ ↦ m.val) (fun _ ↦ Pi.single j 1)
    result = equivariantValue m j ∧ Specializes result (ordinaryValue m j) ∧
      SurfaceGenusOne.queryValue? (doubleQuery m j) = some (ordinaryValue m j) :=
  double_result frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions m j

/-- Test primary classes on actual restriction columns and positive two-point
coefficients only through the requested order on the exceptional ray. -/
theorem measured_import (B : FixedPointClassInput (accepted X) D C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity b1
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity b3
      (fun _ ↦ (request X).restrictions.col j) = recorded U N ψ (Pi.single j 1))
    (m : Fin 4)
    (exceptional : ∀ k : Fin 3, k.val < m.val → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) b1 (Pi.single j 1)) =
        EquivariantCalibrationReplay.paired X k 0 i j)
    (twice : ∀ k : Fin 3, k.val < m.val → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k.val+1) b3 (Pi.single j 1)) =
        doublePaired k i j)
    (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D B.inBasis cal ψ I 1 stableArity Finset.univ.toList b3
      (fun _ ↦ m.val) 0 (fun _ ↦ a) =
      I.integrate 1 _ stableArity (doubleLoci U N ψ (leading terms) ins a m) :=
  imported_double frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions B cal classical primitive localization m exceptional twice a

/-- Both coefficients of the stabilized class at every power of the original cotangent. -/
theorem all_class (a : Fin 4 → Coefficient) (m : ℕ) :
    rayPacket frameCertified certified Z ψ a m =
      rayLoci ψ U N (leading terms) ins a m :=
  ray_comparison frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions a m

/-- Apply the actual source cotangent power on each locus before stabilization. -/
theorem raw_descendants (a : Fin 4 → Coefficient) (m : ℕ) :
    rayPacket frameCertified certified Z ψ a m = OneMarked.powerClass U N ψ terms ins a m :=
  (all_class Z ψ U N J G a m).trans (OneMarked.powerClass_eq G terms raw_terms ins a m).symm

/-- Bind the marked state and power to both the equivariant expression
and the executable ordinary reconstruction at the same curve. -/
theorem all_query (m : ℕ) (j : Fin 4) :
    let result := stableDescendant stableArity Z ψ I allCalibration (by decide) b3 double_mem
      (fun _ ↦ m) (fun _ ↦ Pi.single j 1)
    result = rayValue m j ∧ Specializes result (rayOrdinary m j) ∧
      SurfaceGenusOne.queryValue? (rayQuery m j) = some (rayOrdinary m j) :=
  ray_result frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions m j

/-- Test primary classes on actual restriction columns and positive two-point
coefficients only through the requested order on the exceptional ray. -/
theorem all_import (B : FixedPointClassInput (accepted X) D C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity b1
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity b3
      (fun _ ↦ (request X).restrictions.col j) = recorded U N ψ (Pi.single j 1))
    (m : ℕ)
    (exceptional : ∀ k : ℕ, k < m → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k+1) b1 (Pi.single j 1)) =
        PrimitiveEllipticAllPowers.toric X 0 k i j)
    (twice : ∀ k : ℕ, k < m → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k+1) b3 (Pi.single j 1)) =
        doubleToric k i j)
    (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D B.inBasis cal ψ I 1 stableArity Finset.univ.toList b3
      (fun _ ↦ m) 0 (fun _ ↦ a) =
      I.integrate 1 _ stableArity (rayLoci ψ U N (leading terms) ins a m) :=
  imported_ray frameCertified certified (native_generator 0) Z ψ U N J G columns.1 columns.2
    (leading terms) ins normalized insertions B cal classical primitive localization m exceptional twice a

/-- Once the geometric anticanonical equations are known, the two primary
attaching operators suffice for every original power. -/
theorem recurrence_import (B : FixedPointClassInput (accepted X) D C)
    (cal : ℕ → X.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity b1
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity b3
      (fun _ ↦ (request X).restrictions.col j) = recorded U N ψ (Pi.single j 1))
    (law : TailEquations cal) (he : cal 1 b1 = calibration 1 b1)
    (hb : cal 1 b3 = calibration 1 b3) (m : ℕ) (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D B.inBasis cal ψ I 1 stableArity Finset.univ.toList b3
      (fun _ ↦ m) 0 (fun _ ↦ a) =
      I.integrate 1 _ stableArity (rayLoci ψ U N (leading terms) ins a m) :=
  all_import Z ψ U N J G B cal classical primitive localization m
    (fun k _ i j ↦ (TailEquations.lowered cal law he hb B k i j).1)
    (fun k _ i j ↦ (TailEquations.lowered cal law he hb B k i j).2) a
"""


def bridge_source(owner):
    source = ("import Hirzebruch\nimport OneDegrees\nimport AxiomaticGW.GKM.Fixtures.HirzebruchTwoOnePower\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoFirstFan\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailUniqueness\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailSupport\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailWeights\n"
              "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoDecorations\n"
              f"namespace {owner}\n") + BRIDGE
    return _finish(source, owner, CLASS_AUDITS)


def prepare(raw, archive, *, calibration_sha256=None, archive_sha256=None):
    """Build a proof only for this pinned producer, curve and primary archive."""
    for data, pin, label in ((raw, calibration_sha256, "calibration"), (archive, archive_sha256, "archive")):
        if pin is not None and jet.sha(data) != pin:
            raise ValueError(f"Wrong {label} digest")
    held = jet.decode(raw)
    source, ns, names = calibration_source(raw)
    inventory, owner, checks = archive_source(archive, held["request"], ns)
    degrees, volume, weights = degree_source(jet.decode(archive), held["request"], owner)
    stages = [
        ("Hirzebruch", source, [(ns, names)]),
        ("Loci", inventory, [(owner, checks)]),
        ("OneDegrees", degrees, [(volume, weights)]),
        ("Elliptic", bridge_source(owner), [(owner, CLASS_AUDITS)]),
    ]
    receipt = {"target": "X1", "class": [2, 0], "genus": 1, "powers": [0],
               "basis": ["unit", "H", "E1", "pt"], "calibration_sha256": jet.sha(raw),
               "archive_sha256": jet.sha(archive), "provenance": held["provenance"],
               "geometric_inputs": ["EllipticRealization", "EllipticPairVolumes.Geometry",
                                    "localization on the four restriction columns for imported_primary",
                                    "lower primary tensors and first paired operators for imported_first",
                                    "classical, primitive and localization identities plus paired operators "
                                    "through the requested power for measured_import and all_import",
                                    "the same primary identities, both primary attaching operators and "
                                    "the anticanonical equations for recurrence_import"],
               "multiplicities": volume + ".multiplicities",
               "matrix_entries": volume + ".matrix_entries",
               "matrix_sum": volume + ".from_expansion",
               "graph_leading": owner + ".graph_leading", "graph_terms": owner + ".graph_terms",
               "term_degree": owner + ".term_degree", "locus_degree": owner + ".locus_degree",
               "raw_class": owner + ".raw_class",
               "geometric_applicability": "required", "primary_class": owner + ".submitted_class",
               "ordinary_specialization": owner + ".submitted_primary",
               "imports": owner + ".imported_primary",
               "derived_first_cotangent": {"powers": [1], "comparison": owner + ".first_comparison",
                                           "imports": owner + ".imported_first"},
               "measured": {"powers": [0, 1, 2, 3], "class_comparison": owner + ".measured_class",
                            "queries": owner + ".measured_query", "imports": owner + ".measured_import"},
               "all_powers": {"powers": "all nonnegative integers", "class_comparison": owner + ".all_class",
                              "raw_descendants": owner + ".raw_descendants",
                              "queries": owner + ".all_query", "imports": owner + ".all_import",
                              "support": owner + ".tail_support", "tail_matrix": owner + ".tail_matrix",
                              "measured_agreement": owner + ".extends_measured",
                              "recurrence": owner + ".tail_laws", "ordinary_tail": owner + ".tail_limit",
                              "recurrence_import": owner + ".recurrence_import"},
               "lean_sha256": {name + ".lean": jet.sha(src.encode()) for name, src, _ in stages}}
    return stages, receipt


def replay_stages(prepare, raw, archive, output, **pins):
    """Check each module and its axioms before publishing any replay sources."""
    if output.exists():
        raise ValueError("Choose a new output directory")
    stages, receipt = prepare(raw, archive, **pins)
    checked = []
    with tempfile.TemporaryDirectory(prefix="gkm-elliptic-") as tmp:
        for name, src, audits in stages:
            verify_stage(Path(tmp), name, src, audits, save_object=name != stages[-1][0])
            checked.extend(owner + "." + n for owner, names in audits for n in names)
    receipt["kernel_checked"] = checked
    output.mkdir(parents=True)
    for name, src, _ in stages:
        (output / (name + ".lean")).write_text(src)
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return receipt


def replay(raw, archive, output, **pins):
    return replay_stages(prepare, raw, archive, output, **pins)


def main(replay=replay, description=__doc__, *, with_claim=False):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("calibration", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--calibration-sha256")
    parser.add_argument("--archive-sha256")
    parser.add_argument("--output", type=Path, required=True, help="New directory for the audited Lean modules")
    if with_claim:
        parser.add_argument("--query", type=Path, help="Version-one fixed-locus query with ordered labels")
        parser.add_argument("--query-sha256")
        parser.add_argument("--claim", help="Claimed ordinary value, as an integer or a fraction")
    args = parser.parse_args()
    try:
        extra = {}
        if with_claim:
            extra = {"query": args.query.read_bytes() if args.query else None,
                     "query_sha256": args.query_sha256, "claim": args.claim}
        receipt = replay(args.calibration.read_bytes(), args.archive.read_bytes(), args.output,
                         calibration_sha256=args.calibration_sha256, archive_sha256=args.archive_sha256, **extra)
    except (OSError, ValueError, KeyError, TypeError, ArithmeticError) as exc:
        parser.error(str(exc))
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
