"""Offline coefficient binding of the energy-two F1 jet and its two generators."""
from pathlib import Path
import tempfile

import gkm_novikov_action as exchange
from gkm_blowup_primitive_binding import factor_proofs
from gkm_packet_descendant import verify_stage
from gkm_hirzebruch_two import check_native


AUDITS = ("generator_member", "native_generator", "double_diagonal", "generator_class", "double_separating")
NATIVE = """open _root_.AxiomaticGW.GKM.SmallQuantumGeneratorComparison (generator)
open PrimitiveBlowupPacket

theorem generator_member (d : Fin 2) : generator X d ∈ D.bounded 2 := by
  rw [bounded_frame]
  fin_cases d <;> decide +kernel

private theorem zeroWhich : which 0 = some 0 := which0
private theorem genE : generator X 0 = b1 := by decide +kernel
private theorem genF : generator X 1 = b2 := by decide +kernel

private theorem native_linear (d : Fin 2) (i j : Fin 4) :
    R 1 i j (generator X d) = (PrimitiveElliptic.linearMatrix X 0 i j).snd d := by
  rw [loop_snd]
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, genE, genF, R, select, which1, which2] <;>
    fin_cases i <;> fin_cases j <;> native_arith

/-- Both the ruling and the exceptional curve agree with their primitive
calibrations, including the moving metric and the mixed Bernoulli term. -/
theorem native_generator (d : Fin 2) : GeneratorProjection.Native X d norm inverseNorm P R := by
  constructor
  · intro i
    apply TrivSqZeroExt.ext
    · rw [GeneratorProjection.fst_extract, TrivSqZeroExt.fst_map]
      simp only [norm, select, zeroWhich]
      fin_cases i <;> native_arith
    · rw [GeneratorProjection.snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply]
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, genE, genF, norm, select, which1, which2] <;>
        fin_cases i <;> native_arith
  · intro i
    apply TrivSqZeroExt.ext
    · rw [GeneratorProjection.fst_extract, TrivSqZeroExt.fst_map]
      simp only [inverseNorm, select, zeroWhich]
      fin_cases i <;> native_arith
    · rw [GeneratorProjection.snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply]
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, genE, genF, inverseNorm, select, which1, which2] <;>
        fin_cases i <;> native_arith
  · funext i j
    simp only [Matrix.map_apply]
    apply TrivSqZeroExt.ext
    · rw [GeneratorProjection.fst_extract, TrivSqZeroExt.fst_map, forward_fst]
      exact constant_restrictions i j
    · rw [GeneratorProjection.snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply, forward_snd]
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, genE, genF, P, select, which1, which2] <;>
        fin_cases i <;> fin_cases j <;> native_arith
  · funext i j
    simp only [Matrix.map_apply]
    apply TrivSqZeroExt.ext
    · rw [GeneratorProjection.fst_extract, TrivSqZeroExt.fst_map, PrimitiveElliptic.linear_constant]
      simp only [R, select, zeroWhich]
      fin_cases i <;> fin_cases j <;> native_arith
    · rw [GeneratorProjection.snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply]
      exact native_linear d i j
  · funext i j
    simp only [Matrix.map_apply]
    apply TrivSqZeroExt.ext
    · rw [GeneratorProjection.fst_extract, TrivSqZeroExt.fst_map, PrimitiveQuadraticLoop.quadratic_constant]
      simp only [R, select, zeroWhich]
      fin_cases i <;> fin_cases j <;> native_arith
    · rw [GeneratorProjection.snd_extract, TrivSqZeroExt.snd_map, LinearMap.proj_apply,
        GeneratorProjection.quadratic_entry, ← native_linear]
      fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one, genE, genF, R, select, which1, which2] <;>
        fin_cases i <;> fin_cases j <;> native_arith

/-- A nonzero diagonal at 2E comes from the repeated exceptional direction. -/
theorem double_diagonal :
    R 1 1 1 b3 = x*y / (2 * (x-y)^5) ∧ R 1 1 1 b3 ≠ 0 := by
  have h : R 1 1 1 b3 = x*y / (2 * (x-y)^5) := by native_arith
  exact ⟨h, h.symm ▸ div_ne_zero (mul_ne_zero x_ne_zero y_ne_zero)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ x_sub_y_ne_zero))⟩"""

NATIVE_ARITH = """local macro "native_arith" : tactic => `(tactic|
  (simp +decide [FACTOR_LEMMAS, R, norm, inverseNorm, P, Q, select, which0, which1, which2, which3,
    matrixTable, normTable, inverseNormTable, forwardTable, backwardTable,
    X, PrimitiveElliptic.moving, FirstOrderFixedPoints.norm, FirstOrderFixedPoints.inverseNorm,
    FirstOrderFixedPoints.changeOfBasis, FirstOrderFixedPoints.Pair.diff, Pi.single_apply,
    SemisimpleCalibration.presentation, SemisimpleCalibration.gap, EquivariantCalibrationReplay.energy,
    EquivariantCalibrationReplay.request, EquivariantCalibrationData.OneBlowup.energy,
    SurfaceFrames.OneBlowup.request, BlowupQuantumIdempotents.OneBlowup.presentation,
    BlowupQuantumIdempotents.OneBlowup.weights, BlowupQuantumIdempotents.OneBlowup.pairs,
    EllipticClassicalDiagonal.diagonal, Matrix.mul_apply, Matrix.col, Matrix.one_apply, Matrix.diagonal_apply,
    Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three] <;>
   field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring_nf <;>
   field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero, neg_x_add_y_ne, neg_y_add_x_ne] <;> ring))"""

CLASS = """theorem generator_class (d : Fin 2) {B : ℕ}
    (hb : generator X d ∈ D.bounded B)
    {g h u : Fin 4 → Series} {P' Q' η' : Matrix (Fin 4) (Fin 4) Series}
    {R' : ℕ → Matrix (Fin 4) (Fin 4) Series} {T' : ℕ → Fin 4 → Series}
    (frame : GiventalNovikovFrame.Certified D B g P' Q' η' u)
    (jet : GiventalNovikovJet.Certified D B 2 g h R' T')
    (native : GeneratorProjection.Native X d g h P' R')
    {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S] {genus : ℕ}
    (st : StableArity genus S) (hd : StableArity.dimension genus S ≤ 2)
    (Z : StrataRealization C genus S) (a : S → Fin 4 → Series) :
    frameCertified.surfaceClass certified (generator X d) (generator_member d) genus Z a =
      frame.surfaceClass jet (generator X d) hb genus Z a :=
  GeneratorProjection.surfaceClass_agree X d (generator_member d) hb
    frameCertified certified (native_generator d) frame jet native st hd Z a

/-- The separating pullback at twice the exceptional curve, including the
contraction of two exceptional coefficients in the submitted frame. -/
theorem double_separating {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (K : PrimitiveNovikovWindow.HandleGeometry G)
    {l r : ℕ} {S U : Type} [Fintype S] [Fintype U]
    (s : StableArity l (Option S)) (t : StableArity r (Option U))
    (hd : StableArity.dimension (l + r) (S ⊕ U) ≤ 2) :
    type_of% (HirzebruchTwoWindow.separating_double (surfaceWindow G H K) s t hd) :=
  HirzebruchTwoWindow.separating_double (surfaceWindow G H K) s t hd"""


def certificate_source(raw, *, producer=None):
    """Use proved tangent factors for the arithmetic in the complete convolution."""
    report = check_native(raw, producer=producer)
    held = exchange.jet.decode(raw)

    def arithmetic(header, simps):
        proofs, lemmas = factor_proofs(header, report, held)
        proofs += [
            "private theorem neg_x_add_y_ne : -x+y ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact y_sub_x_ne_zero",
            "private theorem neg_y_add_x_ne : -y+x ≠ 0 := by rw [add_comm, ← sub_eq_add_neg]; exact x_sub_y_ne_zero"]
        return [*proofs, 'local macro "novikov_arithmetic" : tactic => `(tactic|',
                "  (simp +decide [" + ", ".join(simps + lemmas) + "] <;>",
                "   field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero] <;> ring_nf <;>",
                "   field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero, "
                "neg_x_add_y_ne, neg_y_add_x_ne] <;> ring))", "",
                NATIVE_ARITH.replace("FACTOR_LEMMAS", ", ".join(lemmas)), ""]

    source, ns = exchange.lean_source(report, raw, arithmetic=arithmetic)
    extra = "\n".join(f"#print axioms {ns}.{name}" for name in AUDITS)
    ending = f"end\nend {ns}\n"
    if not source.endswith(ending):
        raise ValueError("Missing the Novikov certificate namespace")
    return ("import AxiomaticGW.GKM.Fixtures.GeneratorCalibration\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoWindow\n" +
            source.removesuffix(ending) + NATIVE + "\n\n" + CLASS + f"\n{extra}\n" + ending, ns)


def prepare(raw, *, producer=None, directory=None, cover=None, calibration_sha256=None,
            query_sha256=None, inventory_sha256=None, classes_sha256=None):
    """Bind the optional elliptic query to the same held frame as the four calibration rows."""
    digest = exchange.jet.sha(raw)
    if calibration_sha256 is not None and digest != calibration_sha256:
        raise ValueError("Wrong calibration digest")
    if directory is not None and cover is not None:
        raise ValueError("Select a pair or a cover")
    folder = directory if cover is None else cover
    if folder is None and any(pin is not None for pin in (query_sha256, inventory_sha256, classes_sha256)):
        raise ValueError("Missing pair or cover for supplied pins")
    source, ns = certificate_source(raw, producer=producer)
    names = (*exchange.audited_theorems(2), *AUDITS)
    held = exchange.jet.decode(raw)
    receipt = {"target": "X1", "calibration_sha256": digest, "classes": held["request"]["classes"],
               "provenance": held["provenance"], "surface_window": ns + ".surfaceWindow",
               "double_separating": ns + ".double_separating"}
    if folder is None:
        return source, [(ns, names)], receipt
    if cover is None:
        import gkm_hirzebruch_two_pair as binding
    else:
        import gkm_hirzebruch_two_cover as binding
    source, inventory, info = binding.bind(source, ns, held["request"], folder, query_sha256=query_sha256,
                                          inventory_sha256=inventory_sha256, classes_sha256=classes_sha256)
    return source, [(ns, names + binding.AUDITS), inventory], dict(receipt, **info)


def replay(raw, output, **kwargs):
    source, audits, receipt = prepare(raw, **kwargs)
    with tempfile.TemporaryDirectory(prefix="gkm-hirzebruch-") as tmp:
        verify_stage(Path(tmp), "Hirzebruch", source, audits)
    output.write_text(source)
    return dict(receipt, lean_sha256=exchange.jet.sha(source.encode()),
                kernel_checked=[ns + "." + name for ns, names in audits for name in names])
