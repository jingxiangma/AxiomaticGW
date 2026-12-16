"""Bind the native plane line tables to the finite Novikov graph and descendant."""

import gkm_blowup_primitive_queries as queries


IMPORTS = "import AxiomaticGW.GKM.Fixtures.PrimitiveBlowupPacket\n" + queries.IMPORTS
AUDITED = ("native_norm", "native_inverseNorm", "native_forward", "native_loop",
           "native_translation", *queries.AUDITED)


def comparison_source(namespace):
    """Transport the submitted metric, moving markings, loop and translation at energy three."""
    body = """
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients Matrix
local notation "W" => PrimitiveNovikovWindow.bound X

private theorem line_eq : b1 = PrimitiveNovikovWindow.curve X (0 : Fin 1) := by decide +kernel

private theorem bounded_cases {b : X.Curve} (hb : b ∈ D.bounded W) : b = b0 ∨ b = b1 := by
  change b ∈ D.bounded 3 at hb
  simpa only [bounded_frame, Finset.mem_insert, Finset.mem_singleton] using hb

/-- The positive coefficient of the surface restriction is the change of spectrum applied
to the classical column. Its matrix columns act linearly on the submitted marking. -/
private theorem moving_column (i j : Fin 3) :
    (PlanePrimitiveCalibration.M * PlanePrimitiveCalibration.P0) i j = PrimitiveElliptic.moving X 0 ((EquivariantCalibrationReplay.request X).restrictions.col j) i := by
  rw [PlanePrimitiveCalibration.raw_frame]
  change (PlanePrimitiveCalibration.M * (EquivariantCalibrationReplay.request X).restrictions) i j = _
  simp only [PlanePrimitiveCalibration.M, PrimitiveElliptic.moving, Matrix.mul_apply, FirstOrderFixedPoints.changeOfBasis,
    FirstOrderFixedPoints.Pair.diff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [Pi.single_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.col, Matrix.transpose_apply]
  ring

METRIC_BINDINGS

theorem native_forward (i j : Fin 3) (b : X.Curve) (hb : b ∈ D.bounded W) :
    P i j b = PrimitiveNovikovWindow.forwardSeries X i j b := by
  obtain ⟨p0, _, _, _, _, _, p1, _⟩ := PlanePrimitiveCalibration.exchanged_coefficients i j
  rcases bounded_cases hb with rfl | rfl
  · rw [p0, PrimitiveNovikovWindow.forwardSeries, b0, PrimitiveNovikovWindow.representative_zero,
      PrimitiveBlowupPacket.forward_fst, PlanePrimitiveCalibration.raw_frame]
    rfl
  · rw [p1, PlanePrimitiveCalibration.forward_frame_line, PrimitiveNovikovWindow.forwardSeries,
      line_eq, PrimitiveBlowupPacket.representative_curve, PrimitiveBlowupPacket.forward_snd]
    exact moving_column i j

private theorem native_loop_one (i j : Fin 3) (b : X.Curve) (hb : b ∈ D.bounded W) :
    R 1 i j b = PrimitiveNovikovWindow.seriesLoop X i j b := by
  obtain ⟨_, _, l0, _, _, _, _, _, l1, _⟩ := PlanePrimitiveCalibration.exchanged_coefficients i j
  rcases bounded_cases hb with rfl | rfl
  · rw [l0, PrimitiveNovikovWindow.seriesLoop, b0, PrimitiveNovikovWindow.representative_zero]
    exact PlanePrimitiveCalibration.loop_constant i j
  · rw [l1, PrimitiveNovikovWindow.seriesLoop, line_eq, PrimitiveBlowupPacket.representative_curve]
    exact PlanePrimitiveCalibration.loop_line i j

theorem native_loop (k : ℕ) (hk : k ≤ 1) (i j : Fin 3) (b : X.Curve) (hb : b ∈ D.bounded W) :
    R k i j b = GiventalNovikovJet.linearLoop D (PrimitiveNovikovWindow.seriesLoop X) k i j b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact (certified.normalized b hb i j).trans
      ((PrimitiveNovikovWindow.certified X).normalized b hb i j).symm
  · exact native_loop_one i j b hb

theorem native_translation (k : ℕ) (hk : k ≤ 2) (i : Fin 3) (b : X.Curve) (hb : b ∈ D.bounded W) :
    T k i b = GiventalNovikovJet.linearTranslation D (PrimitiveNovikovWindow.seriesLoop X) k i b := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact (certified.translation_zero i b hb).trans
      ((PrimitiveNovikovWindow.certified X).translation_zero i b hb).symm
  · rcases bounded_cases hb with rfl | rfl <;> fin_cases i <;> rfl
  · rw [PrimitiveBlowupPacket.translation_two]
    simp_rw [← native_loop_one i _ b hb]
    obtain ⟨_, _, _, _, _, t0, _, _, _, _, _, t1⟩ := PlanePrimitiveCalibration.exchanged_coefficients i i
    rcases bounded_cases hb with rfl | rfl
    · rw [t0, (PlanePrimitiveCalibration.flat_unit i).1]
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      exact Finset.sum_congr rfl fun j _ ↦ (PlanePrimitiveCalibration.exchanged_coefficients i j).2.2.1.symm
    · rw [t1, (PlanePrimitiveCalibration.flat_unit i).2]
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨_, _, _, _, _, _, _, _, l1, _⟩ := PlanePrimitiveCalibration.exchanged_coefficients i j
      exact l1.symm
"""
    metrics = []
    for function, series, theorem, entry in (
            ("norm", "seriesNorm", "metric", 3), ("inverseNorm", "seriesInverseNorm", "inverse_metric", 4)):
        names = ["_"] * (entry + 8)
        names[entry], names[entry + 6] = "c0", "c1"
        metrics.append(f"""
theorem native_{function} (i : Fin 3) (b : X.Curve) (hb : b ∈ D.bounded W) :
    {function} i b = PrimitiveNovikovWindow.{series} X i b := by
  obtain ⟨{", ".join(names)}⟩ := PlanePrimitiveCalibration.exchanged_coefficients i i
  rcases bounded_cases hb with rfl | rfl
  · rw [c0, PrimitiveNovikovWindow.{series}, b0, PrimitiveNovikovWindow.representative_zero]
    exact (PlanePrimitiveCalibration.{theorem} i).1
  · rw [c1, PrimitiveNovikovWindow.{series}, line_eq, PrimitiveBlowupPacket.representative_curve]
    exact (PlanePrimitiveCalibration.{theorem} i).2
""")
    endpoints = queries.class_comparison_source()
    return (f"\nnamespace {namespace}\nnoncomputable section\n"
            + body.replace("METRIC_BINDINGS", "\n".join(metrics)) + endpoints
            + "\n".join(f"#print axioms {namespace}.{name}" for name in AUDITED)
            + f"\nend\nend {namespace}\n")

