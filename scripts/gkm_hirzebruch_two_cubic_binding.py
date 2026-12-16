"""Replay the exact F1 order-three, energy-two packet and its E+E contributions."""
from pathlib import Path
import tempfile

import gkm_novikov_action as exchange
from gkm_blowup_primitive_binding import factor_proofs
from gkm_hirzebruch_two_cubic import ORDER, check_native
from gkm_packet_descendant import verify_stage


AUDITS = ("symplectic_double", "unit_double", "mixed_gram", "mixed_unit",
          "double_diagonal", "double_diagonal_witness", "double_separating",
          "eigen_initial", "bernoulli_initial", "normalized_connection", "normalized_diagonal",
          "unique_loop", "unique_translation", "unique_tensor", "marked_mod_top", "marked_mul_psi",
          "marked_completion", "marked_descendant", "marked_scalar_entry", "marked_scalar",
          "marked_linear_entry", "marked_quadratic_entry")

CONNECTION = """/-- Anticanonical eigenvalues in the submitted moving basis. -/
def eigen (i : Fin 4) (b : X.Curve) : Coefficient :=
  ∑ s, P i s b * ∑ a, Q s a b0 * SurfaceFrames.OneBlowup.request.tangentSum a

/-- Coefficients of the logarithmic derivative of the frame, H = (δP)Q. -/
def connection (i j : Fin 4) (b : X.Curve) : Coefficient :=
  ∑ p ∈ D.splittings b, ∑ t, (D.energy p.1 : Coefficient) * P i t p.1 * Q t j p.2

private theorem energy0 : D.energy b0 = 0 := by decide +kernel
private theorem energy1 : D.energy b1 = 1 := by decide +kernel
private theorem energy2 : D.energy b2 = 2 := by decide +kernel
private theorem energy3 : D.energy b3 = 2 := by decide +kernel
"""

BINDING = """open _root_.AxiomaticGW.GKM.HirzebruchTwoCubic (gramPart unitPart)

/-- The cubic Gram equation with its interior contribution shown separately. -/
theorem symplectic_double (i j : Fin 4) :
    gramPart norm R b0 b3 i j + gramPart norm R b1 b1 i j + gramPart norm R b3 b0 i j = 0 :=
  HirzebruchTwoCubic.symplectic_double certified i j

/-- The flat-unit equation at order four in the actual submitted coordinates. -/
theorem unit_double (i : Fin 4) :
    unitPart R T b0 b3 i + unitPart R T b1 b1 i + unitPart R T b3 b0 i = ∑ j, R 3 i j b3 :=
  HirzebruchTwoCubic.unit_double certified i

/-- The two exterior splittings alone fail the cubic Gram equation. -/
theorem mixed_gram :
    gramPart norm R b1 b1 1 3 = HirzebruchTwoCubic.mixedGram ∧
    gramPart norm R b0 b3 1 3 + gramPart norm R b3 b0 1 3 ≠ 0 := by
  have h : gramPart norm R b1 b1 1 3 = HirzebruchTwoCubic.mixedGram := by
    unfold gramPart HirzebruchTwoCubic.mixedGram
    novikov_arithmetic
  refine ⟨h, fun hz ↦ HirzebruchTwoCubic.mixedGram_ne_zero ?_⟩
  have hs := symplectic_double 1 3
  rw [add_right_comm, hz, zero_add, h] at hs
  exact hs

/-- The mixed terms in the quartic unit equation cancel after summation. -/
theorem mixed_unit (i : Fin 4) : unitPart R T b1 b1 i = 0 := by
  unfold unitPart
  fin_cases i <;> novikov_arithmetic

/-- The next normalized commutator predicts the diagonal from the interior
product of the exceptional change of frame and the exceptional cubic. -/
theorem double_diagonal (i : Fin 4) :
    2 * R 3 i i b3 = ∑ k, if i = k then 0 else
      (∑ t, P i t b1 * Q t k b0) * R 3 k i b1 := by
  fin_cases i <;> novikov_arithmetic

/-- The predicted cubic is nonzero on the first exceptional endpoint. -/
theorem double_diagonal_witness :
    R 3 1 1 b3 = HirzebruchTwoCubic.diagonal ∧ R 3 1 1 b3 ≠ 0 := by
  have hv : R 3 1 1 b3 = HirzebruchTwoCubic.diagonal := by
    unfold HirzebruchTwoCubic.diagonal
    novikov_arithmetic
  exact ⟨hv, hv ▸ HirzebruchTwoCubic.diagonal_ne_zero⟩

set_option maxHeartbeats 1500000 in
/-- The three ordered contractions for this submitted genus-two tensor. -/
theorem double_separating {C : StableCurveCohomology Coefficient}
    {Z : ∀ l V, [Fintype V] → StrataRealization C l V}
    (G : GiventalSmallSplits.Geometry Z) (H : PrimitiveNovikovWindow.UnitGeometry G)
    (J : PrimitiveNovikovWindow.GenusTwoGeometry G) :
    type_of% (HirzebruchTwoCubic.separating_double (surfaceGenusTwoSewing G H J)) := by
  -- Infer the pullback independently before comparing the two tensor types.
  have pullback := HirzebruchTwoCubic.separating_double (surfaceGenusTwoSewing G H J)
  exact pullback

/-- The zero-curve eigenvalues recover the four tangent sums. -/
theorem eigen_initial (i : Fin 4) : eigen i b0 = SurfaceFrames.OneBlowup.request.tangentSum i := by
  fin_cases i <;> novikov_arithmetic

/-- Every loop coefficient at the zero curve is fixed by the classical Bernoulli series. -/
theorem bernoulli_initial (k : ℕ) (hk : k ≤ 3) (i j : Fin 4) :
    R k i j b0 = GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j := by
  by_cases hij : i = j
  · subst j
    simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_eq]
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ClassicalBernoulliLoop.constant_entry]
      fin_cases i <;> novikov_arithmetic
    · rw [ClassicalBernoulliLoop.linear_entry]
      fin_cases i <;>
        simp only [X, EllipticClassicalDiagonal.diagonal, EquivariantCalibrationReplay.request] <;>
        novikov_arithmetic
    · rw [ClassicalBernoulliLoop.quadratic_entry]
      fin_cases i <;>
        simp only [X, EllipticClassicalDiagonal.diagonal, EquivariantCalibrationReplay.request] <;>
        novikov_arithmetic
    · rw [GenusTwoClassicalCubic.cubic_entry]
      fin_cases i <;>
        simp [X, EllipticClassicalDiagonal.diagonal, EquivariantCalibrationReplay.request,
          GenusTwoClassicalCubic.cubicLog, ClassicalBernoulliLoop.logWeight_three,
          EllipticClassicalDiagonal.tangent, CurveConventionCertificate.character,
          CurveFrames.OneBlowup.request, ← sub_eq_add_neg, show -x + y = y - x by ring] <;> novikov_arithmetic
  · simp only [GiventalJet.matrixCoeff, ClassicalBernoulliLoop.matrix, diagonal_apply_ne _ hij,
      map_zero]
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    all_goals fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | rfl

private theorem eigen1 (i : Fin 4) : eigen i b1 = ![0, y / (x-y), 0, -x / (x-y)] i := by
  fin_cases i <;> novikov_arithmetic

private theorem eigen2 (i : Fin 4) : eigen i b2 = ![-2 / y, 2 / y, -2 / x, 2 / x] i := by
  fin_cases i <;> novikov_arithmetic

private theorem eigen3 (i : Fin 4) :
    eigen i b3 = ![0, -(x*y) / (x-y)^3, 0, x*y / (x-y)^3] i := by
  fin_cases i <;> novikov_arithmetic

private theorem conn0 (i j : Fin 4) : connection i j b0 = 0 := by
  rw [connection, splits0]
  simp only [energy0, Nat.cast_zero, zero_mul, Finset.sum_const_zero]

private theorem conn1 (i j : Fin 4) :
    connection i j b1 = !![0, 0, 0, 0; 0, y / (x-y)^2, 0, -y / (x-y)^2;
      0, 0, 0, 0; 0, -x / (x-y)^2, 0, x / (x-y)^2] i j := by
  fin_cases i <;> fin_cases j <;> novikov_arithmetic

private theorem conn2 (i j : Fin 4) :
    connection i j b2 = !![2 / y^2, -2 / y^2, 0, 0; -2 / y^2, 2 / y^2, 0, 0;
      0, 0, 2 / x^2, -2 / x^2; 0, 0, -2 / x^2, 2 / x^2] i j := by
  fin_cases i <;> fin_cases j <;> novikov_arithmetic

private theorem conn3 (i j : Fin 4) :
    connection i j b3 = !![0, 0, 0, 0; 0, -(y^2+3*x*y) / (x-y)^4, 0, (y^2+3*x*y) / (x-y)^4;
      0, 0, 0, 0; 0, (3*x*y+x^2) / (x-y)^4, 0, -(3*x*y+x^2) / (x-y)^4] i j := by
  fin_cases i <;> fin_cases j <;> novikov_arithmetic

private theorem simple (i j : Fin 4) (h : i ≠ j) : eigen i b0 ≠ eigen j b0 := by
  rw [eigen_initial, eigen_initial]
  intro he
  have hg := SemisimpleCalibration.gap_ne_zero X 0 i j h
  apply hg
  unfold SemisimpleCalibration.gap
  change (SurfaceFrames.OneBlowup.request.tangentSum i -
    SurfaceFrames.OneBlowup.request.tangentSum j) / _ = 0
  rw [he, sub_self, zero_div]

/-- The normalized equation at every retained curve, up to the cubic loop. -/
theorem normalized_connection (b : X.Curve) (hb : b ∈ D.bounded 2)
    (k : Fin 3) (i j : Fin 4) :
    (∑ p ∈ D.splittings b, (eigen i p.1 - eigen j p.1) * R (k.val + 1) i j p.2) =
      HirzebruchTwoTransport.covariant connection R k.val i j b := by
  rw [bounded_frame] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    fin_cases i <;> fin_cases j <;>
    simp only [HirzebruchTwoTransport.covariant, splits0, splits1, splits2, splits3,
      eigen_initial, eigen1, eigen2, eigen3, conn0, conn1, conn2, conn3] <;> novikov_arithmetic

/-- Vanishing diagonal of the next commutator, without a fourth loop term. -/
theorem normalized_diagonal (b : X.Curve) (hb : b ∈ D.bounded 2) (i : Fin 4) :
    HirzebruchTwoTransport.covariant connection R 3 i i b = 0 := by
  rw [bounded_frame] at hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp only [HirzebruchTwoTransport.covariant, splits0, splits1, splits2, splits3,
      conn0, conn1, conn2, conn3] <;> novikov_arithmetic

/-- The supplied frame and Bernoulli series determine the loop through
order three. No fourth-order matrix is prescribed. -/
theorem unique_loop (Y : ℕ → Matrix (Fin 4) (Fin 4) Series)
    (hy : HirzebruchTwoTransport.Connection connection eigen Y)
    (hd : HirzebruchTwoTransport.Diagonal connection Y)
    (hy0 : ∀ k ≤ 3, ∀ i j, Y k i j 0 =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j)
    (hn : ∀ b ∈ D.bounded 2, ∀ i j, Y 0 i j b = if b = 0 ∧ i = j then 1 else 0)
    (b : X.Curve) (hb : b ∈ D.bounded 2) (k : ℕ) (hk : k ≤ 3) (i j : Fin 4) :
    R k i j b = Y k i j b :=
  HirzebruchTwoTransport.unique connection eigen R Y conn0 simple
    normalized_connection normalized_diagonal hy hd
    (fun n h u v ↦ (bernoulli_initial n h u v).trans (hy0 n h u v).symm)
    (fun c h u v ↦ (certified.normalized c h u v).trans (hn c h u v).symm)
    b hb k hk i j

section
variable {Y : ℕ → Matrix (Fin 4) (Fin 4) Series} {U : ℕ → Fin 4 → Series}
    (other : GiventalNovikovJet.Certified D 2 3 norm inverseNorm Y U)
    (hy : HirzebruchTwoTransport.Connection connection eigen Y)
    (hd : HirzebruchTwoTransport.Diagonal connection Y)
    (hy0 : ∀ k ≤ 3, ∀ i j, Y k i j 0 =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j)

include other hy hd hy0

/-- The normalized loop and flat unit fix the quartic translation throughout
the full energy-two window. The competing jet supplies its own normalization. -/
theorem unique_translation (b : X.Curve) (hb : b ∈ D.bounded 2)
    (k : ℕ) (hk : k ≤ 4) (i : Fin 4) : T k i b = U k i b :=
  HirzebruchTwoTransport.translation_of_loop certified other
    (unique_loop Y hy hd hy0 other.normalized) b hb k hk i

/-- On the fixed moving frame, any certified solution gives the same
class-valued multilinear map through dimension three, including at 2E. -/
theorem unique_tensor (b : X.Curve) (hb : b ∈ D.bounded 2)
    {C : StableCurveCohomology Coefficient} {S : Type} [Fintype S] {genus : ℕ}
    (st : StableArity genus S) (h3 : StableArity.dimension genus S ≤ 3)
    (Z : StrataRealization C genus S) :
    frameCertified.flatTensor certified b hb genus Z =
      frameCertified.flatTensor other b hb genus Z := by
  have equal := HirzebruchTwoTransport.flatTensor_of_loop certified other
    (unique_loop Y hy hd hy0 other.normalized) frameCertified b hb st h3 Z
  exact equal

end

/-- The inverse metric and the flat insertion both move in the exceptional direction.
The interior term uses their order-one coefficients at the same projector. -/
theorem marked_scalar_entry (j : Fin 4) :
    HirzebruchTwoMarkedScalar.entry P inverseNorm j = ![-1, 0, -3 * (x + y), 0] j := by
  change (∑ i, (inverseNorm i b0 * P i j b3 + inverseNorm i b1 * P i j b1 +
    inverseNorm i b3 * P i j b0)) = _
  fin_cases j <;> novikov_arithmetic

/-- The codimension-zero part of the submitted genus-two packet at 2E on an
arbitrary flat state, before inserting any cotangent class or integrating. -/
theorem marked_scalar {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 2 (Fin 1)) (D₀ : ConnectedDegreeZero C)
    (hfund : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental 2 (Fin 1) (GenusTwoLocalizationClass.stable 1))) = 1)
    (a : Fin 4 → Coefficient) :
    D₀.scalar 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
      (frameCertified.flatTensor certified ![2, 0] HirzebruchTwoWindow.double_mem 2 Z
        (fun _ ↦ a)) = -a 0 - 3 * (x + y) * a 2 :=
  HirzebruchTwoMarkedScalar.scalar_of_entries certified frameCertified Z D₀ hfund marked_scalar_entry a

/-- All four marked divisor weights. The triple products keep the three
allocations with two primitive exceptional coefficients. -/
theorem marked_linear_entry (j d : Fin 4) :
    HirzebruchTwoMarkedWeights.entry P inverseNorm R T j d =
      HirzebruchTwoMarkedWeights.weights (Pi.single j 1) d := by
  have hd : (![2, 0] : X.Curve) = b3 := rfl
  have he : (![1, 0] : X.Curve) = b1 := rfl
  have hz : (0 : X.Curve) = b0 := rfl
  fin_cases d <;> fin_cases j <;>
    simp +decide only [HirzebruchTwoMarkedWeights.entry, HirzebruchTwoWindow.triple, hd, he, hz,
      HirzebruchTwoMarkedWeights.weights, HirzebruchTwoMarkedWeights.loopWeight, Pi.single_apply,
      ↓reduceIte] <;>
    novikov_arithmetic

section Marked
variable {N : ℕ} {Y : ℕ → Matrix (Fin 4) (Fin 4) Series} {U : ℕ → Fin 4 → Series}
    (other : GiventalNovikovJet.Certified D 2 N norm inverseNorm Y U) (hn : 3 ≤ N)
    (hy : HirzebruchTwoTransport.Connection connection eigen Y)
    (hd : HirzebruchTwoTransport.Diagonal connection Y)
    (hy0 : ∀ k ≤ 3, ∀ i j, Y k i j 0 =
      GiventalJet.matrixCoeff (ClassicalBernoulliLoop.matrix X) k i j)
    (b : X.Curve) (hb : b ∈ D.bounded 2) {C : StableCurveCohomology Coefficient}
    (Z : StrataRealization C 2 (Fin 1)) (a : Fin 1 → Fin 4 → Coefficient)

include other hn hy hd hy0

/-- At each retained curve the submitted one-marked genus-two ancestor
agrees with any such normalized solution modulo degree four. -/
theorem marked_mod_top :
    ((C.H 2 (Fin 1)).degree 4).mkQ (frameCertified.flatTensor certified b hb 2 Z a) =
      ((C.H 2 (Fin 1)).degree 4).mkQ (frameCertified.flatTensor other b hb 2 Z a) :=
  HirzebruchTwoTransport.marked_mod_top frameCertified certified other hn
    conn0 simple normalized_connection normalized_diagonal hy hd
    (fun n h i j ↦ (bernoulli_initial n h i j).trans (hy0 n h i j).symm) b hb Z a

/-- A positive cotangent power removes the top-degree ambiguity in the
ancestor class before integration or the addition of stable-map tails. -/
theorem marked_mul_psi (ψ : PsiClasses C) (r : ℕ) (hr : 0 < r) :
    frameCertified.flatTensor certified b hb 2 Z a *
        ψ.monomial 2 _ (GenusTwoLocalizationClass.stable 1) (fun _ ↦ r) =
      frameCertified.flatTensor other b hb 2 Z a *
        ψ.monomial 2 _ (GenusTwoLocalizationClass.stable 1) (fun _ ↦ r) :=
  HirzebruchTwoTransport.marked_mul_psi frameCertified certified other hn
    conn0 simple normalized_connection normalized_diagonal hy hd
    (fun n h i j ↦ (bernoulli_initial n h i j).trans (hy0 n h i j).symm) b hb Z a ψ r hr

/-- Only the final tail needs untested primary coefficients at zero and E.
The equality holds before integration at every positive power. -/
theorem marked_completion (ψ : PsiClasses C) (v : Fin 4 → Coefficient) (r : ℕ) (hr : 0 < r) :
    HirzebruchTwoMarkedPacket.completed frameCertified certified Z ψ v r
        (HirzebruchTwoMarkedPacket.tail frameCertified other Z v (r-1)) =
      HirzebruchTwoMarkedPacket.full frameCertified other Z ψ v r :=
  HirzebruchTwoMarkedPacket.completed_eq_full frameCertified other Z ψ v certified hn
    conn0 simple normalized_connection normalized_diagonal hy hd
    (fun n h i j ↦ (bernoulli_initial n h i j).trans (hy0 n h i j).symm) r hr

/-- The completed expression evaluates the stable graph recursion at
the exact exceptional double. Virtual localization is a separate step. -/
theorem marked_descendant (ψ : PsiClasses C) (I : StableCurveIntegration C)
    (enough : StableArity.dimension 2 (Fin 1) ≤ N)
    (v : Fin 4 → Coefficient) (r : ℕ) (hr : 0 < r) :
    I.integrate 2 (Fin 1) (GenusTwoLocalizationClass.stable 1)
        (HirzebruchTwoMarkedPacket.completed frameCertified certified Z ψ v r
          (HirzebruchTwoMarkedPacket.tail frameCertified other Z v (r-1))) =
      PacketDescendant.descendant frameCertified other (GenusTwoLocalizationClass.stable 1)
        Z ψ I HirzebruchTwoWindow.allCalibration enough ![2, 0] HirzebruchTwoWindow.double_mem
        (fun _ ↦ r) (fun _ ↦ v) :=
  HirzebruchTwoMarkedPacket.integrate_completed frameCertified other Z ψ v certified hn
    conn0 simple normalized_connection normalized_diagonal hy hd
    (fun n h i j ↦ (bernoulli_initial n h i j).trans (hy0 n h i j).symm) I enough r hr

end Marked
"""


SERIES_COEFFICIENTS = """private theorem neg_coeff (a : Series) (b : X.Curve) : (-a) b = -a b := rfl

private theorem two_coeff (b : X.Curve) : (2 : Series) b = if b = 0 then 2 else 0 := by
  have h : (2 : Series) = 1 + 1 := by norm_num
  rw [h, HirzebruchTwoWindow.TwoMarked.add_coeff, GiventalNovikovJet.coeff_one]
  split <;> norm_num

"""

QUADRATIC = SERIES_COEFFICIENTS + """local macro "quadratic_arithmetic" : tactic => `(tactic|
  (simp +decide only [HirzebruchTwoMarkedJetQuadratic.entry, HirzebruchTwoMarkedContraction.count,
      HirzebruchTwoMarkedContraction.colorSum, HirzebruchTwoMarkedJetQuadratic.twice,
      HirzebruchTwoMarkedQuadraticWeights.weights, GenusTwoClassicalQuadratic.profiles,
      Matrix.cons_val, Fin.reduceFinMk, Pi.single_apply, ↓reduceIte, Matrix.mulVec,
      dotProduct, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, pow_two, neg_mul,
      two_coeff, HirzebruchTwoWindow.TwoMarked.mul_double, HirzebruchTwoWindow.TwoMarked.mul_first,
      HirzebruchTwoWindow.TwoMarked.mul_constant, HirzebruchTwoWindow.TwoMarked.add_coeff,
      HirzebruchTwoWindow.TwoMarked.sub_coeff, neg_coeff]
   simp only [show (![2, 0] : X.Curve) = b3 from rfl, show (![1, 0] : X.Curve) = b1 from rfl,
     show (0 : X.Curve) = b0 from rfl]
   novikov_arithmetic))

"""


def quadratic_source():
    """Split the 17 independent columns into separate kernel declarations."""
    columns = "".join(f"""private theorem marked_column_{d} (j : Fin 4) :
    HirzebruchTwoMarkedJetQuadratic.entry P inverseNorm R T j {d} =
      HirzebruchTwoMarkedQuadraticWeights.weights (Pi.single j 1) {d} := by
  fin_cases j <;> quadratic_arithmetic

""" for d in range(17))
    return QUADRATIC + columns + """/-- All seventeen quadratic columns on each original surface insertion.
All factors are multiplied in the full exceptional ray before extracting 2E. -/
theorem marked_quadratic_entry (j : Fin 4) (d : Fin 17) :
    HirzebruchTwoMarkedJetQuadratic.entry P inverseNorm R T j d =
      HirzebruchTwoMarkedQuadraticWeights.weights (Pi.single j 1) d := by
  fin_cases d
""" + "".join(f"  · exact marked_column_{d} j\n" for d in range(17)) + "\n"


def certificate_source(raw, *, producer=None):
    """Use the generic jet and moving-frame checker with factored character denominators."""
    report = check_native(raw, producer=producer)
    held = exchange.jet.decode(raw)

    def arithmetic(header, simps):
        proofs, lemmas = factor_proofs(header, report, held)
        transport = ["eigen", "connection", "SurfaceFrames.OneBlowup.request",
                     "energy0", "energy1", "energy2", "energy3"]
        return [*proofs, CONNECTION, 'local macro "novikov_arithmetic" : tactic => `(tactic|',
                "  (simp +decide [" + ", ".join(transport + simps + lemmas) + "] <;>",
                "   (try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero]) <;> ring_nf <;>",
                "   (try field_simp [x_ne_zero, y_ne_zero, x_sub_y_ne_zero, y_sub_x_ne_zero, "
                "neg_x_add_y_ne_zero, neg_y_add_x_ne_zero]) <;> ring))", ""]

    source, ns = exchange.lean_source(report, raw, arithmetic=arithmetic)
    ending = f"end\nend {ns}\n"
    if not source.endswith(ending):
        raise ValueError("Missing the Novikov certificate namespace")
    audits = "".join(f"#print axioms {ns}.{name}\n" for name in AUDITS)
    return ("import AxiomaticGW.GKM.Fixtures.HirzebruchTwoCubic\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTensor\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedPacket\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedScalar\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedWeights\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedJetQuadratic\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedQuadraticWeights\n"
            "import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairContraction\n"
            "import AxiomaticGW.GKM.Fixtures.PrimitiveCubicComparison\n"
            "import AxiomaticGW.GKM.Fixtures.SemisimpleCalibration\n" +
            source.removesuffix(ending) + BINDING + quadratic_source() + audits + ending, ns)


def prepare(raw, *, producer=None, calibration_sha256=None):
    """Prepare a proof and an audit list bound to the held archive."""
    digest = exchange.jet.sha(raw)
    if calibration_sha256 is not None and digest != calibration_sha256:
        raise ValueError("Wrong calibration digest")
    source, ns = certificate_source(raw, producer=producer)
    held = exchange.jet.decode(raw)
    receipt = {"target": "X1", "calibration_sha256": digest, "classes": held["request"]["classes"],
               "provenance": held["provenance"], **{name: ns + "." + name for name in AUDITS}}
    return source, [(ns, (*exchange.audited_theorems(ORDER), *AUDITS))], receipt


def replay(raw, output, **kwargs):
    """Publish the generated Lean certificate only after a successful kernel replay."""
    source, audits, receipt = prepare(raw, **kwargs)
    with tempfile.TemporaryDirectory(prefix="gkm-hirzebruch-cubic-") as tmp:
        verify_stage(Path(tmp), "HirzebruchCubic", source, audits)
    output.write_text(source, encoding="utf-8")
    return dict(receipt, lean_sha256=exchange.jet.sha(source.encode()),
                kernel_checked=[ns + "." + name for ns, names in audits for name in names])
