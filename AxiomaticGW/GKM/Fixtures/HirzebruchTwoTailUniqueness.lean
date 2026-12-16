/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllOrdinary

/-! # Uniqueness from two primary attaching operators

A supplied family can be compared by checking the primary matrices and
the anticanonical equations instead of submitting an unbounded table.
The equations are hypotheses on the geometric input. We verify them
independently on the localization expressions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open SmallQuantumGeneratorComparison (generator)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "Mat" => Matrix (Fin 4) (Fin 4) Coefficient

variable (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))

/-- The attaching state is raised, the descending state labels the column
and the original two-point power is one less than the calibration order. -/
def tailMatrix (b : SurfaceTarget.Curve X) (n : ℕ) : Mat :=
  Matrix.of fun i j ↦ cal (n+1) b (Pi.single j 1) i

/-- The anticanonical equations restricted to the two positive classes
in the splittings of the exceptional double. -/
structure TailEquations : Prop where
  exceptional (n : ℕ) :
    tailMatrix cal ε (n+1) = cup X * tailMatrix cal ε n - tailMatrix cal ε n * cup X
  twice (n : ℕ) :
    (2 : Coefficient) • tailMatrix cal β (n+1) =
      cup X * tailMatrix cal β n - tailMatrix cal β n * cup X +
        tailMatrix cal ε 0 * tailMatrix cal ε n

private theorem exceptional_matrix (n : ℕ) :
    tailMatrix allCalibration ε n = exceptionalOperator n := by
  funext i j
  rw [tailMatrix, Matrix.of_apply, ← show generator X 0 = ε by decide +kernel,
    allCalibration_generator, GeneratorProjection.calibration_column]
  rfl

private theorem double_matrix (n : ℕ) :
    tailMatrix allCalibration β n = doubleOperator n := by
  funext i j
  rw [tailMatrix, Matrix.of_apply, allCalibration_double, Matrix.col_apply]

/-- The exact localization calibration satisfies both recurrences. -/
theorem tail_equations : TailEquations allCalibration := by
  constructor
  · intro n
    rw [exceptional_matrix, exceptional_matrix]
    funext i j
    simpa only [exceptionalOperator, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
      show energy X 0 = 1 by decide, Nat.cast_one, inv_one, one_mul] using
      PrimitiveEllipticAllPowers.column_recurrence X 0 n j i
  · intro n
    rw [double_matrix, double_matrix, exceptional_matrix, exceptional_matrix, double_recurrence]

/-- The two primary operators determine every positive order on the exceptional ray
within the energy bound. No condition on the ruling or on the zero curve enters. -/
theorem TailEquations.unique (law : TailEquations cal)
    (he : cal 1 ε = calibration 1 ε) (hb : cal 1 β = calibration 1 β) (n : ℕ) :
    cal (n+1) ε = allCalibration (n+1) ε ∧ cal (n+1) β = allCalibration (n+1) β := by
  have first : cal 1 ε = allCalibration 1 ε := he.trans (allCalibration_eq 1 (by decide) ε).symm
  have start : tailMatrix cal ε 0 = tailMatrix allCalibration ε 0 := by
    unfold tailMatrix
    rw [first]
  have matrices : tailMatrix cal ε n = tailMatrix allCalibration ε n ∧
      tailMatrix cal β n = tailMatrix allCalibration β n := by
    induction n with
    | zero =>
      refine ⟨start, ?_⟩
      unfold tailMatrix
      rw [hb, allCalibration_eq 1 (by decide)]
    | succ k ih =>
      constructor
      · rw [law.exceptional, tail_equations.exceptional, ih.1]
      · have same : (2 : Coefficient) • tailMatrix cal β (k+1) =
            (2 : Coefficient) • tailMatrix allCalibration β (k+1) := by
          rw [law.twice, tail_equations.twice, ih.1, ih.2, start]
        exact smul_right_injective Mat (by norm_num : (2 : Coefficient) ≠ 0) same
  have ext (b : SurfaceTarget.Curve X) (h : tailMatrix cal b n = tailMatrix allCalibration b n) :
      cal (n+1) b = allCalibration (n+1) b := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    exact congrFun (congrFun h i) j
  exact ⟨ext ε matrices.1, ext β matrices.2⟩

/-- The lowered coefficients required by `imported_ray` follow from the
same two primary measurements and the anticanonical equations. -/
theorem TailEquations.lowered (law : TailEquations cal)
    (he : cal 1 ε = calibration 1 ε) (hb : cal 1 β = calibration 1 β)
    {C : StableCurveCohomology Coefficient} (B : FixedPointClassInput (accepted X) D₁ C)
    (n : ℕ) (i j : Fin 4) :
    B.inBasis.pairing.form (Pi.single i 1) (cal (n+1) ε (Pi.single j 1)) =
      PrimitiveEllipticAllPowers.toric X 0 n i j ∧
    B.inBasis.pairing.form (Pi.single i 1) (cal (n+1) β (Pi.single j 1)) =
      doubleToric n i j := by
  obtain ⟨h, k⟩ := TailEquations.unique cal law he hb n
  rw [h, k, ← show generator X 0 = ε by decide +kernel, allCalibration_generator,
    GeneratorProjection.calibration_lower, lower_all B]
  exact ⟨rfl, rfl⟩

local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    {C : StableCurveCohomology Coefficient}

/-- For a stable request of any arity covered by the jet, the geometric
recurrences and first two-point operators suffice at all marked powers.
The primary class identifications are still needed at this arity. -/
theorem TailEquations.reduce (law : TailEquations cal)
    (he : cal 1 ε = calibration 1 ε) (hb : cal 1 β = calibration 1 β)
    {V : Type} [Fintype V] [DecidableEq V] {genus n : ℕ}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 n g h R T)
    (F : FixedPointClassInput (accepted X) D₁ C)
    (s : StableArity genus V) (Z : StrataRealization C genus V)
    (ψ : PsiClasses C) (I : StableCurveIntegration C) (hd : StableArity.dimension genus V ≤ n)
    (primary : ∀ b, b = 0 ∨ b = ![1, 0] ∨ b = ![2, 0] → ∀ hb : b ∈ (D₁).bounded 2,
      ∀ i : V → Fin 4, F.family.omega genus V s b (fun j ↦ (request X).restrictions.col (i j)) =
        f.flatTensor jet b hb genus Z (fun j ↦ Pi.single (i j) 1))
    (powers : V → ℕ) (a : V → Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D₁ F.inBasis cal ψ I genus s Finset.univ.toList β powers 0 a =
      PacketDescendant.descendant f jet s Z ψ I allCalibration hd β double_mem powers a :=
  reduce_ray f jet F s Z ψ I hd cal primary (Finset.univ.sup powers)
    (fun k _ i j ↦ (TailEquations.lowered cal law he hb F k i j).1)
    (fun k _ i j ↦ (TailEquations.lowered cal law he hb F k i j).2)
    powers a (fun j ↦ Finset.le_sup (f := powers) (Finset.mem_univ j))

end AxiomaticGW.GKM.HirzebruchTwoWindow
