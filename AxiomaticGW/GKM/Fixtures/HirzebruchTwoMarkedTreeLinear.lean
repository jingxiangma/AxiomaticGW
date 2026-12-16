/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDegree
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedDivisors
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedTrees

/-! # The seven tree contributions in codimension one

The linear part consists of the classical projector times the fundamental
flag moment, and the first flag correction times the classical Euler factor.
The latter cancels the normalization at the retained vertex.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedTreeLinear

open EquivariantCoefficients (Coefficient)
open EquivariantCalibrationReplay (request accepted)
open EllipticClassicalDiagonal (diagonal)
open GenusTwoLocalizationClass (stable)
open HirzebruchTwoMarkedDegree (part part_eq)
open HirzebruchTwoMarkedDoubleCover (near halfWeight)
open HirzebruchTwoMarkedTrees (trees layer layer_degree)
open HirzebruchTwoMarkedSum (moment)
open HirzebruchTwoMarkedKappa (centerLayer leafLayer)
open HirzebruchTwoWindow (wallWeight transverse pointEuler pointEuler_near)
open LoopSeparatingGysin (loopPush separatingPush)
open MarkedProjectorDegrees (homogeneous)
open PrimitiveCubicMarkedStrata (classicalPart projector)
open TautologicalStratum (boundedStrata mem_boundedStrata fundamental)
open StrataModule (basis)
open AdmcyclesHodgeStrataCandidates
open scoped TensorProduct

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "st" => stable 1

/-- Coefficient of the cotangent line from the smoothing flags alone. -/
def psiCoeff (r : Bool) : Fin 7 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  ![0, 1 / (w / 2), 0, 1 / w, 1 / w, 0, 4 / w ^ 2]

/-- Coefficient of the first κ class from the smoothing flags alone. -/
def kappaCoeff (r : Bool) : Fin 7 → Coefficient :=
  let w := (wallWeight r : Coefficient)
  ![1 / (w / 2) ^ 2, 0, 1 / w ^ 2, 0, 0, 10 / w ^ 3, 1 / w ^ 2]

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {P : PsiClasses C}
    {F : CurveClassCohFT Coefficient (Fin 4 → Coefficient) (X).Curve (X).effective C}
    (G : PrimitiveCubicRealization.Geometry X F P I)

local notation "U" => G.elliptic.forget
local notation "ψ" => P.psi 2 _ st 0
local notation "κ" => P.kappa U 2 _ st 1

/-- The fundamental flag coefficient in every tree slot. -/
theorem layer_zero (r : Bool) (i : Fin 7) :
    layer U P r i 0 = moment r (i.castAdd 8) • (1 : C.H 2 (Fin 1)) := by
  have hc : centerLayer U P 0 = 18 := by
    simp only [centerLayer, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, G.dilaton]
    norm_num
  have hl : leafLayer U P 0 = 4 := by
    simp only [leafLayer, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, G.dilaton]
    norm_num
  fin_cases i <;> simp +decide [layer, moment, halfWeight, G.dilaton, hc, hl,
    Algebra.smul_def, div_eq_mul_inv, inv_pow, map_ofNat] <;> ring

/-- The first flag correction, including the two section terms in slot five. -/
theorem layer_one (r : Bool) (i : Fin 7) :
    layer U P r i 1 = psiCoeff r i • ψ + kappaCoeff r i • κ := by
  have hc : centerLayer U P 1 = (10 : Coefficient) • κ := by
    rw [centerLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [G.dilaton, zero_add, nsmul_eq_mul, Nat.reduceAdd, Nat.cast_ofNat]
    rw [Algebra.smul_def, map_ofNat]
    ring
  have hl : leafLayer U P 1 = (4 : Coefficient) • ψ + κ := by
    rw [leafLayer, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [G.dilaton, pow_zero, pow_one, zero_add, Algebra.smul_def, map_ofNat]
    ring
  fin_cases i <;> simp +decide [layer, psiCoeff, kappaCoeff, halfWeight, hc, hl,
    Algebra.smul_def, div_eq_mul_inv, ← inv_pow, map_ofNat] <;> ring

private theorem part_product (j : Fin 4) (Z : StrataRealization C 2 (Fin 1))
    (n : ℕ) (z : C.H 2 (Fin 1)) (hz : z ∈ (C.H 2 (Fin 1)).degree n) :
    part 1 (z * classicalPart X j Z (3-n)) =
      if n ≤ 1 then z * homogeneous X j Z (1-n) else 0 := by
  have term (x : TautologicalStratum 2 (Fin 1)) :
      part 1 (z * projector X j x • Z.map (basis x)) =
        if n + x.codimension = 1 then z * projector X j x • Z.map (basis x) else 0 :=
    part_eq 1 (SetLike.mul_mem_graded hz (Submodule.smul_mem _ _ (Z.map_basis_degree x)))
  rw [classicalPart, Finset.mul_sum, map_sum]
  split
  · have frame : (boundedStrata (Fin 1) 2 (1-n)).filter (fun x ↦ x.codimension = 1-n) =
        (boundedStrata (Fin 1) 2 (3-n)).filter (fun x ↦ n + x.codimension = 1) := by
      ext x
      simp only [Finset.mem_filter, mem_boundedStrata]
      omega
    rw [homogeneous, frame, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ term x
  · exact Finset.sum_eq_zero fun x _ ↦ (term x).trans (if_neg (by omega))

variable {A : ∀ g S, [Fintype S] → StrataRealization C g S}
    (L : GiventalKappaRealization.Laws A G.elliptic.forget G.elliptic.sep G.elliptic.irr P)
    (hA : MarkedProjectorComparison.Compatible G (A 2 (Fin 1)))

local notation "Z" => A 2 (Fin 1)
local notation "lp" => loopPush G.elliptic.irr 1
local notation "sp" => separatingPush G.elliptic.sep (1 ⊗ₜ[Coefficient] 1)
local notation "e" => StateSpaceCertificate.Request.euler (request X)

include L hA

theorem constant (j : Fin 4) :
    homogeneous X j Z 0 = e j • (1 : C.H 2 (Fin 1)) := by
  have he := (accepted X).euler_ne_zero j
  rw [(accepted X).euler_eq] at he
  rw [homogeneous, ← MarkedProjectorLow.constant X j G.single.L G.single.Z Z hA]
  change G.single.L.lift (GenusTwoClassicalDivisor.vertex X 2 j
    ((Pi.single j 1 : Fin 4 → Coefficient) j) ⊗ₜ[ℚ]
    G.single.Z.map (basis (fundamental 2 (Fin 1) st))) = _
  rw [MarkedClassicalWeights.lift_basis G.single.L G.single.Z Z hA _
    (by rw [TautologicalStratum.fundamental_codimension]; decide), L.one,
    GenusTwoClassicalDivisor.vertex, Pi.single_eq_same]
  congr 1
  field_simp

theorem divisor (j : Fin 4) :
    homogeneous X j Z 1 =
      e j • diagonal X j • (-ψ + κ + (1/2 : Coefficient) • lp + sp) := by
  rw [homogeneous, ← MarkedProjectorLow.linear X j G.single.L G.single.Z Z hA,
    GenusTwoClassicalDivisor.graph, GenusTwoClassicalDivisor.columns_eq, map_sum]
  have hc (l : Fin 5) : (raw01Degree1Columns l).codimension ≤ 3 :=
    (raw_0_1_degree1ColumnsCodimension l).trans_le (by decide)
  simp only [fun l ↦ MarkedClassicalWeights.lift_basis G.single.L G.single.Z Z hA _ (hc l),
    MarkedProjectorLow.original]
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  let d := e j * diagonal X j
  change -d • (Z).map (basis rawGraph1) + (d • (Z).map (basis rawGraph2) +
    (d/2) • (Z).map (basis rawGraph3) + (d/2) • (Z).map (basis rawGraph4) +
    (d/2) • (Z).map (basis rawGraph5)) = _
  rw [HodgeLoopSeparatingProduct.rawGraph5_eq_rawGraph4, HirzebruchTwoMarkedDivisors.psi L,
    HirzebruchTwoMarkedDivisors.kappa L, HirzebruchTwoMarkedDivisors.loop L,
    HirzebruchTwoMarkedDivisors.separating L]
  rw [add_assoc _ ((d/2) • sp), ← add_smul, add_halves]
  simp only [d, smul_smul, smul_add, smul_neg, neg_smul, ← mul_div_assoc, mul_one]
  abel


/-- The full codimension-one tree class. The loop is ordered before
multiplication by its symmetry factor. The two ordered separating
columns have already been combined. -/
theorem linear (r : Bool) (i : Fin 7) :
    part 1 (HirzebruchTwoMarkedLoci.smooth U P F r i) =
      moment r (i.castAdd 8) • (diagonal X (near r) •
        (-ψ + κ + (1/2 : Coefficient) • lp + sp)) +
        psiCoeff r i • ψ + kappaCoeff r i • κ := by
  have hs := part_eq 1 (HirzebruchTwoMarkedTrees.through_three G L hA r i)
  rw [map_sub, if_neg (by decide), sub_eq_zero] at hs
  have he : e (near r) = (wallWeight r : Coefficient) * transverse r := by
    rw [← pointEuler_near, pointEuler, dif_pos (by cases r <;> decide),
      SurfaceReplay.OneBlowup.accepted.euler_eq]
    cases r <;> rfl
  have hn := (accepted X).euler_ne_zero (near r)
  rw [(accepted X).euler_eq] at hn
  rw [hs, trees, map_smul, map_sum, ← he]
  simp only [fun n ↦ part_product (near r) Z n _ (layer_degree U P r i n)]
  simp +decide only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero,
    Nat.reduceSub, ↓reduceIte]
  rw [constant G L hA, divisor G L hA, layer_zero, layer_one, smul_mul_assoc, one_mul,
    smul_comm (moment r _) (e _), mul_smul_comm, mul_one, ← smul_add, inv_smul_smul₀ hn]
  exact (add_assoc _ _ _).symm

end AxiomaticGW.GKM.HirzebruchTwoMarkedTreeLinear
