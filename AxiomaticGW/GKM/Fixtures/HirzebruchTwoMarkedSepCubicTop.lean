/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedSepCubicWeights
import AxiomaticGW.GKM.Fixtures.HirzebruchTwoMarkedLoopCubicWeights

/-! # Top classes on the marked elliptic component

The normalization of the raw loop carries the retained marking and the
node cotangent. A cotangent on the trivalent tail vanishes. The restriction
of κ₁ to that same boundary comes from the elliptic tail alone.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicTop

open EquivariantCoefficients (Coefficient)
open EllipticPairVolumes (ellipticBoundary Geometry)
open HirzebruchTwoMarkedSepCubicFrame (topSource topColumn)
open HirzebruchTwoMarkedSepCubicWeights (top center)
open HirzebruchTwoMarkedNodeQuadraticHodge (marked)
open HirzebruchTwoMarkedLoopCubicWeights (single_sum)
open PsiBoundaryExpansion (tailPush tailLabels tailMainStable tailStable newPsi_mul_tailPush
  psi_self_mul_tailPush forget_mul_tailPush)
open TautologicalStratum (fundamental kappaGenerator oneVertex)
open LoopSeparatingGysin (markedStable separatingPush)
open GenusOnePsi (stableArity)
open GenusTwoClassicalCubicRows (columns)
open StrataModule (basis)
open scoped TensorProduct

local notation "M" => Option (Fin 1)
local notation "m" => markedStable
local notation "s" => stableArity
local notation "l" => StableArity.double_option_iff.mpr markedStable

private def attach (x : TautologicalStratum 1 (Fin 1)) : TautologicalStratum 1 M :=
  ((x.relabel (Equiv.optionSubtypeNe 0).symm).separating
    (fundamental 0 _ tailStable)).relabel (tailLabels 0)

private def leg (i : M) (x : TautologicalStratum 1 M) : TautologicalStratum 1 M :=
  x.addLegPsi (Pi.single i 1)

/-- The thirteen terms needed in the Hodge and flag products. -/
private def source : Fin 13 → TautologicalStratum 1 M :=
  let e := fundamental 1 _ m
  let k := kappaGenerator 1 _ m 1
  let t := (fundamental 0 _ l).nonseparating
  ![kappaGenerator 1 _ m 2, oneVertex 1 _ m (Finsupp.single 1 2) 0,
    leg none k, leg (some 0) k, leg none (leg none e), leg (some 0) (leg (some 0) e),
    leg (some 0) (leg none e), (kappaGenerator 0 _ l 1).nonseparating,
    leg none t, leg (some 0) t,
    attach (kappaGenerator 1 _ s 1), attach ((fundamental 1 _ s).addLegPsi (Pi.single 0 1)),
    attach (fundamental 0 _ (StableArity.double_option_iff.mpr s)).nonseparating]

private def row : Fin 13 → Fin 19 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 17]
private def target : Fin 13 → Fin 49 := ![10, 11, 14, 13, 19, 17, 18, 35, 39, 38, 20, 21, 42]

set_option maxRecDepth 12000 in
private theorem source_eq : ∀ i, source i = topSource (row i) := by
  simp only [source, topSource, kappaGenerator, EllipticPairTopFrame.single_eq,
    ← EllipticPairTopFrame.columns_eq, EllipticPairTopFrame.representative]
  decide +kernel

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    {U : ForgetfulPushforward C I} {S : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} {P : PsiClasses C}
    {A : ∀ g T, [Fintype T] → StrataRealization C g T}
    (L : GiventalKappaRealization.Laws A U S N P)

attribute [local instance] strataRealizationModule

local notation "Z" => A 2 (Fin 1)
local notation "col" j:max => StrataRealization.map (A 2 (Fin 1)) (basis (columns j))

local notation "ψ" => P.psi 1 _ m
local notation "κ" => P.kappa U 1 _ m
local notation "val" x:max => StrataRealization.map (A 1 _) (basis x)

private def value (U : ForgetfulPushforward C I) (S : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) : Fin 13 → C.H 1 M :=
  ![P.kappa U 1 _ m 2, P.kappa U 1 _ m 1 ^ 2,
    P.kappa U 1 _ m 1 * P.psi 1 _ m none, P.kappa U 1 _ m 1 * P.psi 1 _ m (some 0),
    P.psi 1 _ m none ^ 2, P.psi 1 _ m (some 0) ^ 2, P.psi 1 _ m none * P.psi 1 _ m (some 0),
    N.push 0 _ m (P.kappa U 0 _ l 1),
    N.push 0 _ m 1 * P.psi 1 _ m none, N.push 0 _ m 1 * P.psi 1 _ m (some 0),
    tailPush S s 0 (P.kappa U 1 _ s 1), tailPush S s 0 (P.psi 1 _ s 0),
    tailPush S s 0 (N.push 0 _ s 1)]

include L

private theorem map_attach (x : TautologicalStratum 1 (Fin 1)) :
    val (attach x) = tailPush S s 0 (val x) := by
  rw [attach, L.relabel 1 _ _ ((tailMainStable s 0).separating tailStable) (StableArity.option s),
    L.separating 1 0 _ _ (tailMainStable s 0) tailStable, L.one,
    L.relabel 1 _ _ s (tailMainStable s 0)]
  rfl

private theorem map_kappa {g : ℕ} {T : Type} [Fintype T] (h : StableArity g T) (r : ℕ+) :
    (A g T).map (basis (kappaGenerator g _ h r)) = P.kappa U g _ h r.val :=
  (A g T).map_kappaGenerator (A g (Option T)) U P h r
    ((L.corolla _ _ _).kappaGenerator r) (L.leg _ _ _) (L.one _ _ _)

private theorem map_square :
    val (oneVertex 1 _ m (Finsupp.single 1 2) 0) = κ 1 ^ 2 := by
  rw [StrataRealization.map_decorated_corolla (A 1) U P (L.corolla 1) (L.leg 1) (L.one 1)
    N L.square L.psiForget L.tail L.sectionLaw m, Pi.zero_def, P.monomial_zero, one_mul,
    Finsupp.prod_single_index (h := fun (j : ℕ+) (n : ℕ) ↦ κ j.val ^ n) (pow_zero _)]
  rfl

private theorem map_source (i : Fin 13) : val (source i) = value U S N P i := by
  fin_cases i <;> simp only [source, value, Fin.reduceFinMk, Matrix.cons_val, leg, map_attach L,
    L.nonseparating 0 _ m _, L.nonseparating 0 _ s _,
    (A 1 M).map_addLegPsi_one P m (L.leg 1 M m),
    (A 1 (Fin 1)).map_addLegPsi_one P s (L.leg 1 _ s), map_kappa L, map_square L, L.one,
    one_mul, pow_two] <;> rfl

private theorem image (i : Fin 13) :
    separatingPush S (value U S N P i ⊗ₜ[Coefficient] 1) = col (target i) := by
  have h : ∀ j, topColumn (row j) = Sum.inl (target j) := by decide
  rw [← map_source L, source_eq, HirzebruchTwoMarkedSepCubicFrame.top L, h]
  rfl

variable (G : Geometry U S N P)
include G

omit L in
private theorem tail_kappa :
    κ 1 * tailPush S s 0 1 = tailPush S s 0 (P.kappa U 1 _ s 1) := by
  have h := G.Q.forget_kappa N P G.K G.hK G.T 1 _ s 1
  rw [sub_eq_iff_eq_add.mp h.symm, add_mul, pow_one, newPsi_mul_tailPush,
    forget_mul_tailPush S G.T, mul_one, add_zero]

/-- The two ways a divisor can occur on the first elliptic leaf of
the trivalent marked rational center. -/
theorem center_eq (q v : Coefficient) :
    (∑ d, center q v d • col d) =
      separatingPush S ((tailPush S s 0
        (q • (12 : Coefficient) • ellipticBoundary N s + (-v) • P.psi 1 _ s 0)) ⊗ₜ[Coefficient]
          1) := by
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  have h₁ := image L 10
  have h₂ := image L 11
  have h₃ := image L 12
  simp only [target, value, Matrix.cons_val] at h₁ h₂ h₃
  have h : (12 : Coefficient) • ellipticBoundary N s =
      P.kappa U 1 _ s 1 - P.psi 1 _ s 0 + (1/2 : Coefficient) • N.push 0 _ s 1 := by
    rw [G.laws.kappa, sub_self, zero_add, ellipticBoundary, smul_smul,
      show (12 : Coefficient) * (1 / 24) = 1/2 by norm_num]
  simp only [center, Pi.add_apply, add_smul, Finset.sum_add_distrib, single_sum,
    h, map_add, map_sub, map_smul, TensorProduct.add_tmul, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', h₁, h₂, h₃]
  module

/-- Degree two on the marked side and the unit on the other. Each
Hodge term is expanded before the separating pushforward. -/
theorem top_eq (a k n b o t c d : Coefficient) :
    (∑ j, top a k n b o t c d j • col j) =
      let H := (12 : Coefficient) • ellipticBoundary N m
      separatingPush S ((a • κ 2 + k • (κ 1 * ψ none) + n • (ψ none ^ 2) +
        b • (ψ none * ψ (some 0)) + o • (ψ (some 0) ^ 2) + t • (H * κ 1) +
        c • (H * ψ none) + d • (H * ψ (some 0))) ⊗ₜ[Coefficient] 1) := by
  letI : Algebra ℕ Coefficient := Semiring.toNatAlgebra
  letI : Algebra ℤ Coefficient := Ring.toIntAlgebra _
  have h₀ := image L 0
  have h₁ := image L 1
  have h₂ := image L 2
  have h₃ := image L 3
  have h₄ := image L 4
  have h₅ := image L 5
  have h₆ := image L 6
  have h₇ := image L 7
  have h₈ := image L 8
  have h₉ := image L 9
  have h₁₀ := image L 10
  simp only [target, value, Matrix.cons_val] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  dsimp only
  rw [mul_comm ((12 : Coefficient) • ellipticBoundary N m) (κ 1)]
  simp only [top, Pi.add_apply, add_smul, Finset.sum_add_distrib, single_sum,
    marked G, add_mul, sub_mul, smul_mul_assoc,
    mul_add, mul_sub, mul_smul_comm, mul_comm (tailPush S s 0 1) (ψ none),
    mul_comm (tailPush S s 0 1) (ψ (some 0)), mul_comm (ψ (some 0)) (ψ none),
    ← pow_two, L.loopForget.kappa_mul_push P S L.baseChange 0 _ m 1 1, mul_one, tail_kappa G,
    psi_self_mul_tailPush, newPsi_mul_tailPush, add_zero, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_add, map_sub, map_smul,
    h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]
  module

end AxiomaticGW.GKM.HirzebruchTwoMarkedSepCubicTop
