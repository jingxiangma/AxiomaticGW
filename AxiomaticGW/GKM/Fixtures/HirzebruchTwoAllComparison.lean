/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoAllRecurrence
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoComparison
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoHighQueries

/-! # Full comparison at the exceptional double with one elliptic marking

The first three attaching orders are the measured ones. Higher orders use
the two positive splittings of the same curve. The class comparison works
on arbitrary flat states. Ordinary limits are taken on basis columns only.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow

open EquivariantCoefficients EquivariantCalibrationReplay
open GenusOnePsi (stableArity)
open SmallQuantumGeneratorComparison (generator state)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)

variable {g h u : Fin 4 → NovikovSeries D₁ Coefficient}
    {P Q η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 2 g h R T)
    (native : GeneratorProjection.Native X 0 g h P R)
    {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (Z : StrataRealization C 1 (Fin 1)) (ψ : PsiClasses C)
    (U : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (J : PrimitiveNovikovWindow.EllipticRealization Z ψ U N)
    {S : SeparatingPushforward C I} (G : EllipticPairVolumes.Geometry U S N ψ)
    (trace : ∀ j, doubleTrace P j = 0) (top : ∀ j, doublePsi P R j = 0)
    (lead : Bool → Fin 8 → Coefficient) (ins : Bool → Fin 8 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * leadingDenominator (wallWeight r) i =
      moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, ins r i j = atMark (restriction r j) (restriction (!r) j) i)

/-- Capped ancestor power and the corresponding positive transfers. -/
def rayPacket (a : Fin 4 → Coefficient) (n : ℕ) : C.H 1 (Fin 1) :=
  if hn : n < 4 then doublePacket f jet Z ψ a ⟨n, hn⟩ else highPacket f jet Z ψ a (n-4)

/-- Stabilization of the marked loci at the original power. -/
def rayLoci (a : Fin 4 → Coefficient) (n : ℕ) : C.H 1 (Fin 1) :=
  if hn : n < 4 then doubleLoci U N ψ lead ins a ⟨n, hn⟩
  else higherFromRows U ψ lead ins a ((n-4)+2)

/-- The equivariant value before taking the ordinary limit. -/
def rayValue (n : ℕ) (j : Fin 4) : Coefficient :=
  if hn : n < 4 then equivariantValue ⟨n, hn⟩ j else highValue (Pi.single j 1) (n-4)

/-- Ordinary specialization at the same marked power. -/
def rayOrdinary (n : ℕ) (j : Fin 4) : ℚ :=
  if hn : n < 4 then ordinaryValue ⟨n, hn⟩ j else 0

/-- The complete class, marking and power passed to the ordinary evaluator. -/
def rayQuery (n : ℕ) (j : Fin 4) : SurfaceQuery X :=
  ⟨1, β, [⟨state X j, n⟩]⟩

private theorem measured_agreement (I : StableCurveIntegration C) (m : Fin 4)
    (a : Fin 4 → Coefficient) :
    PacketDescendant.descendant f jet stableArity Z ψ I allCalibration (by decide)
        β double_mem (fun _ ↦ m.val) (fun _ ↦ a) =
      PacketDescendant.descendant f jet stableArity Z ψ I calibration (by decide)
        β double_mem (fun _ ↦ m.val) (fun _ ↦ a) := by
  unfold PacketDescendant.descendant
  exact CurveClassCohFT.reduceWith_congr (m := 3) (E := 2) (fun _ _ _ _ ↦ rfl)
    (fun k _ hk b _ _ ↦ allCalibration_eq k hk b) _ _ double_mem _ _ _ (fun _ ↦ by omega)

/-- Agreement with the bounded packet recursion at every original power. -/
theorem integrate_ray (I : StableCurveIntegration C) (a : Fin 4 → Coefficient) (n : ℕ) :
    I.integrate 1 (Fin 1) stableArity (rayPacket f jet Z ψ a n) =
      PacketDescendant.descendant f jet stableArity Z ψ I allCalibration (by decide)
        β double_mem (fun _ ↦ n) (fun _ ↦ a) := by
  unfold rayPacket
  split
  next hn =>
    exact (integrate_double f jet Z ψ I a ⟨n, hn⟩).trans
      (measured_agreement f jet Z ψ I ⟨n, hn⟩ a).symm
  next hn =>
    simpa only [Nat.sub_add_cancel (Nat.le_of_not_gt hn)] using integrate_high f jet Z ψ I a (n-4)

/-- Lowering with the transported metric tests exactly the two-point
toric matrix, at any order. -/
theorem lower_all (B : FixedPointClassInput (accepted X) D₁ C) (n : ℕ) (i j : Fin 4) :
    B.inBasis.pairing.form (Pi.single i 1)
      (allCalibration (n+1) β (Pi.single j 1)) = doubleToric n i j := by
  have row : B.inBasis.pairing.form (Pi.single i 1) =
      (LinearMap.proj i).comp (tables X).metric.mulVecLin := by
    apply (Pi.basisFun Coefficient (Fin 4)).ext
    intro r
    simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] using B.metric_inBasis i r
  rw [row, allCalibration_double, LinearMap.comp_apply, LinearMap.proj_apply,
    Matrix.mulVecLin_apply]
  exact congrFun (congrFun (lower_double n) i) j

/-- At any stable arity covered by the jet, it suffices to compare the
three primary tensors and the positive attaching matrices through the
greatest power of the request. -/
theorem reduce_ray {V : Type} [Fintype V] [DecidableEq V] {genus n : ℕ}
    (f : GiventalNovikovFrame.Certified D₁ 2 g P Q η u)
    (jet : GiventalNovikovJet.Certified D₁ 2 n g h R T)
    (F : FixedPointClassInput (accepted X) D₁ C)
    (s : StableArity genus V) (Z : StrataRealization C genus V)
    (ψ : PsiClasses C) (I : StableCurveIntegration C) (hd : StableArity.dimension genus V ≤ n)
    (cal : ℕ → (X).Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (primary : ∀ b, b = 0 ∨ b = ![1, 0] ∨ b = ![2, 0] → ∀ hb : b ∈ (D₁).bounded 2,
      ∀ i : V → Fin 4, F.family.omega genus V s b (fun j ↦ (request X).restrictions.col (i j)) =
        f.flatTensor jet b hb genus Z (fun j ↦ Pi.single (i j) 1))
    (m : ℕ)
    (exceptional : ∀ k : ℕ, k < m → ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k+1) ![1, 0] (Pi.single j 1)) =
        PrimitiveEllipticAllPowers.toric X 0 k i j)
    (twice : ∀ k : ℕ, k < m → ∀ i j : Fin 4,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k+1) β (Pi.single j 1)) =
        doubleToric k i j)
    (powers : V → ℕ) (a : V → Fin 4 → Coefficient) (hp : ∀ j, powers j ≤ m) :
    CurveClassCohFT.reduce D₁ F.inBasis cal ψ I genus s Finset.univ.toList β powers 0 a =
      PacketDescendant.descendant f jet s Z ψ I allCalibration hd β double_mem powers a := by
  refine F.reduce_eq_packet f jet s Z ψ I hd cal allCalibration _ double_mem
    (fun q ↦ primary _ (double_support q) _) m ?_ powers a hp
  intro k hk q hn i j
  rcases (double_support q).resolve_left hn with h | h
  · rw [h, exceptional k hk i j, ← show generator X 0 = ![1, 0] by decide +kernel,
      allCalibration_generator, GeneratorProjection.calibration_lower]
  · rw [h, twice k hk i j, lower_all F k]

include native J G trace top hm hi

/-- The packet and graph sum coincide before integration, including the
fundamental coefficient, for every power of the original cotangent. -/
theorem ray_comparison (a : Fin 4 → Coefficient) (n : ℕ) :
    rayPacket f jet Z ψ a n = rayLoci ψ U N lead ins a n := by
  unfold rayPacket rayLoci
  split
  next hn => exact double_comparison f jet native Z ψ U N J G trace top lead ins hm hi a ⟨n, hn⟩
  next => exact high_comparison f jet native Z ψ U N J G.laws lead ins hm hi a (n-4)

/-- The same original power is used in the packet, ordinary specialization
and the independent genus-one evaluator. -/
theorem ray_result (n : ℕ) (j : Fin 4) :
    let result := PacketDescendant.descendant f jet stableArity Z ψ I allCalibration (by decide)
      β double_mem (fun _ ↦ n) (fun _ ↦ Pi.single j 1)
    result = rayValue n j ∧ Specializes result (rayOrdinary n j) ∧
      SurfaceGenusOne.queryValue? (rayQuery n j) = some (rayOrdinary n j) := by
  dsimp only
  unfold rayValue rayOrdinary
  split
  next hn =>
    have h := double_result f jet native Z ψ U N J G trace top lead ins hm hi ⟨n, hn⟩ j
    dsimp only at h
    rw [← measured_agreement f jet Z ψ I ⟨n, hn⟩] at h
    exact h
  next hn =>
    have eq := high_descendant f jet native Z ψ U N J G.laws lead ins hm hi (Pi.single j 1) (n-4)
    have h := high_query j (n-4)
    rw [Nat.sub_add_cancel (Nat.le_of_not_gt hn)] at eq h
    rw [eq]
    exact ⟨rfl, highValue_specializes j (n-4), h⟩

include f jet in
/-- The geometric family is tested on the actual classical diagonal,
the exceptional coefficient and the full inventory. Only the paired
operators through the requested power enter the tail comparison. -/
theorem imported_ray (B : FixedPointClassInput (accepted X) D₁ C)
    (cal : ℕ → SurfaceTarget.Curve X → Module.End Coefficient (Fin 4 → Coefficient))
    (classical : ∀ j : Fin 4, B.family.omega 1 _ stableArity 0
      (fun _ ↦ (request X).restrictions.col j) =
        EllipticClassicalDiagonal.classValue X U N ψ (EllipticClassicalDiagonal.diagonal X)
          ((request X).restrictions.col j))
    (primitive : ∀ j : Fin 4, B.family.omega 1 _ stableArity ![1, 0]
      (fun _ ↦ (request X).restrictions.col j) =
        (Pi.single j 1 : Fin 4 → Coefficient) 2 • (1 : C.H 1 (Fin 1)))
    (localization : ∀ j : Fin 4, B.family.omega 1 _ stableArity β
      (fun _ ↦ (request X).restrictions.col j) = fromRows U N ψ lead ins (Pi.single j 1))
    (n : ℕ)
    (exceptional : ∀ k : ℕ, k < n → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k+1) ![1, 0] (Pi.single j 1)) =
        PrimitiveEllipticAllPowers.toric X 0 k i j)
    (twice : ∀ k : ℕ, k < n → ∀ i j : Fin 4,
      B.inBasis.pairing.form (Pi.single i 1) (cal (k+1) β (Pi.single j 1)) =
        doubleToric k i j)
    (a : Fin 4 → Coefficient) :
    CurveClassCohFT.reduce D₁ B.inBasis cal ψ I 1 stableArity Finset.univ.toList β
      (fun _ ↦ n) 0 (fun _ ↦ a) =
      I.integrate 1 _ stableArity (rayLoci ψ U N lead ins a n) := by
  rw [← ray_comparison f jet native Z ψ U N J G trace top lead ins hm hi,
    integrate_ray]
  exact reduce_ray f jet B stableArity Z ψ I (by decide) cal
    (imported_double_primary f jet native Z ψ U N J G trace top lead ins hm hi B
      classical primitive localization) n exceptional twice _ _ (fun _ ↦ le_rfl)

end AxiomaticGW.GKM.HirzebruchTwoWindow
