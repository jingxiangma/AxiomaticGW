/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairFan
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairPacket
public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoPairTransfer

/-! # Full class comparison for two ordered insertions on the exceptional double

The ray has exactly three possible residual curves. The class at zero is
the constant-map Hodge class, at E it is the oriented single-edge sum,
and at twice E it is the sum of the forty labelled fixed loci.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients EquivariantCalibrationReplay Matrix
open EllipticPairStabilization (stable)
open EllipticPairClassDetection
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
    {C : StableCurveCohomology Coefficient}
    {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : EllipticPairVolumes.Geometry G.forget G.sep G.irr G.psi)
    (ops : EllipticPairTopVolumes.Operations G)
    (detect : ∀ z ∈ (C.H 1 (Fin 2)).degree 2, G.integration.integrate 1 _ stable z = 0 → z = 0)
    (hc : DoubleColumns P) (ho : DoubleOffDiagonal R) (hw : WallTest R)
    (hz : ∀ j l, pairDivisor P R j l = 0)
    (lead : Bool → Fin 20 → Coefficient)
    (ins : Bool → Fin 20 → Fin 2 → Fin 4 → Coefficient)
    (hm : ∀ r i, lead r i * denominator (wallWeight r) i = moving (wallWeight r) (transverse r) i)
    (hi : ∀ r i j, let e := images (if r then 3 else 1) (if r then 1 else 3) i
      ins r i 0 j = SurfaceFrames.OneBlowup.request.restrictions e.1 j ∧
      ins r i 1 j = SurfaceFrames.OneBlowup.request.restrictions e.2 j)

local notation "State" => Fin 4 → Coefficient
local notation "Tail" => ℕ → SurfaceTarget.Curve X → Module.End Coefficient (State)

include native L ops detect hc ho hw hz hm hi

/-- Compare the actual packet to the forty rows before applying any degree map. -/
theorem primary_rows (x y : State) :
    f.flatTensor jet β double_mem 1 Z ![x, y] =
      fromRows G.forget G.sep G.irr G.psi lead ins x y := by
  have e : f.flatTensor jet β double_mem 1 Z =
      (MultilinearMap.mkPiRing Coefficient (Fin 2) (1 : C.H 1 (Fin 2))).compLinearMap
        (fun _ ↦ LinearMap.proj 2) := by
    apply primary_ext
    intro i j
    rw [packet_primary f jet native G L ops detect hc ho hw hz]
    by_cases hi : i = 2 <;> by_cases hj : j = 2 <;>
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
        LinearMap.proj_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.single_apply, eq_comm (a := (2 : Fin 4)), hi, hj, and_self, if_true, if_false,
        false_and, and_false, zero_mul, mul_zero, one_mul]
  rw [e, fromRows_eq G L detect lead ins hm hi, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, Fin.prod_univ_two]
  rfl

variable (H : HodgeCohFT.HodgeChernPolynomial C)
    (hL : (H.total 1 (Fin 1) GenusOnePsi.stableArity).coeff 1 =
      G.psi.psi 1 _ GenusOnePsi.stableArity 0)
    (cal : Tail) (law : TailEquations cal)
    (he : cal 1 ![1, 0] = calibration 1 ![1, 0]) (hb : cal 1 β = calibration 1 β)

/-- Transfer with the same Hodge terms at the two lower curves, using
the indicated class on each ordered basis pair at the exceptional double. -/
def transferFromPrimary (primary : State → State → C.H 1 (Fin 2))
    (a b : ℕ) (x y : State) : C.H 1 (Fin 2) :=
  transferClass G.psi cal
    (primaryTensor (fun i j ↦ (SurfaceHodgeCohFT.theory X H).omega 1 _ stable
      (fun t ↦ (request X).restrictions *ᵥ ![Pi.single i 1, Pi.single j 1] t)))
    (primaryTensor (fun i j ↦ EllipticPairHodge.classValue X G.forget G.sep G.psi H 0 i j 0 0))
    (primaryTensor (fun i j ↦ primary (Pi.single i 1) (Pi.single j 1))) a b x y

/-- The labelled ancestor expansion retains the Hodge terms at both lower curves. -/
def localizedClass (a b : ℕ) (x y : State) : C.H 1 (Fin 2) :=
  transferFromPrimary G H cal (fromRows G.forget G.sep G.irr G.psi lead ins) a b x y

include hL law he hb

/-- All ordered powers, with the two possible positive tails fixed by the
primary calibration and the anticanonical equations. -/
theorem descendant_rows (a b : ℕ) (x y : State) :
    packetTransfer f jet Z G.psi (by decide) a b x y =
      localizedClass G lead ins H cal a b x y := by
  have e : generator X 0 = ![1, 0] := by decide +kernel
  have hg : generator X 0 ∈ (D₁).bounded 2 := e.symm ▸ exceptional_mem
  unfold localizedClass transferFromPrimary
  refine packetTransfer_of_tables f jet Z G.psi (by decide) cal law he hb _ _ _ ?_ ?_
    (fun i j ↦ primary_rows f jet native G L ops detect hc ho hw hz lead ins hm hi
      (Pi.single i 1) (Pi.single j 1)) a b x y
  · intro i j
    rw [f.flatTensor_apply]
    exact GeneratorProjection.packet_zero_class X 0 hg f jet native G L H hL ops
      detect zero_mem _
  · intro i j
    rw [f.flatTensor_apply]
    have c := GeneratorProjection.packet_fan_class X 0 hg f jet native G L H hL ops
      detect i j
    simp only [e] at c
    exact c

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
