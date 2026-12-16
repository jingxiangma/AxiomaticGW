/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.HirzebruchTwoTailUniqueness
public import AxiomaticGW.GKM.Fixtures.EllipticPairPacketClass

/-! # Two marked exceptional descendants in cohomology

Before taking a degree on the two-marked elliptic curve, keep the full
labelled ancestor classes in the three possible residual curves. A single
rational tail may carry E or 2E. When both labels acquire tails, each
carries E and the residual class is zero. Neither label is preferred.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked

open EquivariantCoefficients CurveClassCohFT Matrix
open EllipticPairStabilization (stable)
open EllipticPairIteration (calibrated)
open SmallQuantumGeneratorComparison (generator)
open EquivariantCalibrationReplay (request accepted)

local notation "X" => SurfaceTarget.hirzebruchOne
local notation "D₁" => SurfaceTarget.effective X
local notation "β" => (![2, 0] : SurfaceTarget.Curve X)
local notation "ε" => (![1, 0] : SurfaceTarget.Curve X)
local notation "M" => Matrix (Fin 4) (Fin 4) (NovikovSeries D₁ Coefficient)
local notation "State" => Fin 4 → Coefficient
local notation "Tail" => ℕ → SurfaceTarget.Curve X → Module.End Coefficient (State)

variable {C : StableCurveCohomology Coefficient}

local notation "Primary" =>
  MultilinearMap Coefficient (fun _ : Fin 2 ↦ (State)) (C.H 1 (Fin 2))

/-- The unshifted term and the four single-tail sums use the same ordered
calibration as at primitive degree. The simultaneous term retains both
calibrated states, with their own independent residual cotangent powers. -/
def transferClass (P : PsiClasses C) (cal : Tail) (A₀ A₁ A₂ : Primary)
    (a b : ℕ) (u v : State) : C.H 1 (Fin 2) :=
  calibrated P (A₂ ![u, v])
    (fun k ↦ A₀ ![cal (k+1) β u, v] + A₁ ![cal (k+1) ε u, v])
    (fun k ↦ A₀ ![u, cal (k+1) β v] + A₁ ![u, cal (k+1) ε v]) a b +
  ∑ k ∈ Finset.range a, ∑ l ∈ Finset.range b,
    A₀ ![cal (k+1) ε u, cal (l+1) ε v] *
      P.monomial 1 _ stable ![a-1-k, b-1-l]

variable {g h unit : Fin 4 → NovikovSeries D₁ Coefficient}
    {A B η : M} {R : ℕ → M} {T : ℕ → Fin 4 → NovikovSeries D₁ Coefficient}
    {n : ℕ} (f : GiventalNovikovFrame.Certified D₁ 2 g A B η unit)
    (jet : GiventalNovikovJet.Certified D₁ 2 n g h R T)
    (Z : StrataRealization C 1 (Fin 2)) (P : PsiClasses C) (I : StableCurveIntegration C)
    (hd : StableArity.dimension 1 (Fin 2) ≤ n)

/-- Transfer both marked powers on the actual packet before integration.
The jet order controls the ancestor dimension, with no cap on tail orders. -/
def packetTransfer (_hd : StableArity.dimension 1 (Fin 2) ≤ n)
    (a b : ℕ) (u v : State) : C.H 1 (Fin 2) :=
  transferClass P allCalibration (f.flatTensor jet 0 zero_mem 1 Z)
    (f.flatTensor jet ε exceptional_mem 1 Z) (f.flatTensor jet β double_mem 1 Z) a b u v

/-- Compatibility with reduction for any terminal whose three reachable
ancestors have the indicated classes. Interchanging the order in which
the two marks are processed transposes the double sum. -/
theorem integrate_transferClass (cal : Tail) (A₀ A₁ A₂ : Primary)
    (anc : (X).Curve → (Fin 2 → ℕ) → (Fin 2 → State) → Coefficient)
    (h₀ : ∀ e z, anc 0 e z = I.integrate 1 _ stable (A₀ z * P.monomial 1 _ stable e))
    (h₁ : ∀ e z, anc ε e z = I.integrate 1 _ stable (A₁ z * P.monomial 1 _ stable e))
    (h₂ : ∀ e z, anc β e z = I.integrate 1 _ stable (A₂ z * P.monomial 1 _ stable e))
    (a b : ℕ) (u v : State) :
    I.integrate 1 _ stable (transferClass P cal A₀ A₁ A₂ a b u v) =
      reduceWith D₁ cal anc Finset.univ.toList β ![a, b] 0 ![u, v] := by
  have hz : (D₁).positiveTailSplittings 0 = ∅ := by
    rw [EffectiveCurveMonoid.positiveTailSplittings, (D₁).splittings_zero,
      Finset.filter_singleton, if_neg (not_not_intro rfl)]
  have he : (D₁).positiveTailSplittings ε = {(0, ε)} := by
    rw [← show generator X 0 = ε by decide +kernel, PrimitiveElliptic.tail_splittings]
  have hn : (0, β) ∉ ({(ε, ε)} : Finset ((X).Curve × (X).Curve)) := by decide
  have marks : (Finset.univ : Finset (Fin 2)).toList = [0, 1] ∨
      (Finset.univ : Finset (Fin 2)).toList = [1, 0] := by
    apply List.perm_pair.mp
    rw [show (Finset.univ : Finset (Fin 2)) = [0, 1].toFinset by decide]
    exact List.toFinset_toList (by decide)
  have replace {α : Type} (r : Fin 2 → α) (j : Fin 2) (x : α) :
      Function.update r j x = ![if 0 = j then x else r 0, if 1 = j then x else r 1] := by
    funext i
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
      rw [Function.update_apply] <;> rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rcases marks with hm | hm <;>
    simp only [transferClass, calibrated, add_mul, map_add, map_sum, hm, reduceWith,
      PacketDescendant.transfer_sum, replace, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h01, h01.symm, ↓reduceIte, zero_add, he, hz,
      double_positive, Finset.sum_insert hn, Finset.sum_empty, Finset.sum_singleton,
      Finset.sum_const_zero, add_zero, h₀, h₁, h₂, Finset.sum_add_distrib]
  · ac_rfl
  · rw [Finset.sum_comm (s := Finset.range a) (t := Finset.range b)]
    ac_rfl

/-- Integration recovers the existing packet evaluator at either marking order. -/
theorem integrate_packetTransfer (a b : ℕ) (u v : State) :
    I.integrate 1 _ stable (packetTransfer f jet Z P hd a b u v) =
      PacketDescendant.descendant f jet stable Z P I allCalibration hd
        β double_mem ![a, b] ![u, v] := by
  unfold packetTransfer PacketDescendant.descendant
  apply integrate_transferClass
  · intro e z
    rw [dif_pos zero_mem, PacketDescendant.ancestor, f.flatTensor_apply]
  · intro e z
    rw [dif_pos exceptional_mem, PacketDescendant.ancestor, f.flatTensor_apply]
  · intro e z
    rw [dif_pos double_mem, PacketDescendant.ancestor, f.flatTensor_apply]

/-- Integration also recovers the original descendant reduction of the
supplied class-valued input, independently of any packet comparison. -/
theorem integrate_import (F : FixedPointClassInput (accepted X) D₁ C)
    (cal : Tail) (a b : ℕ) (u v : State) :
    I.integrate 1 _ stable (transferClass P cal (F.inBasis.omega 1 _ stable 0)
      (F.inBasis.omega 1 _ stable ε) (F.inBasis.omega 1 _ stable β) a b u v) =
      CurveClassCohFT.reduce D₁ F.inBasis cal P I 1 stable Finset.univ.toList
        β ![a, b] 0 ![u, v] := by
  unfold CurveClassCohFT.reduce
  apply integrate_transferClass <;> intros <;> rfl

/-- Multilinear extension in the held, ordered toric basis. The table may
itself consist of sums of stabilized fixed classes. -/
def primaryTensor (D : Fin 4 → Fin 4 → C.H 1 (Fin 2)) : Primary :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (MultilinearMap.mkPiRing Coefficient (Fin 2) (D i j)).compLinearMap
      (fun l ↦ LinearMap.proj (![i, j] l))

/-- On any input pair, expansion uses the product of the two coordinates. -/
theorem primaryTensor_apply (D : Fin 4 → Fin 4 → C.H 1 (Fin 2)) (u v : State) :
    primaryTensor D ![u, v] = ∑ i, ∑ j, (u i * v j) • D i j := by
  simp only [primaryTensor, _root_.sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, LinearMap.proj_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- No change of basis or extra pairing is inserted at primary lookup. -/
theorem primaryTensor_single (D : Fin 4 → Fin 4 → C.H 1 (Fin 2)) (j l : Fin 4) :
    primaryTensor D ![Pi.single j 1, Pi.single l 1] = D j l := by
  rw [primaryTensor_apply]
  simp only [Pi.single_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Ordered basis pairs detect equality of the entire primary tensors. -/
theorem primary_ext {A₀ A₁ : Primary}
    (h : ∀ i j : Fin 4, A₀ ![Pi.single i 1, Pi.single j 1] = A₁ ![Pi.single i 1, Pi.single j 1]) :
    A₀ = A₁ := by
  apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin 4))
  intro i
  have he : (fun l ↦ Pi.basisFun Coefficient (Fin 4) (i l)) =
      ![Pi.single (i 0) (1 : Coefficient), Pi.single (i 1) 1] := by
    funext l
    rw [Pi.basisFun_apply]
    fin_cases l <;> rfl
  rw [he]
  exact h _ _

variable (cal : Tail) (law : TailEquations cal)
    (he : cal 1 ε = calibration 1 ε) (hb : cal 1 β = calibration 1 β)

include law he hb

/-- Primary agreement on the three reachable curves and the two primary
attaching operators suffice for every ordered pair of descendant powers.
There is no requirement on the calibration in the ruling direction. -/
theorem packetTransfer_eq (A₀ A₁ A₂ : Primary)
    (h₀ : ∀ i j, f.flatTensor jet 0 zero_mem 1 Z ![Pi.single i 1, Pi.single j 1] =
      A₀ ![Pi.single i 1, Pi.single j 1])
    (h₁ : ∀ i j, f.flatTensor jet ε exceptional_mem 1 Z ![Pi.single i 1, Pi.single j 1] =
      A₁ ![Pi.single i 1, Pi.single j 1])
    (h₂ : ∀ i j, f.flatTensor jet β double_mem 1 Z ![Pi.single i 1, Pi.single j 1] =
      A₂ ![Pi.single i 1, Pi.single j 1])
    (a b : ℕ) (u v : State) :
    packetTransfer f jet Z P hd a b u v = transferClass P cal A₀ A₁ A₂ a b u v := by
  rw [packetTransfer, primary_ext h₀, primary_ext h₁, primary_ext h₂]
  simp only [transferClass, fun k ↦ (TailEquations.unique cal law he hb k).1,
    fun k ↦ (TailEquations.unique cal law he hb k).2]

/-- Accept a table of actual classes indexed by the two original basis
labels, and use its multilinear extension on the calibrated states. -/
theorem packetTransfer_of_tables (A₀ A₁ A₂ : Fin 4 → Fin 4 → C.H 1 (Fin 2))
    (h₀ : ∀ i j, f.flatTensor jet 0 zero_mem 1 Z ![Pi.single i 1, Pi.single j 1] = A₀ i j)
    (h₁ : ∀ i j, f.flatTensor jet ε exceptional_mem 1 Z ![Pi.single i 1, Pi.single j 1] = A₁ i j)
    (h₂ : ∀ i j, f.flatTensor jet β double_mem 1 Z ![Pi.single i 1, Pi.single j 1] = A₂ i j)
    (a b : ℕ) (u v : State) :
    packetTransfer f jet Z P hd a b u v =
      transferClass P cal (primaryTensor A₀) (primaryTensor A₁) (primaryTensor A₂) a b u v := by
  apply packetTransfer_eq f jet Z P hd cal law he hb
  · intro i j
    rw [primaryTensor_single, h₀]
  · intro i j
    rw [primaryTensor_single, h₁]
  · intro i j
    rw [primaryTensor_single, h₂]


variable (F : FixedPointClassInput (accepted X) D₁ C)
    (primary : ∀ c, c = 0 ∨ c = ε ∨ c = β → ∀ hc : c ∈ (D₁).bounded 2,
      ∀ i : Fin 2 → Fin 4,
        F.family.omega 1 _ stable c (fun s ↦ (request X).restrictions.col (i s)) =
          f.flatTensor jet c hc 1 Z (fun s ↦ Pi.single (i s) 1))

include primary

/-- Compare the entire descendant class to the labelled expansion built
from a supplied CohFT, checked on restriction columns at each reachable curve. -/
theorem packetTransfer_import (a b : ℕ) (u v : State) :
    packetTransfer f jet Z P hd a b u v =
      transferClass P cal (F.inBasis.omega 1 _ stable 0) (F.inBasis.omega 1 _ stable ε)
        (F.inBasis.omega 1 _ stable β) a b u v := by
  have tensor (c : (X).Curve) (hc : c ∈ (D₁).bounded 2) (hr : c = 0 ∨ c = ε ∨ c = β) :
      f.flatTensor jet c hc 1 Z = F.inBasis.omega 1 _ stable c := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin 4))
    intro i
    simp only [Pi.basisFun_apply]
    rw [← primary c hr hc]
    change _ = F.family.omega 1 _ stable c
      (fun s ↦ (EquivariantCalibrationReplay.tables X).restrictions *ᵥ Pi.single (i s) 1)
    simp only [(accepted X).restrictions_eq, Matrix.mulVec_single_one]
  apply packetTransfer_eq f jet Z P hd cal law he hb
  · intro i j
    rw [tensor 0 zero_mem (Or.inl rfl)]
  · intro i j
    rw [tensor ε exceptional_mem (Or.inr (Or.inl rfl))]
  · intro i j
    rw [tensor β double_mem (Or.inr (Or.inr rfl))]

end AxiomaticGW.GKM.HirzebruchTwoWindow.TwoMarked
