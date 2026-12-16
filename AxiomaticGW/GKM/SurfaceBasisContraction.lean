/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Linear.BasisContraction
public import AxiomaticGW.GKM.GiventalGraphNode

/-! # Class-valued node contractions in the submitted surface basis

The inverse Gram matrix of the state pairing is used before integration.
A nonseparating contraction preserves the class target. A separating
contraction retains the tensor product of the two normalization targets.
-/

@[expose] public section
namespace AxiomaticGW.SymmetricPerfectPairing

open TensorProduct GKM.GiventalGraphNode

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] [Fintype ι] [DecidableEq ι]
    (P : SymmetricPerfectPairing R V) (b : Module.Basis ι R V) (w : Matrix ι ι R)
    (hinv : LinearMap.BilinForm.toMatrix b P.form * w = 1)
    {W : Type*} [AddCommGroup W] [Module R W]

include hinv

/-- Evaluate the two ordered node slots against the canonical inverse pairing tensor. -/
theorem contractTwoTarget_eq_basis_sum (f : MultilinearMap R (fun _ : Fin 2 ↦ V) W) :
    P.contractTwoTarget f = ∑ i, ∑ j, w i j • f (Fin.cons (b i) (fun _ ↦ b j)) := by
  rw [contractTwoTarget_apply, P.copairing_eq_basis_sum b w hinv]
  simp only [map_sum, map_smul, TensorProduct.lift.tmul, finTwoToLinearTarget_apply]

/-- At a handle the two node states enter the same multilinear class. -/
theorem selfContractTarget_eq_basis_sum {S : Type*}
    (f : MultilinearMap R (fun _ : S ⊕ Fin 2 ↦ V) W) (a : S → V) :
    P.selfContractTarget f a =
      ∑ i, ∑ j, w i j • f (Sum.elim a (Fin.cons (b i) (fun _ ↦ b j))) := by
  rw [selfContractTarget_apply, P.contractTwoTarget_eq_basis_sum b w hinv]
  rfl

/-- The first node state is at `none`, the second at `some none`, matching
the ordered flags in the graph packet and the curve-class CohFT sewing law. -/
theorem selfContractTarget_nodeInputs {S : Type}
    (f : MultilinearMap R (fun _ : Option (Option S) ↦ V) W) (a : S → V) :
    P.selfContractTarget (f.domDomCongr (doubleOptionEquiv S)) a =
      ∑ i, ∑ j, w i j • f (nodeInputs a (b i) (b j)) := by
  rw [P.selfContractTarget_eq_basis_sum b w hinv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MultilinearMap.domDomCongr_apply]
  congr 1
  apply congrArg f
  funext s
  rcases s with _ | (_ | s) <;> rfl

/-- At a separating node the left state is inserted on the first component
and the right state on the second, in the order of the tensor factors. -/
theorem pairContractTarget_eq_basis_sum {S T : Type*} {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (f : MultilinearMap R (fun _ : Option S ↦ V) W₁)
    (g : MultilinearMap R (fun _ : Option T ↦ V) W₂) (a : S ⊕ T → V) :
    P.pairContractTarget f g a =
      ∑ i, ∑ j, w i j • (f (Option.elim · (b i) (a ∘ Sum.inl)) ⊗ₜ[R]
        g (Option.elim · (b j) (a ∘ Sum.inr))) := by
  rw [pairContractTarget_apply, P.contractTwoTarget_eq_basis_sum b w hinv]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply]
  congr 1
  congr 1 <;> congr 1 <;> funext s <;> cases s <;> rfl

end AxiomaticGW.SymmetricPerfectPairing
