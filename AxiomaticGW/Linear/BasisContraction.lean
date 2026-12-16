/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Linear.Contraction
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Sewing in a finite basis

An inverse to the Gram matrix determines both ordered node insertions in
the canonical contraction, also over a coefficient ring with nilpotents.
-/

@[expose] public section

namespace AxiomaticGW.SymmetricPerfectPairing
open TensorProduct

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Free R V] [Module.Finite R V] [Fintype ι] [DecidableEq ι]
    (P : SymmetricPerfectPairing R V) (b : Module.Basis ι R V) (w : Matrix ι ι R)
    (hinv : LinearMap.BilinForm.toMatrix b P.form * w = 1)
include hinv

/-- An inverse Gram matrix represents the canonical inverse pairing tensor. -/
theorem copairing_eq_basis_sum :
    P.copairing = ∑ i, ∑ j, w i j • (b i ⊗ₜ[R] b j) := by
  apply P.tensorEndEquiv.injective
  apply b.ext
  intro k
  simp only [tensorEndEquiv_copairing, LinearMap.id_apply, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, tensorEndEquiv_tmul, smul_smul]
  rw [Finset.sum_comm]
  have h (j : ι) : ∑ i, w i j * P.form (b i) (b k) = (1 : Matrix ι ι R) k j := by
    simpa only [Matrix.mul_apply, LinearMap.BilinForm.toMatrix_apply, mul_comm, P.isSymm.eq]
      using congrFun (congrFun hinv k) j
  simp only [← Finset.sum_smul, h, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Contracting two named slots is the sum against the inverse Gram matrix. -/
theorem contractTwo_eq_basis_sum
    (f : MultilinearMap R (fun _ : Fin 2 ↦ V) R) :
    P.contractTwo f = ∑ i, ∑ j, w i j * f (Fin.cons (b i) (fun _ ↦ b j)) := by
  rw [contractTwo_apply, P.copairing_eq_basis_sum b w hinv]
  simp only [map_sum, map_smul, TensorProduct.lift.tmul, finTwoToBilin_apply, smul_eq_mul]

/-- Evaluate a nonseparating contraction with the two node slots in their original order. -/
theorem selfContract_eq_basis_sum {S : Type*}
    (f : MultilinearMap R (fun _ : S ⊕ Fin 2 ↦ V) R) (a : S → V) :
    P.selfContract f a = ∑ i, ∑ j, w i j * f (Sum.elim a (Fin.cons (b i) (fun _ ↦ b j))) := by
  rw [selfContract_apply, P.contractTwo_eq_basis_sum b w hinv]
  rfl

/-- Evaluate a separating contraction with one free node slot on each component. -/
theorem pairContract_eq_basis_sum {S T : Type*}
    (f : MultilinearMap R (fun _ : Option S ↦ V) R)
    (g : MultilinearMap R (fun _ : Option T ↦ V) R) (a : S ⊕ T → V) :
    P.pairContract f g a = ∑ i, ∑ j, w i j *
      (f (Option.elim · (b i) (a ∘ Sum.inl)) * g (Option.elim · (b j) (a ∘ Sum.inr))) := by
  rw [pairContract_apply, P.contractTwo_eq_basis_sum b w hinv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [MultilinearMap.currySum_apply', MultilinearMap.domDomCongr_apply,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domCoprod_apply, LinearMap.mul'_apply]
  congr 1 <;> congr 1 <;> funext s <;> cases s <;> rfl

end AxiomaticGW.SymmetricPerfectPairing
