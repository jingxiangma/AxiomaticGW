/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticGeometry

/-! # Higher cotangent powers in the primitive elliptic sector

Only two zero-class main ancestors survive at powers two and higher. The
primary is the first Chern pairing and the first ancestor is the Euler pairing.
At powers two and three all the required columns occur in the native
genus-zero two-point calibration report.
-/

@[expose] public section
namespace AxiomaticGW.GKM.PrimitiveElliptic
open EquivariantCoefficients EquivariantCalibrationReplay SemisimpleCalibration Matrix
open BlowupQuantumIdempotents (Index Direction)
open SmallQuantumGeneratorComparison (generator)
open GenusOnePsi (stableArity)
noncomputable section

/-- The state whose restrictions are the two-character tangent Euler classes. -/
def eulerState : (X : SurfaceTarget) → Index X → Coefficient
  | .plane => ![x*y, -x+2*y, 3]
  | .hirzebruchOne => ![2*x*y, -x+3*y, -x-y, 4]
  | .blowupTwo => ![2*x^2-2*x*y, -2*x+4*y, -x-y, 2*x-y, 5]

theorem eulerState_correct (X : SurfaceTarget) :
    (request X).restrictions *ᵥ eulerState X = (request X).euler := by
  funext i
  cases X <;> fin_cases i <;>
    norm_num [mulVec, dotProduct, eulerState, request, SurfaceFrames.Plane.request,
      SurfaceFrames.OneBlowup.request, SurfaceFrames.TwoBlowups.request, Fin.sum_univ_succ,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

variable (X : SurfaceTarget) (d : Direction X)

/-- The elliptic cotangent trace on a calibrated insertion is the Euler state
contracted with the original, lowered native two-point column. -/
theorem tail_cotangent (m : Fin 3) (j : Index X) :
    EllipticClassicalReplay.cotangent X ((request X).restrictions *ᵥ (raised X m d).col j) =
      (eulerState X ⬝ᵥ (paired X m d).col j) / 24 := by
  have h := accepted X
  have hm := h.metric_eq
  rw [h.restrictions_eq, h.euler_eq] at hm
  have hcol : (tables X).metric *ᵥ (raised X m d).col j = (paired X m d).col j :=
    congrArg (fun A : Matrix (Index X) (Index X) Coefficient ↦ A.col j) (lower_raised X m d)
  rw [← hcol, hm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    eulerState_correct, EllipticClassicalReplay.cotangent]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he := h.euler_ne_zero i
  rw [h.euler_eq] at he
  rw [mulVec_diagonal, ← mul_assoc, mul_inv_cancel₀ he, one_mul]

/-- The first two higher descendants use adjacent pairs of the three native columns. -/
def higher (m : Fin 2) (j : Index X) : Coefficient :=
  EllipticClassicalReplay.cotangent X ((request X).restrictions *ᵥ (raised X m.castSucc d).col j) +
    EllipticClassicalReplay.primary X ((request X).restrictions *ᵥ (raised X m.succ d).col j)

theorem higher_eq (m : Fin 2) (j : Index X) :
    higher X d m j = (eulerState X ⬝ᵥ (paired X m.castSucc d).col j -
      c1 X ⬝ᵥ (paired X m.succ d).col j) / 24 := by
  rw [higher, tail_degree, tail_cotangent]
  ring

variable {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)

/-- Both surviving terms are integrations of the actual classical graph class.
The positive-class main ancestor vanishes by the dimension of the elliptic base. -/
theorem graph_higher (m : Fin 2) (j : Index X)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1) :
    let c := fun k : Fin 3 ↦ EllipticClassicalDiagonal.classValue X F N P
      (EllipticClassicalDiagonal.diagonal X) ((request X).restrictions *ᵥ (raised X k d).col j)
    I.integrate 1 (Fin 1) stableArity (P.psi 1 (Fin 1) stableArity 0 * c m.castSucc) +
      I.integrate 1 (Fin 1) stableArity (c m.succ) = higher X d m j := by
  exact congrArg₂ (· + ·) (EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp vol).2
    (EllipticClassicalReplay.degrees_of_graph X F N P _ hk hp vol).1

variable {Ω : GromovWittenTheory Coefficient (Index X → Coefficient) X.Curve X.effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}

/-- Only the class-zero geometric comparison is needed at higher powers. Each
coefficient supplied here is a genus-zero two-point column of the original source. -/
theorem geometric_higher (K : RationalTailIntersection G T P) (m : Fin 2) (j : Index X)
    (hk : P.kappa F 1 (Fin 1) stableArity 1 = P.psi 1 (Fin 1) stableArity 0)
    (hp : P.psi 1 (Fin 1) stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr stableArity) 1 = 1)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables X).metric *ᵥ a) i)
    (htwo : ∀ k ∈ ({m.castSucc, m.succ} : Finset (Fin 3)), ∀ i,
      U.invariant 0 (Fin 2) (generator X d) ![0, k.val] ![Pi.single i 1, Pi.single j 1] =
        paired X k d i j)
    (hclassical : ∀ a, Ω.omega 1 (Fin 1) stableArity 0 (fun _ ↦ a) =
      EllipticClassicalDiagonal.classValue X F N P (EllipticClassicalDiagonal.diagonal X)
        ((request X).restrictions *ᵥ a)) :
    M.invariant I 1 (Fin 1) stableArity (generator X d) (fun _ ↦ m.val+2)
      (fun _ ↦ Pi.single j 1) = higher X d m j := by
  have hr (k : Fin 3) (hk' : k ∈ ({m.castSucc, m.succ} : Finset (Fin 3))) :
      U.calibrationCoefficient (k.val+1) (generator X d) (Pi.single j 1) =
        (raised X k d).col j := by
    apply Ω.pairing.toDual.injective
    apply (Pi.basisFun Coefficient (Index X)).ext
    intro i
    rw [Pi.basisFun_apply, Ω.pairing.toDual_apply, Ω.pairing.toDual_apply,
      Ω.pairing.isSymm.eq _ (Pi.single i 1), Ω.pairing.isSymm.eq _ (Pi.single i 1),
      U.calibrationCoefficient_pairing, htwo k hk', hmetric]
    exact (congrFun (congrFun (lower_raised X k d) i) j).symm
  have ha := hr m.castSucc (Finset.mem_insert_self ..)
  have hb := hr m.succ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [K.elliptic_high_descendant (tail_splittings d) stableArity m.val, ← Fin.val_castSucc m,
    ha, show m.castSucc.val+2 = m.succ.val+1 by rfl, hb, Ω.ancestorInvariant_apply,
    Ω.ancestorInvariant_apply, hclassical, hclassical, PsiClasses.monomial_zero, mul_one]
  simp only [PsiClasses.monomial, Fin.prod_univ_one, pow_one]
  rw [mul_comm, graph_higher X d F N P m j hk hp vol]

end
end AxiomaticGW.GKM.PrimitiveElliptic
