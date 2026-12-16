/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor

/-! # A shared pairing for imported classes and the finite packet

The accepted restriction basis pulls back the Euler pairing. This supplies
the pairing for the graph tensor without an all-degree class family and
agrees with the transported pairing whenever such a family is given.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.StateSpaceCertificate.Accepts

open EquivariantCoefficients Matrix

variable {n : ℕ} {r : Request n} {t : Tables n} (a : Accepts r t)

/-- The perfect pairing in the submitted ordered basis. -/
def flatPairing : SymmetricPerfectPairing Coefficient (Fin n → Coefficient) :=
  (FixedPointAlgebra.algebra a.eulerUnits).pairing.comap a.equivalence

/-- The Gram matrix in the ordinary coordinate basis is the accepted metric. -/
theorem flatPairing_gram :
    LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Fin n)) a.flatPairing.form =
      t.metric := by
  ext i j
  simpa only [flatPairing, LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply] using
    a.metric_correct i j

/-- The inverse used by both Casimir contractions is exactly the submitted one. -/
theorem flatPairing_inverse :
    (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient (Fin n)) a.flatPairing.form)⁻¹ =
      t.inverseMetric := by
  rw [a.flatPairing_gram, Matrix.inv_eq_right_inv a.metric_mul_inverse]

/-- If a curve-class family is supplied, its transported pairing agrees as
a bundled perfect pairing, including on arbitrary linear combinations. -/
theorem flatPairing_inBasis {B : Type} [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {C : StableCurveCohomology Coefficient} (Q : FixedPointClassInput a D C) :
    Q.inBasis.pairing = a.flatPairing := by
  change Q.family.pairing.comap a.equivalence = _
  rw [Q.metric]
  rfl

end AxiomaticGW.GKM.StateSpaceCertificate.Accepts
