/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.StateSpaceCertificate
public import AxiomaticGW.GKM.FixedPointTFT
public import AxiomaticGW.GW.Descendants.CurveClassImport

/-! # Importing full curve-class tensors through a checked GKM state frame

The zero-class three-point tensor binds the supplied family to its split
Frobenius algebra. Separating and nonseparating gluing at other curve classes
come from the supplied class family. Curve classes keep their original type.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM

open EquivariantCoefficients StateSpaceCertificate Matrix
variable {n : ℕ} {r : Request n} {t : Tables n}
    {B : Type} [AddCancelCommMonoid B] {D : EffectiveCurveMonoid B}
    {C : StableCurveCohomology Coefficient}

/-- Class-valued input in fixed-point coordinates for an independently accepted state frame.
The three-point comparison fixes the multiplication at curve class zero. -/
structure FixedPointClassInput (frame : Accepts r t) (D : EffectiveCurveMonoid B)
    (C : StableCurveCohomology Coefficient) where
  /-- All primary classes with their relabelling, flat-unit and sewing proofs. -/
  family : CurveClassCohFT Coefficient (Fin n → Coefficient) B D C
  /-- All nodes contract with the inverse Euler metric. -/
  metric : family.pairing = (FixedPointAlgebra.algebra frame.eulerUnits).pairing
  /-- The unit has value one at each fixed point. -/
  flatUnit : family.unit = 1
  /-- The zero-class three-point correlator on the ordered idempotents. -/
  classicalTriple : ∀ i : Fin 3 → Fin n,
    family.omega 0 (Fin 3) StableArity.zero_fin_three 0 (fun s ↦ Pi.single (i s) 1) =
      algebraMap Coefficient (C.H 0 (Fin 3))
        ((FixedPointAlgebra.algebra frame.eulerUnits).correlator 0 (Fin 3)
          (fun s ↦ Pi.single (i s) 1))

namespace FixedPointClassInput

variable {frame : Accepts r t} (Q : FixedPointClassInput frame D C)

/-- Primary classes and both gluing operations transported to the requested surface basis. -/
def inBasis : CurveClassCohFT Coefficient (Fin n → Coefficient) B D C :=
  Q.family.comap frame.equivalence

/-- The resulting metric equals the accepted table at every pair of basis labels. -/
theorem metric_inBasis (i j : Fin n) :
    Q.inBasis.pairing.form (Pi.single i 1) (Pi.single j 1) = t.metric i j := by
  change (Q.family.pairing.comap frame.equivalence).form _ _ = _
  rw [Q.metric, frame.metric_correct]

/-- The flat unit is the basis state designated by the held request. -/
theorem unit_inBasis : Q.inBasis.unit = Pi.single r.unitIndex 1 := by
  change frame.equivalence.symm Q.family.unit = _
  rw [Q.flatUnit]
  exact frame.unit_correct

/-- In degree zero the transported three-point class pairs the *transported*
product with the third insertion, even for arbitrary equivariant linear combinations. -/
theorem triple_inBasis (a : Fin 3 → Fin n → Coefficient) :
    Q.inBasis.omega 0 (Fin 3) StableArity.zero_fin_three 0 a =
      algebraMap Coefficient (C.H 0 (Fin 3))
        (Q.inBasis.pairing.form
          (StateSpaceTransport.product frame.equivalence (a 0) (a 1)) (a 2)) := by
  let A := FixedPointAlgebra.algebra frame.eulerUnits
  have triple : Q.family.omega 0 (Fin 3) StableArity.zero_fin_three 0 =
      (Algebra.linearMap Coefficient (C.H 0 (Fin 3))).compMultilinearMap
        (A.correlator 0 (Fin 3)) := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin n))
    intro i
    simp only [Pi.basisFun_apply, LinearMap.compMultilinearMap_apply]
    exact Q.classicalTriple i
  change Q.family.omega 0 (Fin 3) _ 0 (fun s ↦ frame.equivalence (a s)) = _
  rw [triple]
  change algebraMap _ _ (A.correlator 0 (Fin 3) _) =
    algebraMap _ _ (Q.family.pairing.form (frame.equivalence _) (frame.equivalence (a 2)))
  rw [A.correlator_zero_fin_three_apply, StateSpaceTransport.restriction_product, Q.metric]

/-- The accepted restriction matrix acts on every marked insertion before integration. -/
theorem ancestor_inBasis (P : PsiClasses C) (I : StableCurveIntegration C)
    (g : ℕ) (S : Type) [Fintype S] (h : StableArity g S) (β : B) (k : S → ℕ)
    (a : S → Fin n → Coefficient) :
    Q.inBasis.ancestor P I g S h β k a =
      Q.family.ancestor P I g S h β k (fun s ↦ t.restrictions *ᵥ a s) := rfl

end FixedPointClassInput
end AxiomaticGW.GKM
