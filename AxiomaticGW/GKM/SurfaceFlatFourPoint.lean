/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfaceBasisContraction
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GKM.SurfaceFlatSeparating
public import AxiomaticGW.GKM.SurfaceFourPointCut

/-! # The curve-class separating contraction on a submitted flat state space

Every separating cut has the canonical contraction form, with both
components indexed by their full effective classes. On the four-point
boundary, normalization of the fundamental classes suffices to identify
this contraction with the geometric pullback.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open EquivariantCoefficients Matrix TautologicalStratum GiventalNovikovGraphAction
open GiventalNovikovJet (split_bounded)
open GiventalNodeFactorization (insertFlag)
open StableArity (zero_option_fin_two)

variable {B ι : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n l r : ℕ}
    {g h u : ι → NovikovSeries D Coefficient} {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)}
    {T : ℕ → ι → NovikovSeries D Coefficient}
    {S U : Type} [Fintype S] [Fintype U] {C : StableCurveCohomology Coefficient}
    (frame : Certified D E g P Q η u)
    (c : GiventalNovikovJet.Certified D E n g h R T)
    (π : SymmetricPerfectPairing Coefficient (ι → Coefficient))
    (hη : η = (LinearMap.BilinForm.toMatrix (Pi.basisFun Coefficient ι) π.form).map
      (NovikovSeries.C D))
    (β : B) (hb : β ∈ D.bounded E)

omit [Fintype ι] [DecidableEq B] [Fintype S] in
private theorem lift_flag (a : S → ι → Coefficient) (j : ι) :
    (fun t k ↦ NovikovSeries.C D ((Option.elim t (Pi.single j 1) a) k)) =
      insertFlag j (fun s i ↦ NovikovSeries.C D (a s i)) := by
  funext t k
  cases t with
  | some s => rfl
  | none =>
    simp only [Option.elim_none, insertFlag, Option.elim'_none, Pi.single_apply,
      apply_ite (NovikovSeries.C D), map_one, map_zero]

include hη in
/-- The two tensor factors occur in the original order of the node flags.
The subtype indexes exactly the effective splittings within the window. -/
theorem flatTensor_separating_cut
    (Z : StrataRealization C l (Option S)) (V : StrataRealization C r (Option U))
    (a : S ⊕ U → ι → Coefficient) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 l Z)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 r V)) a =
    separatingCut c β hb Z V
      (fun s ↦ P *ᵥ (fun i ↦ NovikovSeries.C D (a (.inl s) i)))
      (fun t ↦ P *ᵥ (fun i ↦ NovikovSeries.C D (a (.inr t) i))) := by
  let b := Pi.basisFun Coefficient ι
  rw [frame.surface_separating_contraction_flat c _ hη]
  simp only [_root_.sum_apply, π.pairContractTarget_eq_basis_sum b _ (π.gram_mul_inv b),
    flatTensor_apply, b, Pi.basisFun_apply, lift_flag]
  rfl

include hη in
/-- The four-point separating axiom at every retained curve class, as an
equality of multilinear maps valued in the tensor product of class spaces. -/
theorem flatTensor_fourPoint
    (Z : StrataRealization C 0 (Fin 2 ⊕ Fin 2))
    (hz : Z.map (StrataModule.basis (fundamental 0 _ (StableArity.separating
      zero_option_fin_two zero_option_fin_two))) = 1)
    (V : StrataRealization C 0 (Option (Fin 2)))
    (hv : V.map (StrataModule.basis (fundamental 0 _ zero_option_fin_two)) = 1) :
    (∑ s : ↥(D.splittings β), π.pairContractTarget
      (frame.flatTensor c s.val.1 (split_bounded hb s.val s.property).1 0 V)
      (frame.flatTensor c s.val.2 (split_bounded hb s.val s.property).2 0 V)) =
    (C.separating 0 0 (Fin 2) (Fin 2) zero_option_fin_two
      zero_option_fin_two).toLinearMap.compMultilinearMap (frame.flatTensor c β hb 0 Z) := by
  apply MultilinearMap.ext
  intro a
  rw [frame.flatTensor_separating_cut c π hη β hb, LinearMap.compMultilinearMap_apply,
    AlgHom.toLinearMap_apply, flatTensor_apply, surfaceClass, fourPoint_cut c β hb Z hz V hv]
  rfl

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
