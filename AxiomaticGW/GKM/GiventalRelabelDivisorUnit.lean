/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalDivisorUnitAssembly

/-! # Flat-unit pullback in a labelled separating chart

Relabelling the entire sector preserves the orbit sum, including when two
placements coincide. The additional marking is fixed by the option equivalence.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalDivisorUnit

open GiventalGraphAction GiventalNodeFactorization GiventalNovikovJet
open GiventalNovikovGraphAction GiventalNovikovEdge

/-- Rename a finite collection of graph terms and all their external inputs together. -/
theorem rename_sector {K L I W : Type*} [CommRing K] [Algebra ℚ K] [Fintype I]
    [CommRing L] [Algebra ℚ L] {C : StableCurveCohomology L} {S V : Type}
    [Fintype S] [Fintype V] {g N : ℕ} (J : Factors N K I W) (out : K → L)
    (Z : StrataRealization C g S) (Z' : StrataRealization C g V)
    (s : StableArity g S) (v : StableArity g V) (e : S ≃ V)
    (hZ : Z.RelabelCompatible Z' s v e) (a : V → W) (xs : Finset (TautologicalStratum g S)) :
    C.rename g _ _ s v e (sector J out Z (a ∘ e) xs) =
      sector J out Z' a (xs.map ⟨_, TautologicalStratum.relabel_injective e⟩) := by
  unfold sector
  rw [map_sum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  change C.rename g _ _ s v e (_ • _) = out (J.stratumCoefficient (x.relabel e) a) • _
  rw [map_smul, J.stratumCoefficient_relabel]
  exact congrArg (_ • ·) (hZ x).symm

variable {B K I : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
    [Fintype I] [DecidableEq I] {D : EffectiveCurveMonoid B} {E N : ℕ}
    {m v : I → NovikovSeries D K} {R : ℕ → Matrix I I (NovikovSeries D K)}
    {T : ℕ → I → NovikovSeries D K}
    {C : StableCurveCohomology K} {J : StableCurveIntegration C} (F : SeparatingPushforward C J)
    (NS : NonseparatingPushforward C J) (G : GluingForgetfulCompatibility F NS)
    {A V S : Type} [Fintype A] [Fintype V] [Fintype S] {l r : ℕ}

local instance : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

include G in
open Classical in
/-- Pull back the weighted separating stratum in the original external labelling.
The two possible positions for the new marking contribute once per isomorphism class. -/
theorem forget_bridge_relabel (c : Certified D E N m v R T) (hn : 1 ≤ N)
    (out : Coefficients D K E →+ K) (s : StableArity l (Option A)) (t : StableArity r (Option V))
    (e : A ⊕ V ≃ S) (a : S → I → NovikovSeries D K)
    (Z : ∀ g V, [Fintype V] → StrataRealization C g V)
    (hb : ((bridge s t).relabel e).Compatible Z F NS)
    (hL : (leftPlacement s t).Compatible Z F NS) (hR : (rightPlacement s t).Compatible Z F NS)
    (hZ : (Z (l + r) (Option (A ⊕ V))).RelabelCompatible (Z (l + r) (Option S))
      (s.separating t).option ((StableArity.equiv e).mp (s.separating t)).option e.optionCongr) :
    C.forget (l + r) S ((StableArity.equiv e).mp (s.separating t))
      (out ((factors c).stratumCoefficient ((bridge s t).stratum.relabel e) a) •
        (Z (l + r) S).map (StrataModule.basis ((bridge s t).stratum.relabel e))) =
      sector (factors c) out (Z (l + r) (Option S)) (fun x ↦ Option.elim x 1 a)
        {((bridge s.option t).stratum.relabel ((optionSumEquivLeft A V).symm.trans e.optionCongr)),
         ((bridge s t.option).stratum.relabel ((optionSumEquivRight A V).symm.trans e.optionCongr))}
      := by
  classical
  let st := (StableArity.equiv e).mp (s.separating t)
  have he := DFunLike.congr_fun (C.forget_natural (l + r) _ _ (s.separating t) st e)
    (out ((factors c).stratumCoefficient (bridge s t).stratum (a ∘ e)) •
      (bridge s t).classValue F NS)
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply] at he
  have hx : (Z (l + r) S).map (StrataModule.basis ((bridge s t).stratum.relabel e)) =
      C.rename (l + r) _ _ (s.separating t) st e ((bridge s t).classValue F NS) :=
    GluingExpression.map_stratum_eq_classValue Z F NS _ hb
  rw [hx, Factors.stratumCoefficient_relabel, ← map_smul, he, forget_bridge F NS G c hn out s t _ Z
    hL hR]
  let ins (x : Option S) := Option.elim x 1 a
  have ha : (fun x ↦ Option.elim x 1 (a ∘ e)) = ins ∘ e.optionCongr := by
    funext x
    cases x <;> rfl
  change C.rename (l + r) _ _ _ _ e.optionCongr (sector _ _ _ _ _) = _
  rw [ha, rename_sector _ _ _ _ _ _ _ hZ ins]
  simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coeFn_mk,
    leftPlacement, rightPlacement, GluingExpression.stratum_relabel,
    TautologicalStratum.relabel_trans, ins]

end AxiomaticGW.GKM.GiventalDivisorUnit
