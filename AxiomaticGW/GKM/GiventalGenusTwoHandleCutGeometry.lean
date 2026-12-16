/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGenusTwoHandleMomentsDivisors
public import AxiomaticGW.GKM.GiventalEllipticTwoGeometricSewing
import AxiomaticGW.GKM.GiventalRationalTailRestriction

/-! # Moving the six elliptic strata to the ordered handle flags -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGenusTwoHandleCut

open GiventalEllipticTwoFrame TautologicalStratum
open GiventalGenusTwoHandle (flagsStable)
open GiventalGenusTwoHandleMoments (line flag_psi flag_kappa)
open StrataModule (basis)

local notation "S" => Option (Option (Fin 0))
local notation "t" => flagsStable (Fin 0)
local notation "δ" => GiventalGenusTwoHandleMoments.tail

open GiventalRationalTailRestriction PsiBoundaryExpansion
open StableArity (zero_option_fin_two)

/-- Flag zero is the first ordered branch, flag one the second. -/
def labels : Fin 2 ≃ S := (finSuccEquiv 1).trans (finSuccEquiv 0).optionCongr

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
variable {Z : StrataRealization C 1 (Fin 2)} {V : StrataRealization C 0 (Fin 4)}
    (G : GiventalEllipticTwoGeometricSewing.Geometry Z V)
    (L : GiventalGenusTwoHandleMoments.Geometry G.forget G.sep G.irr G.psi)

local notation "ρ" => C.rename 1 _ _ stable t labels

include G

/-- The transferred ordered loop has the full 24-fold Hodge normalization. -/
theorem image_irr : ρ (Z.map (basis irreducible)) = (24 : K) • line G.irr := by
  have h := DFunLike.congr_fun (G.irr.push_rename 0 _ _ stable t labels) 1
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one] at h
  change ρ (Z.map (basis (fundamental 0 _ _).nonseparating)) = _
  rw [G.elliptic_irr, G.normalization_one, ← h, line, smul_smul,
    ← map_ofNat (algebraMap ℚ K) 24, ← map_mul, show (24 : ℚ) * (1 / 24) = 1 by norm_num,
    map_one (algebraMap ℚ K), one_smul]

/-- The tail carrying both marked labels transfers to the section of the two flags. -/
theorem image_tail : ρ (Z.map (basis tail)) = δ G.sep := by
  rw [tail, G.elliptic_relabel]
  change ρ (C.rename 1 _ _ _ _ finSumFinEquiv (G.ellipticSplit.map
    (basis ((fundamental 1 _ handleStable).separating (fundamental 0 _ zero_option_fin_two))))) = _
  rw [G.elliptic_sep, G.elliptic_component_one, G.rational_component_one]
  let e := (finSumFinEquiv : Fin 0 ⊕ Fin 2 ≃ Fin 2)
  let r := (finTwoEquiv.symm.trans (finSuccEquiv' (1 : Fin 2))).trans (finSuccEquiv 1).symm
  change ρ (divisor G.sep handleStable zero_option_fin_two e) = _
  rw [rename_divisor, GiventalGenusTwoHandleMoments.tail, tailPush_divisor,
    ← divisor_reindex G.sep handleStable tailStable zero_option_fin_two r (e.trans labels)]
  apply divisor_eq
  rintro (_ | _) <;> rfl

include L

/-- The smooth translation is pulled to twice the line plus the tail. -/
theorem image_kappa : ρ (Z.map (basis (kappaGenerator 1 _ stable 1))) =
    (2 : K) • line G.irr + δ G.sep := by
  rw [Z.map_kappaGenerator G.ellipticNew G.forget G.psi stable 1 G.elliptic_kappa
    G.elliptic_new_psi G.elliptic_new_one, G.psi.kappa_rename,
    show ((1 : ℕ+) : ℕ) = 1 by rfl, flag_kappa L, map_ofNat]

/-- Each original cotangent transfers to the line plus the tail. -/
theorem image_psi (j : Fin 2) : ρ (Z.map (basis (psi j))) = line G.irr + δ G.sep := by
  have he := Z.map_addLegPsi_single G.psi stable G.elliptic_psi (fundamental 1 _ stable) j 1
  rw [G.elliptic_one, one_mul, pow_one] at he
  simp only [fundamental, addLegPsi_oneVertex, ← Pi.zero_def, zero_add] at he
  rw [psi, he, G.psi.rename_psi, flag_psi L]

end AxiomaticGW.GKM.GiventalGenusTwoHandleCut
