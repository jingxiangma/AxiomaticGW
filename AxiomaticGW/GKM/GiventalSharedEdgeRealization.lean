/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalSharedEdgeExpansion
public import AxiomaticGW.GKM.GiventalCorollaSeparatingRealization
public import AxiomaticGW.GKM.GiventalCorollaHandleRealization

/-! # Cotangent excess on the ordered normalization of a divisor

Cutting the two terms of the shared-edge expansion adds one cotangent at the
first and second new marking, respectively. The original leg powers and vertex
kappa monomials survive unchanged. Compatibility with leg psi multiplication
then evaluates the self-intersection factor in normalization cohomology.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalSharedEdgeRealization

open GiventalBoundaryType GiventalRefinementEnumeration GiventalRefinementOrbits
open GiventalRefinementTerms GiventalRefinementDecoration GiventalRefinementPacket
open GiventalSharedEdgeExpansion GiventalRefinementSeparatingRealization
open GiventalCorollaSeparatingRealization
open scoped TensorProduct
variable {S : Type} [Fintype S] (B : OrderedBoundary S) {D : DecoratedStableGraph S}

private def plusFlag (u : Exponent B) (b : Fin 2) : Exponent B :=
  u + Finsupp.single (.flag (B.edge, b)) 1

open Classical in
private theorem plusFlag_apply (u : Exponent B) (b : Fin 2) (z : Symbol (bare B.graph)) :
    plusFlag B u b z = u z + if Variable.flag (B.edge, b) = z then 1 else 0 := by
  rw [plusFlag, Finsupp.add_apply, Finsupp.single_apply]
  rfl

private theorem kappa_plusFlag (u : Exponent B) (b : Fin 2) (v : B.Vertex) :
    (decorate (bare B.graph) (plusFlag B u b)).kappaPower v =
      (decorate (bare B.graph) u).kappaPower v := by
  ext j
  change plusFlag B u b (.kappa v j) = u (.kappa v j)
  rw [plusFlag_apply, if_neg (by intro eq; cases eq), add_zero]

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}

private theorem extend_signed (i : D.graph.Iso B.graph) :
    let u := exponents B i
    extend K (signedExcess B i (B.edge, B.first)) =
      -(Finsupp.single (term (bare B.graph) (B.edge, B.first) (plusFlag B u B.first)) 1 +
        Finsupp.single (term (bare B.graph) (B.edge, B.first)
          (plusFlag B u (Equiv.swap 0 1 B.first))) 1) := by
  classical
  dsimp only
  ext q
  simp only [extend_apply, signedExcess, Finsupp.neg_apply, Finsupp.add_apply, map_neg, map_add,
    plusFlag, GiventalBoundaryLifts.mate, Finsupp.single_apply, apply_ite (algebraMap ℚ K),
    map_one, map_zero]

variable (h : left B ≠ right B)

/-- Decorated corolla on the component carrying branch b. The original external
labels are restricted to that component, and its exposed flag is labelled none. -/
def side (u : Exponent B) (b : Fin 2) :=
  TautologicalStratum.oneVertex _ _ (factor_stable B h b)
    ((decorate (bare B.graph) u).kappaPower (B.graph.endpoint B.edge b)) (powers B u b)

open Classical in
private theorem side_plus_same (u : Exponent B) (b : Fin 2) :
    side B h (plusFlag B u b) b = (side B h u b).addLegPsi (Pi.single none 1) := by
  unfold side
  rw [TautologicalStratum.addLegPsi_oneVertex, kappa_plusFlag]
  congr 1
  funext a
  cases a with
  | none =>
    simp only [powers, Option.elim'_none, plusFlag, Finsupp.add_apply, Finsupp.single_eq_same,
      Pi.add_apply, Pi.single_eq_same]
  | some a =>
    simp only [powers, Option.elim'_some, plusFlag, Finsupp.add_apply, Finsupp.single_eq_of_ne
      (by simp : Variable.leg a.val ≠ (.flag (B.edge,b) : Symbol (bare B.graph))),
      Pi.add_apply, Pi.single_eq_of_ne (by simp : some a ≠ none)]

private theorem side_plus_other (u : Exponent B) {a b : Fin 2} (hne : a ≠ b) :
    side B h (plusFlag B u a) b = side B h u b := by
  unfold side
  rw [kappa_plusFlag]
  congr 1
  funext z
  cases z with
  | none =>
    have diff : (Variable.flag (B.edge, b) : Symbol (bare B.graph)) ≠ .flag (B.edge, a) :=
      fun e ↦ hne (congrArg Prod.snd (Variable.flag.inj e)).symm
    simp only [powers, Option.elim'_none, plusFlag, Finsupp.add_apply,
      Finsupp.single_eq_of_ne diff, add_zero]
  | some z =>
    simp only [powers, Option.elim'_some, plusFlag, Finsupp.add_apply, Finsupp.single_eq_of_ne
      (by simp : Variable.leg z.val ≠ (.flag (B.edge,a) : Symbol (bare B.graph))), add_zero]

variable (ZL : StrataRealization C (B.graph.genus (left B)) (Option (Mark B (left B))))
    (ZR : StrataRealization C (B.graph.genus (right B)) (Option (Mark B (right B))))

private theorem separating_term (u : Exponent B) :
    realize B ZL ZR h (Finsupp.single (term (bare B.graph) (B.edge,B.first) u) 1) =
      ZL.map (StrataModule.basis (side B h u B.first)) ⊗ₜ[K]
        ZR.map (StrataModule.basis (side B h u (Equiv.swap 0 1 B.first))) := by
  let f := decorationContraction B u
  rw [show term (bare B.graph) (B.edge, B.first) u =
    Quotient.mk _ ⟨decorate (bare B.graph) u, (B.edge, B.first)⟩ from rfl,
    realize_single B _ _ h f, one_smul]
  change ZL.map (StrataModule.basis (component B f (partition B f h) B.first rfl)) ⊗ₜ[K]
    ZR.map (StrataModule.basis (component B f (partition B f h) (Equiv.swap 0 1 B.first) rfl)) = _
  erw [component_oneVertex B h u B.first, component_oneVertex B h u (Equiv.swap 0 1 B.first)]
  rfl

open Classical in
/-- The realized shared edge adds one psi power on either factor's new marking,
with separate decorated corolla basis classes on the two components. -/
theorem separating_basis (i : D.graph.Iso B.graph) :
    let L := side B h (exponents B i) B.first
    let R := side B h (exponents B i) (Equiv.swap 0 1 B.first)
    realize B ZL ZR h (extend K (signedExcess B i (B.edge, B.first))) =
      -((ZL.map (StrataModule.basis (L.addLegPsi (Pi.single none 1))) ⊗ₜ[K]
          ZR.map (StrataModule.basis R)) +
        (ZL.map (StrataModule.basis L) ⊗ₜ[K]
          ZR.map (StrataModule.basis (R.addLegPsi (Pi.single none 1))))) := by
  dsimp only
  have diff : ∀ b : Fin 2, Equiv.swap 0 1 b ≠ b := by decide +kernel
  rw [extend_signed B, map_neg, map_add, separating_term, separating_term,
    side_plus_same, side_plus_other B h _ (diff B.first).symm,
    side_plus_other B h _ (diff B.first), side_plus_same]

/-- On a separating normalization the signed excess is multiplication of the
two decorated corollas by the negative sum of the left and right branch psi classes. -/
theorem separating_psi (P : PsiClasses C)
    (hpL : ZL.LegPsiCompatible P (factor_stable B h B.first))
    (hpR : ZR.LegPsiCompatible P (factor_stable B h (Equiv.swap 0 1 B.first)))
    (i : D.graph.Iso B.graph) :
    let u := exponents B i
    let L := side B h u B.first
    let R := side B h u (Equiv.swap 0 1 B.first)
    realize B ZL ZR h (extend K (signedExcess B i (B.edge, B.first))) =
      -((ZL.map (StrataModule.basis L) ⊗ₜ[K] ZR.map (StrataModule.basis R)) *
        (inclL B (psiSide B h P B.first none) +
          inclR B (psiSide B h P (Equiv.swap 0 1 B.first) none))) := by
  classical
  dsimp only
  rw [separating_basis B h ZL ZR, ZL.map_addLegPsi_single P _ hpL,
    ZR.map_addLegPsi_single P _ hpR, pow_one, pow_one]
  simp only [inclL, inclR, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

open GiventalCorollaHandleRealization
variable {g : ℕ} (s : StableArity (g + 1) S)

/-- The sole corolla after separating the two branches of a loop, with both
new labels, every original label, and the original vertex kappa monomial. -/
def handleSide (u : Symbol (graph s) →₀ ℕ) :=
  TautologicalStratum.oneVertex g _ (StableArity.double_option_iff.mpr s)
    ((decorate (graph s) u).kappaPower (0 : Fin 1)) (cutPowers s u)

open Classical in
private theorem handle_plus (u : Symbol (graph s) →₀ ℕ) (b : Fin 2) :
    handleSide s (plusFlag (OrderedBoundary.handle s) u b) =
      (handleSide s u).addLegPsi (Pi.single (if b = 0 then none else some none) 1) := by
  unfold handleSide
  rw [TautologicalStratum.addLegPsi_oneVertex, kappa_plusFlag]
  congr 1
  funext a
  fin_cases b <;> rcases a with _ | (_ | a) <;>
    simp only [cutPowers, StableGraphCode.cutMark, plusFlag_apply, Pi.add_apply]
  all_goals simp only [OrderedBoundary.handle, Fin.mk_one, one_ne_zero, ↓reduceIte,
    Pi.single_eq_same, reduceCtorEq, add_zero]
  all_goals first
    | rfl
    | (erw [if_pos (by rfl)]; rfl)
    | erw [if_neg (by intro eq; cases eq), add_zero]

variable (Z : StrataRealization C g (Option (Option S)))

private theorem handle_term (u : Symbol (graph s) →₀ ℕ) :
    let B := OrderedBoundary.handle s
    GiventalRefinementHandleRealization.realize Z
      (Finsupp.single (term (graph s) (B.edge, B.first) u) 1) =
        Z.map (StrataModule.basis (handleSide s u)) := by
  dsimp only
  rw [GiventalRefinementHandleRealization.realize_single, cut_term, Option.elim_some, one_smul]
  rfl

open Classical in
/-- At a loop the two terms add one power at none and some none on the
same connected normalized corolla. -/
theorem handle_basis (i : D.graph.Iso (OrderedBoundary.handle s).graph) :
    let B := OrderedBoundary.handle s
    let L := handleSide s (exponents B i)
    GiventalRefinementHandleRealization.realize Z (extend K (signedExcess B i (B.edge, B.first))) =
      -(Z.map (StrataModule.basis (L.addLegPsi (Pi.single none 1))) +
        Z.map (StrataModule.basis (L.addLegPsi (Pi.single (some none) 1)))) := by
  dsimp only
  rw [extend_signed, map_neg, map_add, handle_term, handle_term, handle_plus, handle_plus]
  rfl

/-- The actual connected cut multiplies the decorated corolla by the negative
sum of the two independently labelled branch psi classes. -/
theorem handle_psi (P : PsiClasses C)
    (hp : Z.LegPsiCompatible P (StableArity.double_option_iff.mpr s))
    (i : D.graph.Iso (OrderedBoundary.handle s).graph) :
    let B := OrderedBoundary.handle s
    let L := handleSide s (exponents B i)
    let ψ := P.psi g (Option (Option S)) (StableArity.double_option_iff.mpr s)
    GiventalRefinementHandleRealization.realize Z (extend K (signedExcess B i (B.edge, B.first))) =
      -(Z.map (StrataModule.basis L) * (ψ none + ψ (some none))) := by
  classical
  dsimp only
  rw [handle_basis, Z.map_addLegPsi_single P _ hp, Z.map_addLegPsi_single P _ hp, pow_one, pow_one,
    mul_add]

end AxiomaticGW.GKM.GiventalSharedEdgeRealization
