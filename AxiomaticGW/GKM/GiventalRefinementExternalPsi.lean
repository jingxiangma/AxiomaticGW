/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalMarkedExternalPsi

/-! # External cotangents in the numbered common-refinement sum

Every input contraction preserves the original labelled legs. Multiplying by an
external cotangent monomial translates the exponent of each output polynomial
term and leaves its signed coefficient and automorphism denominator unchanged.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalRefinementExternalPsi
open GiventalNodeOrbits GiventalBoundaryLifts GiventalBoundaryContraction GiventalBoundaryType
open GiventalRefinementDecoration GiventalRefinementTerms GiventalRefinementOrbits
open GiventalRefinementEnumeration GiventalRefinementPacket GiventalMarkedExternalPsi
variable {S : Type} [Fintype S] {G H : DecoratedStableGraph S}

/-- Exponents of an external monomial in the variables of a numbered incidence graph. -/
private def legPowers (G : DecoratedStableGraph S) (k : S → ℕ) : Symbol G →₀ ℕ :=
  ∑ s, Finsupp.single (.leg s) (k s)

private theorem powers_leg (k : S → ℕ) (s : S) : legPowers G k (.leg s) = k s := by
  classical
  simp only [legPowers, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Variable.leg.injEq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem powers_flag (k : S → ℕ) (t : Flag G) : legPowers G k (.flag t) = 0 := by
  classical
  simp only [legPowers, Finsupp.coe_finsetSum, Finset.sum_apply, ne_eq, reduceCtorEq,
    not_false_eq_true, Finsupp.single_eq_of_ne, Finset.sum_const_zero]

private theorem powers_kappa (k : S → ℕ) (v : Vertex G) (i : ℕ+) :
    legPowers G k (.kappa v i) = 0 := by
  classical
  simp only [legPowers, Finsupp.coe_finsetSum, Finset.sum_apply, ne_eq, reduceCtorEq,
    not_false_eq_true, Finsupp.single_eq_of_ne, Finset.sum_const_zero]

private theorem term_add (t : Flag G) (u : Symbol G →₀ ℕ) (k : S → ℕ) :
    term G t (u + legPowers G k) = add k (term G t u) := by
  apply Quotient.sound
  refine ⟨{ graphIso := StableGraphCode.Iso.refl G.graph
            legPsiPower_comm := ?_
            halfEdgePsiPower_comm := ?_
            kappaPower_comm := ?_ }, rfl⟩
  · intro v i
    exact ((congrArg (u (.kappa v i) + ·) (powers_kappa k v i)).trans (add_zero _)).symm
  · intro s
    exact (congrArg (u (.leg s) + ·) (powers_leg k s)).symm
  · intro j b
    exact ((congrArg (u (.flag (j, b)) + ·) (powers_flag k (j, b))).trans (add_zero _)).symm

private def mapsEquiv (k : S → ℕ) : Maps G H ≃ Maps G (H.addLegPsi k) where
  toFun m := ⟨m.boundary, m.input, m.paired, m.cover⟩
  invFun m := ⟨m.boundary, m.input, m.paired, m.cover⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def vertices (k : S → ℕ) {m : Maps G H} :
    VertexMap m ≃ VertexMap (mapsEquiv k m) where
  toFun f := ⟨f.toFun, f.incident, f.same, f.onto⟩
  invFun f := ⟨f.toFun, f.incident, f.same, f.onto⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem contracts (m : Maps G H) (k : S → ℕ) :
    ContractsTo (mapsEquiv k m) ↔ ContractsTo m := by
  constructor
  · rintro ⟨f, leg, genus⟩
    exact ⟨(vertices k).symm f, leg, genus⟩
  · rintro ⟨f, leg, genus⟩
    exact ⟨vertices k f, leg, genus⟩

private theorem shiftPolynomial (m : Maps G H) (f : VertexMap m) (k : S → ℕ) :
    polynomial (mapsEquiv k m) (vertices k f) =
      polynomial m f * MvPolynomial.monomial (legPowers G k) 1 := by
  let x := MvPolynomial.X (R := ℚ) (σ := Symbol G)
  have leg : (∏ s, x (.leg s) ^ k s) = MvPolynomial.monomial (legPowers G k) 1 := by
    simp only [x, MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_one, legPowers]
  change ((∏ s, x (.leg s) ^ (H.legPsiPower s + k s)) * _ * _) * _ = _
  simp only [pow_add, Finset.prod_mul_distrib, leg]
  unfold polynomial transfer monomial
  ac_rfl

private theorem shiftCollect (m : Maps G H) (f : VertexMap m) (k : S → ℕ) :
    collect (mapsEquiv k m) (vertices k f) = shift ℚ k (collect m f) := by
  classical
  let P := polynomial m f
  let a := legPowers G k
  have support : (P * MvPolynomial.monomial a 1).support = P.support.map (addRightEmbedding a) :=
    AddMonoidAlgebra.support_coeff_mul_single P _ (fun y ↦ by rw [mul_one]) _
  simp only [collect, shiftPolynomial, map_sum, shift_single]
  rw [support, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro u _
  change Finsupp.single (term G m.boundary (u + a)) ((P * MvPolynomial.monomial a 1).coeff (u+a)) =
    Finsupp.single (add k (term G m.boundary u)) (P.coeff u)
  rw [MvPolynomial.coeff_mul_monomial, mul_one, term_add]

private theorem shiftContribution (m : Maps G H) (k : S → ℕ) :
    markedContribution (mapsEquiv k m) = shift ℚ k (markedContribution m) := by
  classical
  by_cases h : Nonempty (VertexMap m)
  · rw [markedContribution_eq m h.some, markedContribution_eq _ (vertices k h.some), shiftCollect]
  · have no : ¬ Nonempty (VertexMap (mapsEquiv k m)) := fun ⟨f⟩ ↦ h ⟨(vertices k).symm f⟩
    simp only [markedContribution, dif_neg no, dif_neg h, map_zero]

/-- The actual raw common-refinement sum commutes with simultaneous external
cotangent shifts, for both connected and separating ordered boundaries. -/
theorem rawBasis_addLegPsi {g : ℕ} (x : TautologicalStratum g S) (B : OrderedBoundary S)
    (k : S → ℕ) : rawBasis (x.addLegPsi k) B = shift ℚ k (rawBasis x B) := by
  classical
  induction x using Quotient.inductionOn with
  | h x =>
    obtain ⟨H, rfl⟩ := x
    change rawBasis (TautologicalStratum.mk (H.addLegPsi k) rfl) B =
      shift ℚ k (rawBasis (TautologicalStratum.mk H rfl) B)
    simp only [rawBasis_mk, map_sum, map_smul, Finset.sum_filter, apply_ite, map_zero]
    apply Finset.sum_congr rfl
    intro x _
    let G := bare x.out.1.graph
    apply congrArg (_ • ·)
    symm
    apply Fintype.sum_equiv (mapsEquiv (G := G) (H := H) k)
    intro m
    simp only [contracts, shiftContribution]
    rfl

end AxiomaticGW.GKM.GiventalRefinementExternalPsi
