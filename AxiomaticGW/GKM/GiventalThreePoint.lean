/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalGraphAction
public import AxiomaticGW.GKM.GiventalNovikovGraphAction
public import AxiomaticGW.GKM.GiventalNovikovInverse
public import AxiomaticGW.Tautological.BasicStrata

/-! # Genus-zero three-point normalization of the graph action

On the three-pointed rational curve the entire sum is the undecorated
one-vertex graph. In the normalized marked basis the action therefore
recovers the input Frobenius cubic, with its full moving Novikov metric.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalGraphAction.Factors
open TautologicalStratum
variable {K L ι W : Type*} [CommRing K] [Algebra ℚ K] [Fintype ι] [CommRing L] [Algebra ℚ L]
variable {N : ℕ} {C : StableCurveCohomology L}

/-- At every stable arity the sole stratum of codimension zero is the undecorated corolla. -/
theorem eq_fundamental_of_codimension_zero {g : ℕ} {S : Type} [Fintype S] (st : StableArity g S)
    (x : TautologicalStratum g S) (hx : x.codimension ≤ 0) : x = fundamental g S st := by
  induction x using Quotient.inductionOn with
  | h P =>
    obtain ⟨G, hG⟩ := P
    change G.codimension ≤ 0 at hx
    have he := Nat.eq_zero_of_le_zero (G.edgeCount_le_codimension.trans hx)
    have hv : G.graph.vertexCount = 1 := by
      have := G.graph.vertexCount_le_edgeCount_add_one
      have := G.graph.vertexCount_pos
      omega
    have triv (v w : Fin G.graph.vertexCount) : v = w := Fin.ext (by
      have := v.isLt
      have := w.isLt
      omega)
    have hgen (v : Fin G.graph.vertexCount) : g = G.graph.genus v := by
      have hsum : (∑ w, G.graph.genus w) = G.graph.genus v :=
        Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun w _ hw ↦ (hw (triv w v)).elim)
      simpa only [StableGraphCode.totalGenus, StableGraphCode.firstBetti, hsum, he, hv,
        Nat.zero_add, Nat.sub_self, Nat.add_zero] using hG.symm
    apply Quotient.sound
    change Nonempty (G.Iso (DecoratedStableGraph.oneVertex g S st 0 (fun _ ↦ 0)))
    exact ⟨{
      graphIso := {
        vertexEquiv := finCongr hv
        edgeEquiv := finCongr he
        branchEquiv := fun _ ↦ Equiv.refl _
        legVertex_comm := fun _ ↦ @Subsingleton.elim (Fin 1) _ _ _
        endpoint_comm := fun j _ ↦ Fin.elim0 (finCongr he j)
        genus_comm := hgen }
      kappaPower_comm := fun v k ↦ (G.kappaPower_eq_zero_of_codimension_lt v k
        (lt_of_le_of_lt hx k.pos)).symm
      legPsiPower_comm := fun s ↦ (Nat.eq_zero_of_le_zero (((jet_bounds G).2.1 s).trans hx)).symm
      halfEdgePsiPower_comm := fun j _ ↦ Fin.elim0 (finCongr he j) }⟩

variable {S : Type} [Fintype S]

/-- All marked legs have fixed labels and there are no internal flags to permute. -/
theorem decoratedCorolla_automorphismCount (genus : ℕ) (st : StableArity genus S)
    (κ : ℕ+ →₀ ℕ) (p : S → ℕ) :
    (DecoratedStableGraph.oneVertex genus S st κ p).automorphismCount = 1 := by
  classical
  let G := DecoratedStableGraph.oneVertex genus S st κ p
  letI := DecoratedStableGraph.isoFintype G G
  change G.automorphismCount = 1
  rw [DecoratedStableGraph.automorphismCount_eq_card, Fintype.card_eq_one_iff]
  refine ⟨DecoratedStableGraph.Iso.refl G, fun f ↦ ?_⟩
  apply DecoratedStableGraph.Iso.ext
  apply StableGraphCode.Iso.ext
  · apply Equiv.ext
    intro v
    exact @Subsingleton.elim (Fin 1) _ _ _
  · apply Equiv.ext
    intro e
    exact Fin.elim0 (show Fin 0 from e)
  · funext e
    exact Fin.elim0 (show Fin 0 from e)

/-- The fundamental stratum has the same trivial automorphism group. -/
theorem corolla_automorphismCount (genus : ℕ) (st : StableArity genus S) :
    (DecoratedStableGraph.oneVertex genus S st 0 (fun _ ↦ 0)).automorphismCount = 1 :=
  decoratedCorolla_automorphismCount genus st _ _

/-- The coefficient of any decorated single vertex is the sum over its one colour. -/
theorem oneVertex_coefficient (J : Factors N K ι W) (genus : ℕ) (st : StableArity genus S)
    (κ : ℕ+ →₀ ℕ) (p : S → ℕ) (a : S → W) :
    J.coefficient (DecoratedStableGraph.oneVertex genus S st κ p) a =
      ∑ i, J.vertex i genus κ * ∏ s, J.leg (p s) i (a s) := by
  rw [coefficient, decoratedCorolla_automorphismCount, Nat.cast_one, inv_one, map_one, one_mul]
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι)
  intro c
  change ((∏ v : Fin 1, J.vertex (c v) genus κ) * ∏ s, J.leg (p s) (c 0) (a s)) *
    (∏ j : Fin 0, _) = J.vertex (c 0) genus κ * ∏ s, J.leg (p s) (c 0) (a s)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one]

/-- A single vertex color remains. Each insertion enters through its constant leg. -/
theorem fundamental_coefficient (J : Factors N K ι W) (genus : ℕ)
    (st : StableArity genus S) (a : S → W) :
    J.stratumCoefficient (fundamental genus S st) a =
      ∑ i, J.vertex i genus 0 * ∏ s, J.leg 0 i (a s) := by
  let G := DecoratedStableGraph.oneVertex genus S st 0 (fun _ ↦ 0)
  change (if G.codimension ≤ N then J.coefficient G a else 0) = _
  have hd : G.codimension = 0 := fundamental_codimension genus S st
  rw [hd, if_pos (Nat.zero_le _)]
  exact oneVertex_coefficient J genus st 0 (fun _ ↦ 0) a

/-- Only the fundamental stratum survives in the complete three-point class, at every
jet order. The statement applies before choosing a normalization of its realization. -/
theorem graphClass_threePoint (J : Factors N K ι W) (out : K → L)
    (Z : StrataRealization C 0 (Fin 3)) (a : Fin 3 → W) :
    J.graphClass out 0 Z a =
      out (∑ i, J.vertex i 0 0 * ∏ s, J.leg 0 i (a s)) •
        Z.map (StrataModule.basis (fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  classical
  unfold graphClass
  rw [Finset.sum_eq_single (fundamental 0 (Fin 3) StableArity.zero_fin_three),
    fundamental_coefficient]
  · intro x _ hx
    have hd : 0 < x.codimension := lt_of_not_ge (fun h ↦
      hx (eq_fundamental_of_codimension_zero StableArity.zero_fin_three x h))
    rw [C.eq_zero_of_dimension_lt 0 (Fin 3) StableArity.zero_fin_three _ _ (Z.map_basis_degree x)
      (by rwa [StableArity.dimension_zero_fin_three]), smul_zero]
  · intro hn
    exact (hn ((@mem_boundedStrata (Fin 3) _ (Classical.decEq _) _ _ _).mpr
      ((fundamental_codimension ..).trans_le (Nat.zero_le _)))).elim

end AxiomaticGW.GKM.GiventalGraphAction.Factors

namespace AxiomaticGW.GKM.GiventalGraphAction
variable {K ι : Type*} [Field K] [Algebra ℚ K] [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K} {C : StableCurveCohomology K}

omit [Algebra ℚ K] in
theorem leg_zero (c : GiventalJet.Certified N e R T) (i : ι) (a : ι → K) :
    leg e R 0 i a = a i := by
  simp only [leg, c.normalized, pow_zero, one_mul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_inv_cancel₀ (c.euler_ne i)]

/-- All three insertions recover the fixed-idempotent Frobenius cubic on the fundamental
class. -/
theorem threePoint (c : GiventalJet.Certified N e R T) (Z : StrataRealization C 0 (Fin 3))
    (a : Fin 3 → ι → K) : graphClass c 0 Z a =
      (∑ i, (e i)⁻¹ * ∏ s, a s i) • Z.map (StrataModule.basis
        (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [graphClass, Factors.graphClass_threePoint]
  simp only [factors, pow_zero, mul_one, translation_zero, leg_zero c, id_eq]

/-- Inserting the flat unit into the three-point function recovers the actual
localized Frobenius pairing for the two remaining states. -/
theorem threePoint_unit (c : GiventalJet.Certified N e R T) (Z : StrataRealization C 0 (Fin 3))
    (a b : ι → K) : graphClass c 0 Z ![1,a,b] =
      (FixedPointAlgebra.algebra (fun i ↦ Units.mk0 (e i) (c.euler_ne i))).pairing.form a b •
        Z.map (StrataModule.basis
          (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [threePoint]
  apply congrArg (· • _)
  change _ = FixedPointAlgebra.counit (fun i ↦ Units.mk0 (e i) (c.euler_ne i)) (a * b)
  simp only [FixedPointAlgebra.counit_apply, Units.val_inv_eq_inv_val, Units.val_mk0,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.one_apply, one_mul, Pi.mul_apply]
  rfl

/-- For a realization sending the fundamental class to one, the flat-unit three-point
class is the algebra image of the Frobenius pairing. -/
theorem threePoint_normalization (c : GiventalJet.Certified N e R T)
    (Z : StrataRealization C 0 (Fin 3))
    (hZ : Z.map (StrataModule.basis
      (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) = 1)
    (a b : ι → K) : graphClass c 0 Z ![1,a,b] =
      algebraMap K (C.H 0 (Fin 3))
        ((FixedPointAlgebra.algebra (fun i ↦ Units.mk0 (e i) (c.euler_ne i))).pairing.form
          a b) := by
  rw [threePoint_unit, hZ, Algebra.smul_def, mul_one]

end AxiomaticGW.GKM.GiventalGraphAction

namespace AxiomaticGW.GKM.GiventalNovikovGraphAction
open GiventalNovikovEdge GiventalNovikovJet

variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E N : ℕ}
variable {g h : ι → NovikovSeries D K} {R : ℕ → Matrix ι ι (NovikovSeries D K)}
  {T : ℕ → ι → NovikovSeries D K} {C : StableCurveCohomology K}
local instance threePointRatAlgebra : Algebra ℚ (Coefficients D K E) := rationalAlgebra D K E

/-- The moving metric and inverse metric cancel on the normalized constant leg. -/
theorem leg_zero (c : Certified D E N g h R T) (i : ι) (a : ι → NovikovSeries D K) :
    (factors c).leg 0 i a = project D E (a i) := by
  have entry (j) : project D E (R 0 j i) = (1 : Matrix ι ι (Coefficients D K E)) j i :=
    congrFun (congrFun (normalized c) j) i
  simp only [factors, inverseLeg, pow_zero, one_mul, entry, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    (laws c).reciprocal i]

/-- At every reported effective class, the cubic is the corresponding coefficient of
the moving Frobenius trace of the three Novikov-valued states. -/
theorem threePoint (c : Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 3)) (a : Fin 3 → ι → NovikovSeries D K) :
    graphClass c β hβ 0 Z a = ((∑ i, g i * ∏ s, a s i) β) • Z.map (StrataModule.basis
      (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  have hv (i : ι) : (factors c).vertex i 0 0 = project D E (g i) := by
    simp only [factors, pow_zero, mul_one, GiventalGraphAction.translation_zero]
  rw [graphClass, GiventalGraphAction.Factors.graphClass_threePoint]
  simp only [hv, leg_zero, ← map_prod, ← map_mul, ← map_sum, coeffAt_project]

/-- A unit insertion in the three-point series recovers each retained coefficient of
the moving metric, including the curve-class distributions of the two remaining states. -/
theorem threePoint_unit (c : Certified D E N g h R T) (β : B) (hβ : β ∈ D.bounded E)
    (Z : StrataRealization C 0 (Fin 3)) (a b : ι → NovikovSeries D K) :
    graphClass c β hβ 0 Z ![1,a,b] =
      ((∑ i, g i * (a i * b i)) β) • Z.map (StrataModule.basis
        (TautologicalStratum.fundamental 0 (Fin 3) StableArity.zero_fin_three)) := by
  rw [threePoint]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.one_apply, one_mul]
  rfl

end AxiomaticGW.GKM.GiventalNovikovGraphAction
