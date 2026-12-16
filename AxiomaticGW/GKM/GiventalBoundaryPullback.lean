/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.CohFT.ForgetfulNonseparatingKappa
public import AxiomaticGW.CohFT.PsiGluing
public import AxiomaticGW.GKM.GiventalThreePoint

/-!
# First-order smooth Givental terms on a nonseparating boundary

A smooth corolla can acquire one cotangent degree either on an external leg
or from forgetting one translation marking of power two. Under pullback to
the ordered normalization, the external labels stay on the old markings and
the vertex kappa restricts to the kappa of the normalization. We first
derive the latter identity after pairing against every source insertion,
using proper composition and projection. Source Poincaré duality then
gives equality of classes. The two new branches carry no leg insertions.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.GiventalBoundaryPullback
open GiventalGraphAction

variable {K : Type} [Field K] [Algebra ℚ K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Type} [Fintype S] [DecidableEq S] {N : ℕ}
    {e : ι → K} {R : ℕ → Matrix ι ι K} {T : ℕ → ι → K}

omit [Fintype ι] [DecidableEq ι] in
/-- Forgetting a single `psi²` marking contributes the literal second translation coefficient. -/
theorem translation_one (T : ℕ → ι → K) (i : ι) :
    translation T i (Finsupp.single (1 : ℕ+) 1) = T 2 i :=
  translation_single_one T i

/-- The scalar of the singleton kappa decoration on the smooth vertex. -/
def kappaWeight (J : GiventalJet.Certified N e R T) (g : ℕ) (a : S → ι → K) : K :=
  ∑ i, (factors J).vertex i g (Finsupp.single 1 1) * ∏ s, (factors J).leg 0 i (a s)

/-- The scalar of the smooth graph with one decorated external leg at `s`. -/
def psiWeight (J : GiventalJet.Certified N e R T) (g : ℕ) (a : S → ι → K) (s : S) : K :=
  ∑ i, (factors J).vertex i g 0 * (factors J).leg 1 i (a s) *
    ∏ t ∈ Finset.univ.erase s, (factors J).leg 0 i (a t)

omit [DecidableEq S] in
theorem kappaWeight_eq (J : GiventalJet.Certified N e R T) (g : ℕ) (a : S → ι → K) :
    kappaWeight J g a = ∑ i, (e i)⁻¹ * e i ^ g * T 2 i * ∏ s, a s i := by
  simp only [kappaWeight, factors, translation_one, leg_zero J]

theorem psiWeight_eq (J : GiventalJet.Certified N e R T) (g : ℕ) (a : S → ι → K) (s : S) :
    psiWeight J g a s = ∑ i, (e i)⁻¹ * e i ^ g * leg e R 1 i (a s) *
      ∏ t ∈ Finset.univ.erase s, a t i := by
  simp only [psiWeight, factors, translation_zero, mul_one, leg_zero J]

omit [DecidableEq S] in
/-- Ordered external labels and a single colour leave one contribution per idempotent.
Decorating the corolla introduces no symmetry divisor. -/
theorem corolla_coefficient (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity g S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (a : S → ι → K) :
    (factors J).coefficient (DecoratedStableGraph.oneVertex g S h κ d) a =
      ∑ i, (factors J).vertex i g κ * ∏ s, (factors J).leg (d s) i (a s) :=
  (factors J).oneVertex_coefficient g h κ d a

omit [DecidableEq S] in
/-- The translation weight is the actual automorphism-normalized smooth graph coefficient. -/
theorem kappa_coefficient (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity g S)
    (a : S → ι → K) :
    (factors J).coefficient (DecoratedStableGraph.oneVertex g S h (Finsupp.single 1 1) 0) a =
      kappaWeight J g a :=
  corolla_coefficient J g h _ _ a

/-- Selecting one marked psi decoration recovers the inverse-loop single-leg weight. -/
theorem psi_coefficient (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity g S)
    (a : S → ι → K) (s : S) :
    (factors J).coefficient (DecoratedStableGraph.oneVertex g S h 0
        (fun t ↦ if t = s then 1 else 0)) a = psiWeight J g a s := by
  rw [corolla_coefficient, psiWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), if_pos rfl, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun t ht ↦ by rw [if_neg (Finset.ne_of_mem_erase ht)]

/-- At any retained order at least one, both single decorations are actual entries of the
truncated stable-graph action on isomorphism classes. -/
theorem retained_weights (J : GiventalJet.Certified N e R T) (hN : 1 ≤ N)
    (g : ℕ) (h : StableArity g S) (a : S → ι → K) :
    (factors J).stratumCoefficient (TautologicalStratum.oneVertex g S h
      (Finsupp.single 1 1) 0) a = kappaWeight J g a ∧
    ∀ s : S, (factors J).stratumCoefficient (TautologicalStratum.oneVertex g S h 0
       (fun t ↦ if t = s then 1 else 0)) a = psiWeight J g a s := by
  constructor
  · let G := DecoratedStableGraph.oneVertex g S h (Finsupp.single 1 1) 0
    have hd : G.codimension = 1 := by
      simp only [G, DecoratedStableGraph.oneVertex_codimension, Pi.zero_apply,
        Finset.sum_const_zero, Nat.add_zero]
      exact Finsupp.sum_single_index (h := fun (d : ℕ+) (m : ℕ) ↦ (d : ℕ) * m)
        (Nat.mul_zero _)
    change (if G.codimension ≤ N then _ else 0) = _
    rw [hd, if_pos hN]
    exact kappa_coefficient J g h a
  · intro s
    let G := DecoratedStableGraph.oneVertex g S h 0 (fun t ↦ if t = s then 1 else 0)
    have hd : G.codimension = 1 := by
      simp only [G, DecoratedStableGraph.oneVertex_codimension, Finsupp.sum_zero_index,
        Nat.zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change (if G.codimension ≤ N then _ else 0) = _
    rw [hd, if_pos hN]
    exact psi_coefficient J g h a s

/-- Insert identical primitive idempotents at the two ordered ends of the cut handle. -/
def nodeStates (a : S → ι → K) (j : ι) : Option (Option S) → ι → K
  | none | some none => Pi.single j 1
  | some (some s) => a s

omit [DecidableEq S] in
/-- Sewing a single smooth handle contracts the two node states with the inverse Euler
metric. All old leg powers and the complete kappa decoration survive. -/
theorem sew_corolla (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity (g + 1) S)
    (κ : ℕ+ →₀ ℕ) (d : S → ℕ) (a : S → ι → K) :
    (∑ j, e j * (factors J).coefficient
      (DecoratedStableGraph.oneVertex g (Option (Option S)) (StableArity.double_option_iff.mpr h)
        κ (PsiClasses.nonseparatingPowers d)) (nodeStates a j)) =
    (factors J).coefficient (DecoratedStableGraph.oneVertex (g + 1) S h κ d) a := by
  rw [corolla_coefficient]
  apply Finset.sum_congr rfl
  intro j _
  rw [corolla_coefficient, Finset.sum_eq_single j]
  · simp only [Fintype.prod_option, PsiClasses.nonseparatingPowers, nodeStates, factors,
      leg_zero J, Pi.single_eq_same, one_mul, pow_succ]
    ring
  · intro i _ hij
    simp only [Fintype.prod_option, PsiClasses.nonseparatingPowers, nodeStates, factors,
      leg_zero J, Pi.single_eq_of_ne hij, zero_mul, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ j)).elim

omit [DecidableEq S] in
/-- The component kappa term sews to the pullback's full target-genus scalar. -/
theorem sew_kappaWeight (J : GiventalJet.Certified N e R T)
    (g : ℕ) (h : StableArity (g + 1) S) (a : S → ι → K) :
    ∑ j, e j * kappaWeight J g (nodeStates a j) = kappaWeight J (g + 1) a := by
  simpa only [PsiClasses.nonseparatingPowers_zero, kappa_coefficient] using
    sew_corolla J g h (Finsupp.single 1 1) 0 a

/-- An old marking's leg term sews with its own label fixed. -/
theorem sew_psiWeight (J : GiventalJet.Certified N e R T)
    (g : ℕ) (h : StableArity (g + 1) S) (a : S → ι → K) (s : S) :
    ∑ j, e j * psiWeight J g (nodeStates a j) (some (some s)) = psiWeight J (g + 1) a s := by
  have hs : PsiClasses.nonseparatingPowers (fun t : S ↦ if t = s then 1 else 0) =
      fun u ↦ if u = some (some s) then 1 else 0 := by
    funext u
    rcases u with _ | (_ | t)
    · rfl
    · rfl
    · simp only [PsiClasses.nonseparatingPowers, Option.some.injEq]
  simpa only [hs, psi_coefficient] using
    sew_corolla J g h 0 (fun t ↦ if t = s then 1 else 0) a

/-- The degree-one, zero-edge contribution, with a kappa and the labelled psi classes in `A`. -/
def smoothClass {A : Type*} [AddCommMonoid A] [Module K A] (J : GiventalJet.Certified N e R T)
    (g : ℕ) (a : S → ι → K) (kappa : A) (psi : S → A) : A :=
  kappaWeight J g a • kappa + ∑ s, psiWeight J g a s • psi s

/-- Sewing the complete smooth class leaves precisely the two new marked-leg terms in addition
to the target-corolla response. The removed labels are ordered and occur once each. -/
theorem sew_smooth {A : Type*} [AddCommMonoid A] [Module K A]
    (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity (g + 1) S)
    (a : S → ι → K) (kappa : A) (psi : Option (Option S) → A) :
    ∑ j, e j • smoothClass J g (nodeStates a j) kappa psi =
      smoothClass J (g + 1) a kappa (fun s ↦ psi (some (some s))) +
      (∑ j, e j * psiWeight J g (nodeStates a j) none) • psi none +
      (∑ j, e j * psiWeight J g (nodeStates a j) (some none)) • psi (some none) := by
  have hold : ∑ j, ∑ s, (e j * psiWeight J g (nodeStates a j) (some (some s))) •
      psi (some (some s)) = ∑ s, psiWeight J (g + 1) a s • psi (some (some s)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_smul, sew_psiWeight J g h a s]
  simp only [smoothClass, Fintype.sum_option, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib, ← Finset.sum_smul, sew_kappaWeight J g h, hold]
  ac_rfl

variable {C : StableCurveCohomology K} {I : StableCurveIntegration C}
    {F : ForgetfulPushforward C I} {G : SeparatingPushforward C I}
    {L : NonseparatingPushforward C I} (P : PsiClasses C)
    (B : GluingForgetfulCompatibility G L) (Q : ForgetfulNonseparatingComposition F L)

include B Q

/-- The ordered normalization pairs the pullback of every kappa with any prescribed source class. -/
theorem kappa_pair (g : ℕ) (S : Type) [Fintype S] (h : StableArity (g + 1) S)
    (m : ℕ) (z : C.H g (Option (Option S))) :
    I.integrate g _ (StableArity.double_option_iff.mpr h)
        (C.nonseparating g S h (P.kappa F (g + 1) S h m) * z) =
      I.integrate g _ (StableArity.double_option_iff.mpr h)
        (P.kappa F g _ (StableArity.double_option_iff.mpr h) m * z) := by
  rw [← L.integrate_mul_push, Q.kappa_mul_push P G B, L.integrate_push]

/-- The full smooth first-order response against any source insertion; the two new node flags
do not contribute external cotangent classes. Both the genus factor and the colours are those of
the target corolla. -/
theorem smooth_pair (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity (g + 1) S)
    (a : S → ι → K) (z : C.H g (Option (Option S))) :
    I.integrate g _ (StableArity.double_option_iff.mpr h)
        (C.nonseparating g S h
          (smoothClass J (g + 1) a (P.kappa F (g + 1) S h 1) (P.psi (g + 1) S h)) * z) =
      I.integrate g _ (StableArity.double_option_iff.mpr h)
        (smoothClass J (g + 1) a (P.kappa F g _ (StableArity.double_option_iff.mpr h) 1)
          (fun s ↦ P.psi g _ (StableArity.double_option_iff.mpr h) (some (some s))) * z) := by
  simp only [smoothClass, map_add, map_smul, map_sum, add_mul, Finset.sum_mul, smul_mul_assoc,
    kappa_pair P B Q, P.nonseparating_psi]

/-- When the source cup-product pairing separates classes, the first-order response holds in
cohomology before integration. -/
theorem smooth_pullback (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity (g + 1) S)
    (a : S → ι → K)
    (dual : Function.Injective (fun x : C.H g (Option (Option S)) ↦ fun z ↦
      I.integrate g _ (StableArity.double_option_iff.mpr h) (x * z))) :
    C.nonseparating g S h
        (smoothClass J (g + 1) a (P.kappa F (g + 1) S h 1) (P.psi (g + 1) S h)) =
      smoothClass J (g + 1) a (P.kappa F g _ (StableArity.double_option_iff.mpr h) 1)
        (fun s ↦ P.psi g _ (StableArity.double_option_iff.mpr h) (some (some s))) := by
  apply dual
  funext z
  exact smooth_pair P B Q J g h a z

/-- Boundary restriction of the smooth genus-`g+1` term compared with sewing the smooth
genus-`g` term. Only the two branch cotangents remain for the edge excess calculation. -/
theorem smooth_handle (J : GiventalJet.Certified N e R T) (g : ℕ) (h : StableArity (g + 1) S)
    (a : S → ι → K)
    (dual : Function.Injective (fun x : C.H g (Option (Option S)) ↦ fun z ↦
      I.integrate g _ (StableArity.double_option_iff.mpr h) (x * z))) :
    let hs := StableArity.double_option_iff.mpr h
    ∑ j, e j • smoothClass J g (nodeStates a j) (P.kappa F g _ hs 1) (P.psi g _ hs) =
      C.nonseparating g S h
        (smoothClass J (g + 1) a (P.kappa F (g + 1) S h 1) (P.psi (g + 1) S h)) +
      (∑ j, e j * psiWeight J g (nodeStates a j) none) • P.psi g _ hs none +
      (∑ j, e j * psiWeight J g (nodeStates a j) (some none)) • P.psi g _ hs (some none) := by
  dsimp only
  rw [smooth_pullback P B Q J g h a dual]
  exact sew_smooth J g h a _ _

end AxiomaticGW.GKM.GiventalBoundaryPullback
