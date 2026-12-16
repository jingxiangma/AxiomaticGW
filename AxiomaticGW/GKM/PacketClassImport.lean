/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.CurveClassAdapter
public import AxiomaticGW.GKM.SurfaceFlatHandleTensor
public import AxiomaticGW.GW.Descendants.BoundedClassImport

/-! # From imported fixed-point classes to a finite packet descendant

At a requested class β only effective summands of β enter the tail
recursion. Test primary classes on the restriction columns and positive
Taylor operators on pairs of basis states. No grading is required.
-/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.PacketDescendant

open EquivariantCoefficients
open GiventalNovikovJet (split_bounded)

variable {ι B S : Type} [Fintype ι] [DecidableEq ι] [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype S] [DecidableEq S] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : ι → NovikovSeries D Coefficient}
    {P Q η : Matrix ι ι (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix ι ι (NovikovSeries D Coefficient)} {T : ℕ → ι → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {genus : ℕ}

/-- Every curve reached by the reduction occurs as a first component of
a splitting of β. The same list suffices for the positive tail operators. -/
theorem reduce_eq
    (f : GiventalNovikovFrame.Certified D E g P Q η u)
    (jet : GiventalNovikovJet.Certified D E n g h R T)
    (hs : StableArity genus S) (Z : StrataRealization C genus S)
    (ψ : PsiClasses C) (I : StableCurveIntegration C) (hN : StableArity.dimension genus S ≤ n)
    (F : CurveClassCohFT Coefficient (ι → Coefficient) B D C)
    (cal tail : ℕ → B → Module.End Coefficient (ι → Coefficient))
    (β : B) (hb : β ∈ D.bounded E)
    (primary : ∀ q : ↥(D.splittings β), F.omega genus S hs q.val.1 =
      f.flatTensor jet q.val.1 (split_bounded hb q.val q.property).1 genus Z)
    (m : ℕ) (hc : ∀ k, 0 < k → k ≤ m → ∀ q : ↥(D.splittings β), q.val.1 ≠ 0 →
      cal k q.val.1 = tail k q.val.1)
    (powers : S → ℕ) (a : S → ι → Coefficient) (hd : ∀ s, powers s ≤ m) :
    CurveClassCohFT.reduce D F cal ψ I genus hs Finset.univ.toList β powers 0 a =
      descendant f jet hs Z ψ I tail hN β hb powers a := by
  unfold CurveClassCohFT.reduce descendant
  refine CurveClassCohFT.reduceWith_congr_on (p := fun b ↦ ∃ c, b + c = β)
    ?_ ?_ ?_ _ _ ⟨0, add_zero _⟩ powers 0 a hd
  · rintro b ⟨c, rfl⟩ x y rfl
    exact ⟨⟨y + c, (add_assoc ..).symm⟩, ⟨x + c, by rw [← add_assoc, add_comm y x]⟩⟩
  · rintro b ⟨c, hbc⟩ e v
    have mem := (D.mem_splittings b c β).mpr hbc
    have ht : F.omega genus S hs b =
        f.flatTensor jet b (split_bounded hb (b, c) mem).1 genus Z := primary ⟨(b, c), mem⟩
    rw [dif_pos (show b ∈ D.bounded E from (split_bounded hb (b, c) mem).1), ancestor]
    change I.integrate genus S hs (F.omega genus S hs b v * ψ.monomial genus S hs e) = _
    rw [ht, f.flatTensor_apply]
  · rintro k hp hk b ⟨c, hbc⟩ hn
    exact hc k hp hk ⟨(b, c), (D.mem_splittings b c β).mpr hbc⟩ hn

end AxiomaticGW.GKM.PacketDescendant

namespace AxiomaticGW.GKM.FixedPointClassInput

open EquivariantCoefficients StateSpaceCertificate Matrix
open GiventalNovikovJet (split_bounded)

variable {d : ℕ} {r : Request d} {t : Tables d} {frame : Accepts r t}
    {B S : Type} [AddCancelCommMonoid B] [DecidableEq B]
    [Fintype S] [DecidableEq S] {D : EffectiveCurveMonoid B} {E n : ℕ}
    {g h u : Fin d → NovikovSeries D Coefficient}
    {P Q η : Matrix (Fin d) (Fin d) (NovikovSeries D Coefficient)}
    {R : ℕ → Matrix (Fin d) (Fin d) (NovikovSeries D Coefficient)}
    {T : ℕ → Fin d → NovikovSeries D Coefficient}
    {C : StableCurveCohomology Coefficient} {genus : ℕ}

/-- On each effective summand, compare the full primary class on the
requested columns. For positive summands compare lowered two-point tables
with powers (0,k) below the largest requested descendant power. -/
theorem reduce_eq_packet (F : FixedPointClassInput frame D C)
    (f : GiventalNovikovFrame.Certified D E g P Q η u)
    (jet : GiventalNovikovJet.Certified D E n g h R T)
    (hs : StableArity genus S) (Z : StrataRealization C genus S)
    (ψ : PsiClasses C) (I : StableCurveIntegration C) (hN : StableArity.dimension genus S ≤ n)
    (cal tail : ℕ → B → Module.End Coefficient (Fin d → Coefficient))
    (β : B) (hb : β ∈ D.bounded E)
    (primary : ∀ q : ↥(D.splittings β), ∀ i : S → Fin d,
      F.family.omega genus S hs q.val.1 (fun s ↦ r.restrictions.col (i s)) =
        f.flatTensor jet q.val.1 (split_bounded hb q.val q.property).1 genus Z
          (fun s ↦ Pi.single (i s) 1))
    (m : ℕ) (hc : ∀ k < m, ∀ q : ↥(D.splittings β), q.val.1 ≠ 0 → ∀ i j : Fin d,
      F.inBasis.pairing.form (Pi.single i 1) (cal (k+1) q.val.1 (Pi.single j 1)) =
        F.inBasis.pairing.form (Pi.single i 1) (tail (k+1) q.val.1 (Pi.single j 1)))
    (powers : S → ℕ) (a : S → Fin d → Coefficient) (hd : ∀ s, powers s ≤ m) :
    CurveClassCohFT.reduce D F.inBasis cal ψ I genus hs Finset.univ.toList β powers 0 a =
      PacketDescendant.descendant f jet hs Z ψ I tail hN β hb powers a := by
  refine PacketDescendant.reduce_eq f jet hs Z ψ I hN F.inBasis cal tail β hb ?_ m ?_ powers a hd
  · intro q
    apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun Coefficient (Fin d))
    intro i
    simp only [Pi.basisFun_apply]
    change F.family.omega genus S hs q.val.1 (fun s ↦ t.restrictions *ᵥ Pi.single (i s) 1) = _
    simp only [frame.restrictions_eq, Matrix.mulVec_single_one, primary]
  · intro k hp hk q hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    apply (Pi.basisFun Coefficient (Fin d)).ext
    intro j
    apply F.inBasis.pairing.toDual.injective
    apply (Pi.basisFun Coefficient (Fin d)).ext
    intro i
    rw [Pi.basisFun_apply, Pi.basisFun_apply, F.inBasis.pairing.toDual_apply,
      F.inBasis.pairing.toDual_apply, F.inBasis.pairing.isSymm.eq _ (Pi.single i 1),
      F.inBasis.pairing.isSymm.eq _ (Pi.single i 1), hc k hk q hn]

end AxiomaticGW.GKM.FixedPointClassInput
