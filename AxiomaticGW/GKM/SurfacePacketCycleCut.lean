/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.SurfacePacketBoundary
public import AxiomaticGW.GKM.GiventalGenusTwoHandlePicardAdjoint
public import AxiomaticGW.Tautological.NonseparatingCut

/-! # Cutting all cycle graphs in a moving GKM packet

Gluing ordered branches can identify several distinct decorated source strata.
Average over their finite fibre to recover each original packet term exactly
once. This counts source isomorphism classes; the automorphism divisor of the
original graph is already included in its moving GKM weight. -/

@[expose] public noncomputable section
namespace AxiomaticGW.GKM.SurfacePacketCycleCut

open TautologicalStratum

/-- Decorated connected normalizations whose regluing fits in the given jet. -/
def sources (g n : ℕ) (S : Type) [Fintype S] :
    Finset (TautologicalStratum g (Option (Option S))) := by
  classical
  exact match n with
    | 0 => ∅
    | k + 1 => boundedStrata (Option (Option S)) g k

/-- Packet strata obtained by closing the two ordered markings of a connected source. -/
def cycles (g n : ℕ) (S : Type) [Fintype S] : Finset (TautologicalStratum (g + 1) S) := by
  classical
  exact (sources g n S).image nonseparating

theorem mem_sources {g n : ℕ} {S : Type} [Fintype S]
    (x : TautologicalStratum g (Option (Option S))) :
    x ∈ sources g n S ↔ x.codimension < n := by
  classical
  cases n with
  | zero => simp only [sources, Finset.notMem_empty, Nat.not_lt_zero]
  | succ k => exact (mem_boundedStrata _ g k x).trans Nat.lt_succ_iff.symm

theorem cycles_subset (g n : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    cycles g n S ⊆ boundedStrata S (g + 1) n := by
  classical
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_boundedStrata, nonseparating_codimension]
  exact (mem_sources x).mp hx

/-- Cutting any edge whose deletion keeps the graph connected exhibits membership,
including edges between distinct vertices. Both incident powers are retained. -/
theorem mem_cycles_of_edge {g n : ℕ} {S : Type} [Fintype S] (G : DecoratedStableGraph S)
    (hg : G.graph.totalGenus = g + 1) (hn : G.codimension ≤ n)
    (e : Fin G.graph.edgeCount) (he : G.graph.ConnectedAway e) :
    mk G hg ∈ cycles g n S := by
  classical
  let cut := G.cutNonseparating e he
  have hc : cut.graph.totalGenus = g :=
    Nat.add_right_cancel ((G.cutNonseparating_genus e he).trans hg)
  refine Finset.mem_image.mpr ⟨mk cut hc, (mem_sources _).mpr ?_, ?_⟩
  · change cut.codimension + 1 ≤ n
    exact (G.cutNonseparating_codimension e he).trans_le hn
  · exact mk_eq_mk _ _ ⟨G.reglueCut e he⟩

/-- A cycle stratum has a decorated representative with a nonseparating edge. -/
theorem mem_cycles_iff {g n : ℕ} {S : Type} [Fintype S] (x : TautologicalStratum (g + 1) S) :
    x ∈ cycles g n S ↔ ∃ (G : DecoratedStableGraph S) (hg : G.graph.totalGenus = g + 1),
      mk G hg = x ∧ G.codimension ≤ n ∧ ∃ e, G.graph.ConnectedAway e := by
  classical
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hd := (mem_sources _).mp hy
    revert hd
    refine Quotient.inductionOn y ?_
    rintro ⟨G, hG⟩ hd
    exact ⟨G.nonseparating, G.graph.nonseparating_totalGenus.trans (congrArg (· + 1) hG),
      rfl, (G.nonseparating_codimension).trans_le hd, _, G.graph.connectedAway_glued⟩
  · rintro ⟨G, hg, rfl, hd, e, he⟩
    exact mem_cycles_of_edge G hg hd e he

/-- All distinct ordered decorated source strata of one glued isomorphism class. -/
def fibre {g : ℕ} (n : ℕ) {S : Type} [Fintype S] (y : TautologicalStratum (g + 1) S) :=
  (sources g n S).filter (fun x ↦ x.nonseparating = y)

variable {K : Type*} [CommRing K] [Algebra ℚ K] {C : StableCurveCohomology K}
  {I : StableCurveIntegration C} {g : ℕ} {S : Type} [Fintype S]

/-- The source lift of the cycle sector, carrying the original target graph weights. -/
def normalization (n : ℕ) (A : StrataRealization C g (Option (Option S)))
    (w : TautologicalStratum (g + 1) S → K) : C.H g (Option (Option S)) :=
  ∑ y ∈ cycles g n S, w y • (algebraMap ℚ K ((fibre n y).card : ℚ)⁻¹ •
    ∑ x ∈ fibre n y, A.map (StrataModule.basis x))

/-- Gluing the averaged normalization recovers every cycle term once, independently
of the number of cut edges, branch labellings, or graph symmetries. -/
theorem push_normalization (N : NonseparatingPushforward C I) (n : ℕ) (h : StableArity (g + 1) S)
    (A : StrataRealization C g (Option (Option S))) (Z : StrataRealization C (g + 1) S)
    (H : A.NonseparatingCompatible Z N h) (w : TautologicalStratum (g + 1) S → K) :
    N.push g S h (normalization n A w) =
      ∑ y ∈ cycles g n S, w y • Z.map (StrataModule.basis y) := by
  classical
  rw [normalization, map_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  obtain ⟨x, hx, eq⟩ := Finset.mem_image.mp hy
  have pos : 0 < (fibre n y).card := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, eq⟩⟩
  have same : ∀ z ∈ fibre n y, N.push g S h (A.map (StrataModule.basis z)) =
      Z.map (StrataModule.basis y) := by
    intro z hz
    rw [← H, (Finset.mem_filter.mp hz).2]
  rw [map_smul, map_smul, map_sum, Finset.sum_congr rfl same, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul K]
  apply congrArg (fun v ↦ w y • v)
  rw [smul_smul, ← map_natCast (algebraMap ℚ K),
    ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr pos.ne'), map_one, one_smul]

end AxiomaticGW.GKM.SurfacePacketCycleCut

namespace AxiomaticGW.GKM.GiventalNovikovFrame.Certified

open Matrix SurfacePacketCycleCut TautologicalStratum
variable {B K ι : Type*} [AddCancelCommMonoid B] [DecidableEq B] [CommRing K] [Algebra ℚ K]
  [Fintype ι] [DecidableEq ι] {D : EffectiveCurveMonoid B} {E n : ℕ}
  {m v u : ι → NovikovSeries D K} {P Q η : Matrix ι ι (NovikovSeries D K)}
  {R : ℕ → Matrix ι ι (NovikovSeries D K)} {T : ℕ → ι → NovikovSeries D K}
  (frame : Certified D E m P Q η u) (c : GiventalNovikovJet.Certified D E n m v R T)
  (β : B) (hb : β ∈ D.bounded E) {g : ℕ} {S : Type} [Fintype S]
  {C : StableCurveCohomology K} {I : StableCurveIntegration C}

/-- The weighted lift of the entire cycle sector of the submitted packet at one curve class. -/
def surfaceCycleNormalization (A : StrataRealization C g (Option (Option S)))
    (a : S → ι → NovikovSeries D K) : C.H g (Option (Option S)) :=
  normalization n A (fun y ↦ frame.surfaceTermWeight c β hb y a)

/-- The surviving compact-type strata, including all tree edges and decorations. -/
def surfaceCompactTypeClass (Z : StrataRealization C (g + 1) S)
    (a : S → ι → NovikovSeries D K) : C.H (g + 1) S := by
  classical
  exact ∑ y ∈ boundedStrata S (g + 1) n \ cycles g n S,
    frame.surfaceTermWeight c β hb y a • Z.map (StrataModule.basis y)

/-- Split the entire imported graph sum into a connected-normalization pushforward
and the original compact-type sum, at any precision and retained curve class. -/
theorem surfaceClass_eq_cycle_add_compact (N : NonseparatingPushforward C I)
    (h : StableArity (g + 1) S) (A : StrataRealization C g (Option (Option S)))
    (Z : StrataRealization C (g + 1) S) (H : A.NonseparatingCompatible Z N h)
    (a : S → ι → NovikovSeries D K) :
    frame.surfaceClass c β hb (g + 1) Z a =
      N.push g S h (frame.surfaceCycleNormalization c β hb A a) +
        frame.surfaceCompactTypeClass c β hb Z a := by
  classical
  rw [surfaceCycleNormalization, push_normalization N n h A Z H, add_comm (∑ y ∈ cycles g n S, _)]
  exact (Finset.sum_sdiff (cycles_subset g n S)).symm

/-- When testing a handle by an ambient pullback, all cycle-sector self-intersections
transfer to the bare ordered gluing. The source insertion remains arbitrary. -/
theorem surface_handle_ambient (N : NonseparatingPushforward C I)
    (h : StableArity (g + 1) S) (A : StrataRealization C g (Option (Option S)))
    (Z : StrataRealization C (g + 1) S) (H : A.NonseparatingCompatible Z N h)
    (a : S → ι → NovikovSeries D K) (t : C.H (g + 1) S) :
    let L := C.nonseparating g S h
    let tr := I.integrate g _ (StableArity.double_option_iff.mpr h)
    tr (L (frame.surfaceClass c β hb (g + 1) Z a) * L t) =
      tr ((L t * L (N.push g S h 1)) * frame.surfaceCycleNormalization c β hb A a) +
        tr (L (frame.surfaceCompactTypeClass c β hb Z a) * L t) := by
  dsimp only
  rw [frame.surfaceClass_eq_cycle_add_compact c β hb N h A Z H, map_add, add_mul, map_add]
  apply congrArg (· + _)
  have ht := N.projection_formula g S h t 1
  rw [mul_one] at ht
  rw [← N.integrate_mul_push, mul_comm, N.integrate_mul_push, ht, map_mul (C.nonseparating g S h)]

/-- On every stable elliptic handle, only compact-type packet graphs contribute
against ambient tests. This includes arbitrary loop orders, node powers and curve classes. -/
theorem surface_elliptic_handle_ambient {N : NonseparatingPushforward C I}
    {F : SeparatingPushforward C I} (G : GluingForgetfulCompatibility F N)
    (h : StableArity 1 S) (A : StrataRealization C 0 (Option (Option S)))
    (Z : StrataRealization C 1 S) (H : A.NonseparatingCompatible Z N h)
    (a : S → ι → NovikovSeries D K) (t : C.H 1 S) :
    let L := C.nonseparating 0 S h
    let tr := I.integrate 0 _ (StableArity.double_option_iff.mpr h)
    tr (L (frame.surfaceClass c β hb 1 Z a) * L t) =
      tr (L (frame.surfaceCompactTypeClass c β hb Z a) * L t) := by
  dsimp only
  rw [frame.surfaceClass_eq_cycle_add_compact c β hb N h A Z H, map_add, add_mul, map_add,
    GiventalNodalHandlePullback.elliptic_integrate_ambient G, zero_add]


/-- At genus two with one old mark, the seven ordered correspondences act on the
whole cut packet, including asymmetric branch decorations and multiple cycles. -/
theorem surface_genusTwo_one_handle (F : SeparatingPushforward C I)
    (N : NonseparatingPushforward C I)
    (ψ : PsiClasses C) (G : LoopSquareGysin.SelfGysinCompatible F N ψ)
    (A : StrataRealization C 1 LoopSquareGysin.SourceLabels) (Z : StrataRealization C 2 (Fin 1))
    (H : A.NonseparatingCompatible Z N HodgeDegreeOneRealization.stable)
    (a : Fin 1 → ι → NovikovSeries D K) :
    LoopSquareGysin.outerPull C (frame.surfaceClass c β hb 2 Z a) =
      LoopSquareGysin.refinementOperator F N ψ (frame.surfaceCycleNormalization c β hb A a) +
        LoopSquareGysin.outerPull C (frame.surfaceCompactTypeClass c β hb Z a) := by
  rw [frame.surfaceClass_eq_cycle_add_compact c β hb N _ A Z H, map_add]
  exact congrArg (· + _) (LoopSquareGysin.selfGysin_apply F N ψ G _)

/-- At every genus-two arity the cycle-sector ambient tests reduce to the Picard
discriminant and the Hodge restriction on the one-marked curve. -/
theorem surface_genusTwo_handle_ambient {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I}
    (Bsq : GluingForgetfulCompatibility F N) (tail : PsiBoundaryExpansion.TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (hodge : C.H 2 (Fin 1))
    (hD : algebraMap ℚ K 20 • hodge = LoopSquareGysin.outerPush N 1 +
      algebraMap ℚ K 4 • LoopSeparatingGysin.separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C hodge =
      algebraMap ℚ K (1 / 24) • LoopSquareGysin.doublePush N 1)
    (A : StrataRealization C 1 (Option (Option S))) (Z : StrataRealization C 2 S)
    (H : A.NonseparatingCompatible Z N (GiventalGenusTwoHandle.stable S))
    (a : S → ι → NovikovSeries D K) (t : C.H 2 S) :
    let L := C.nonseparating 1 S (GiventalGenusTwoHandle.stable S)
    let tr := I.integrate 1 _ (GiventalGenusTwoHandle.flagsStable S)
    let bare := GiventalGenusTwoHandle.basePull C S (GiventalGenusTwoHandle.sectionRestriction I
      (GiventalGenusTwoHandlePicard.picardValue F N))
    tr (L (frame.surfaceClass c β hb 2 Z a) * L t) =
      tr ((L t * bare) * frame.surfaceCycleNormalization c β hb A a) +
        tr (L (frame.surfaceCompactTypeClass c β hb Z a) * L t) := by
  dsimp only
  rw [frame.surface_handle_ambient c β hb N _ A Z H,
    GiventalGenusTwoHandlePicard.raw_irreducible Bsq tail vol hodge hD hL]

/-- With the mixed separating/handle base change, the full genus-two cycle contribution
against an ambient test reduces to three lower-genus integrals without pairing duality. -/
theorem surface_genusTwo_handle_scalar {F : SeparatingPushforward C I}
    {N : NonseparatingPushforward C I} (U : ForgetfulPushforward C I)
    (Bsq : GluingForgetfulCompatibility F N) (tail : PsiBoundaryExpansion.TailForgetCompatible C)
    (vol : I.integrate 0 (Option Bool) PsiBoundaryExpansion.tailStable 1 = 1)
    (hodge : C.H 2 (Fin 1)) (hD : algebraMap ℚ K 20 • hodge = LoopSquareGysin.outerPush N 1 +
      algebraMap ℚ K 4 • LoopSeparatingGysin.separatingPush F 1)
    (hL : LoopSquareGysin.outerPull C hodge =
      algebraMap ℚ K (1 / 24) • LoopSquareGysin.doublePush N 1)
    (mixed : LoopSeparatingGysin.MixedGysinCompatible N)
    (A : StrataRealization C 1 (Option (Option S))) (Z : StrataRealization C 2 S)
    (H : A.NonseparatingCompatible Z N (GiventalGenusTwoHandle.stable S))
    (a : S → ι → NovikovSeries D K) (t : C.H 2 S) :
    let L := C.nonseparating 1 S (GiventalGenusTwoHandle.stable S)
    let tr := I.integrate 1 _ (GiventalGenusTwoHandle.flagsStable S)
    let z := L t * frame.surfaceCycleNormalization c β hb A a
    tr (L (frame.surfaceClass c β hb 2 Z a) * L t) =
      GiventalGenusTwoHandlePicard.boundaryScalar I
        (GiventalGenusTwoHandlePicard.picardTest U F S z) +
        tr (L (frame.surfaceCompactTypeClass c β hb Z a) * L t) := by
  dsimp only
  rw [frame.surface_handle_ambient c β hb N _ A Z H, mul_comm (C.nonseparating 1 S _ t) _,
    mul_assoc, GiventalGenusTwoHandlePicard.raw_picard_scalar U Bsq tail vol hodge hD hL mixed]

end AxiomaticGW.GKM.GiventalNovikovFrame.Certified
