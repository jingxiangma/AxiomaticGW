-- GKM ordinary comparison, report SHA256 cd5981ea4f7d87ed0d55e019258b983fad6cfcbaa80c9bd698ea80b4a5eeb56d
import AxiomaticGW.Surfaces.DimensionVanishing
import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticReplay
import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticGeometry

namespace AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0

/-- Requested genus, effective class and ordered descendants. -/
def request : SurfaceQuery .blowupTwo := ⟨1, ![0, 0, 1], [⟨.exceptional 0, 3⟩]⟩

/-- The request is in the geometric query domain. -/
theorem domain : request.GeometricDomain := by decide +kernel

/-- Exact answer from the specified surface query evaluator. -/
theorem certified :
    request.dimensionVanishing? = some (0 / 1 : ℚ) := by
  decide +kernel

private abbrev geometricDerivation :=
  @SurfaceQuery.dimensionVanishing?_sound (X := SurfaceTarget.blowupTwo) (q := request) (hg := domain) (v := (0 / 1 : ℚ)) (hv := certified)

/-- This exact request has the displayed GW value under the reconstruction theorem's original inputs. -/
theorem geometric : type_of% geometricDerivation := geometricDerivation

open GKM.EquivariantCoefficients

noncomputable def gkmNumerator : GKM.EquivariantCoefficients.Polynomial :=
  (MvPolynomial.C ((-1/24) : ℚ))*(MvPolynomial.X 0)^2
noncomputable def gkmDenominator : GKM.EquivariantCoefficients.Polynomial :=
  (MvPolynomial.C (1 : ℚ))
noncomputable def gkmFunction : Coefficient := embed gkmNumerator / embed gkmDenominator

/-- The incoming equivariant function is regular in this presentation at zero weights. -/
theorem ordinary_specialization : Specializes gkmFunction (0 / 1 : ℚ) := by
  have hn : atZero gkmNumerator = (0 : ℚ) := by
    norm_num only [gkmNumerator, atZero, map_add, map_mul, map_pow, map_zero, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply, Pi.zero_apply]
  have hd : atZero gkmDenominator = (1 : ℚ) := by
    norm_num only [gkmDenominator, atZero, map_add, map_mul, map_pow, map_zero, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply, Pi.zero_apply]
  refine ⟨gkmNumerator, gkmDenominator, ?_, rfl, ?_⟩
  · exact fun hz ↦ (by decide +kernel : (1 : ℚ) ≠ 0) (hd.symm.trans hz)
  · exact (congrArg₂ (· / ·) hn hd).trans (by decide +kernel)

/-- The exact requested GW computation and the regular GKM specialization agree. -/
theorem comparison : (request.dimensionVanishing? = some (0 / 1 : ℚ)) ∧ Specializes gkmFunction (0 / 1 : ℚ) :=
  ⟨certified, ordinary_specialization⟩

open GKM.PrimitiveElliptic Matrix
open GKM.BlowupQuantumIdempotents (Index)

noncomputable def fixedInput : Index .blowupTwo → Coefficient :=
  (GKM.EquivariantCalibrationReplay.request .blowupTwo).restrictions.col 2

/-- The producer and the ordinary reconstruction use the same class and marked state. -/
theorem packet_binding : request = GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.requests 3 2 := by decide +kernel

theorem equivariant_comparison : higher .blowupTwo 2 1 2 = gkmFunction := by
  rw [GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.cubic_accepted, GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.equivariant, gkmFunction]
  have hd : atZero gkmDenominator ≠ 0 := by norm_num [gkmDenominator, atZero, map_add, map_mul, map_pow, map_zero, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', RingHom.id_apply, Pi.zero_apply]
  apply (div_eq_div_iff (embed_ne_zero_of_atZero _ (GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.regular 3 2))
    (embed_ne_zero_of_atZero _ hd)).mpr
  first
  | rfl
  | norm_num [GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.numerators, GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.denominators, gkmNumerator, gkmDenominator,
      map_add, map_mul, map_pow, embed_C, embed_X_zero, embed_X_one] <;> ring


private abbrev classDerivation {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C} (F : ForgetfulPushforward C I)
    (N : NonseparatingPushforward C I) (P : PsiClasses C) :=
  class_of_admcycles (X := SurfaceTarget.blowupTwo) 2 F N P fixedInput

theorem graph_class : type_of% @classDerivation := @classDerivation

/-- The complete native primary basis determines the diagonal in this curve class. -/
theorem diagonal_calibration : type_of% GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.diagonal_iff := GKM.PrimitiveEllipticReplay.TwoBlowups.Generator2.diagonal_iff

/-- Integrate the requested graph, including the positive rational tail for a descendant. -/
theorem graph_degree {C : StableCurveCohomology Coefficient} {I : StableCurveIntegration C}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (hk : P.kappa F 1 (Fin 1) GenusOnePsi.stableArity 1 = P.psi 1 (Fin 1) GenusOnePsi.stableArity 0)
    (hp : P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) GenusOnePsi.stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr GenusOnePsi.stableArity) 1 = 1) :
    let c := fun k : Fin 3 ↦ GKM.EllipticClassicalDiagonal.classValue .blowupTwo
      F N P (GKM.EllipticClassicalDiagonal.diagonal .blowupTwo)
        ((GKM.EquivariantCalibrationReplay.request .blowupTwo).restrictions *ᵥ
          (GKM.SemisimpleCalibration.raised .blowupTwo k 2).col 2)
    I.integrate 1 (Fin 1) GenusOnePsi.stableArity (P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 *
      c 1) + I.integrate 1 (Fin 1) GenusOnePsi.stableArity (c 2) = gkmFunction :=
  (graph_higher .blowupTwo 2 F N P 1 2 hk hp vol).trans equivariant_comparison

open GKM.SmallQuantumGeneratorComparison (generator)
open GKM.EquivariantCalibrationReplay (paired tables)

/-- Under the stated class and virtual intersection inputs, the stable-map
descendant at the requested curve and state equals the submitted torus function. -/
theorem geometric_descendant_comparison {C : StableCurveCohomology Coefficient}
    {I : StableCurveIntegration C}
    {Ω : GromovWittenTheory Coefficient (Index .blowupTwo → Coefficient)
        (SurfaceTarget.blowupTwo).Curve (SurfaceTarget.blowupTwo).effective C}
    {M : StableMapDescendants Ω} {U : UnstableDescendantConventions M I}
    {G : StableMapIntersection U} {T : StableMapStabilization G}
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I) (P : PsiClasses C)
    (K : RationalTailIntersection G T P)
    (hk : P.kappa F 1 (Fin 1) GenusOnePsi.stableArity 1 = P.psi 1 (Fin 1) GenusOnePsi.stableArity 0)
    (hp : P.psi 1 (Fin 1) GenusOnePsi.stableArity 0 =
      (1 / 24 : Coefficient) • N.push 0 (Fin 1) GenusOnePsi.stableArity 1)
    (vol : I.integrate 0 (Option (Option (Fin 1)))
      (StableArity.double_option_iff.mpr GenusOnePsi.stableArity) 1 = 1)
    (hmetric : ∀ i a, Ω.pairing.form (Pi.single i 1) a = ((tables .blowupTwo).metric *ᵥ a) i)
    (htwo : ∀ k ∈ ({1, 2} : Finset (Fin 3)), ∀ i,
      U.invariant 0 (Fin 2) (generator .blowupTwo 2) ![0, k.val]
        ![Pi.single i 1, Pi.single 2 1] = paired .blowupTwo k 2 i 2)
    (hclassical : ∀ a, Ω.omega 1 (Fin 1) GenusOnePsi.stableArity 0 (fun _ ↦ a) =
      GKM.EllipticClassicalDiagonal.classValue .blowupTwo F N P (GKM.EllipticClassicalDiagonal.diagonal .blowupTwo)
        ((GKM.EquivariantCalibrationReplay.request .blowupTwo).restrictions *ᵥ a)) :
    M.invariant I 1 (Fin 1) GenusOnePsi.stableArity (generator .blowupTwo 2) (fun _ ↦ 3)
      (fun _ ↦ Pi.single 2 1) = gkmFunction :=
  (geometric_higher .blowupTwo 2 F N P K 1 2 hk hp vol hmetric htwo hclassical).trans equivariant_comparison

end AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0

#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.domain
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.certified
#print axioms AxiomaticGW.SurfaceQuery.dimensionVanishing?_sound
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.geometric
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.comparison
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.equivariant_comparison
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.diagonal_calibration
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.geometric_descendant_comparison
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.graph_degree
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.packet_binding
#print axioms AxiomaticGW.Research.Query_9cd1f302b448c7fbeaa0.graph_class
