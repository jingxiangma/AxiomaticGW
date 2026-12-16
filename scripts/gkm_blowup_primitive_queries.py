"""Class-valued and descendant consequences of the native primitive surface packets."""

from export_admcycles_certificate import rational, rational_text

IMPORTS = ("import AxiomaticGW.GKM.PacketDescendantPrecision\n"
           "import AxiomaticGW.GKM.GiventalNovikovRestriction\n")
AUDITED = ("native_surfaceClass", "native_descendant")
ELLIPTIC_IMPORTS = ("import AxiomaticGW.GKM.Fixtures.PrimitivePacketElliptic\n"
                    "import AxiomaticGW.GKM.Fixtures.PrimitiveEllipticReplay\n")
ELLIPTIC_AUDITED = ("native_elliptic_request", "native_elliptic_value", "native_elliptic_ordinary")


def class_comparison_source(order=1):
    """Use the same class, labelled states, realization and tail operators on both sides."""
    certified = {1: "certified", 2: "certified_two"}[order]
    return f"""
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
variable {{C : StableCurveCohomology Coefficient}} {{S : Type}} [Fintype S]

/-- The imported packet and the native first positive energy window give the same
class for every retained full curve and every ordered family of moving surface insertions. -/
theorem native_surfaceClass (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    (g : ℕ) (st : StableArity g S) (hd : StableArity.dimension g S ≤ {order})
    (Z : StrataRealization C g S) (a : S → BlowupQuantumIdempotents.Index X → Series) :
    surfaceClassExpression b hb g st hd Z a =
      (PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.{certified} X)
        b hb g Z a :=
  GiventalNovikovRestriction.surfaceClass_independent (le_refl (PrimitiveNovikovWindow.bound X))
    frameCertified (PrimitiveNovikovWindow.frame X) certified (PrimitiveNovikovWindow.{certified} X)
    b hb st hd hd native_norm native_inverseNorm
    (fun k hk ↦ native_loop k (hk.trans hd))
    (fun k hk ↦ native_translation k (by omega))
    native_forward Z a a (fun _ _ _ _ ↦ rfl)

/-- The full submitted descendant reduces to the one from the native graph classes
for the same supplied two-point tail operators, including all intermediate effective splittings. -/
theorem native_descendant [DecidableEq S] (b : X.Curve) (hb : b ∈ D.bounded (PrimitiveNovikovWindow.bound X))
    (g : ℕ) (st : StableArity g S) (hd : StableArity.dimension g S ≤ {order})
    (Z : StrataRealization C g S) (psi : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → X.Curve → (BlowupQuantumIdempotents.Index X → Coefficient) →ₗ[Coefficient]
      (BlowupQuantumIdempotents.Index X → Coefficient)) (d : S → ℕ)
    (a : S → BlowupQuantumIdempotents.Index X → Coefficient) :
    stableDescendant st Z psi I cal hd b hb d a =
      PacketDescendant.descendant (PrimitiveNovikovWindow.frame X) (PrimitiveNovikovWindow.{certified} X)
        st Z psi I cal hd b hb d a :=
  PacketDescendant.descendant_eq_of_surfaceClass_eq
    frameCertified certified (PrimitiveNovikovWindow.frame X) (PrimitiveNovikovWindow.{certified} X)
    st Z psi I cal hd hd
    (fun v hv x ↦ native_surfaceClass v hv g st hd Z (fun s i ↦ NovikovSeries.C D (x s i)))
    b hb d a
"""


def labelled_comparison_source(owner, query_namespace, genus):
    """Bind the native descendant equality to one already checked named request."""
    return f"""
namespace {query_namespace}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
noncomputable section

/-- The labelled query evaluated with the native surface window and the same tail operators. -/
theorem native_value {{C : StableCurveCohomology Coefficient}}
    (Z : StrataRealization C {genus} Marks) (psi : PsiClasses C) (I : StableCurveIntegration C)
    (cal : ℕ → X.Curve → States →ₗ[Coefficient] States) :
    value Z psi I cal = PacketDescendant.descendant (PrimitiveNovikovWindow.frame X)
      (PrimitiveNovikovWindow.certified X) stable Z psi I cal sufficient_order
      curve retained powers insertions :=
  {owner}.native_descendant curve retained {genus} stable sufficient_order Z psi I cal powers insertions

#print axioms {query_namespace}.native_value
end
end {query_namespace}
"""


def elliptic_row(query):
    """Find the pinned row for a one-marked tau_1 request in the native positive window."""
    import gkm_blowup_primitive_calibration as blowup
    import gkm_semisimple_action as jet

    target = query["target"]
    directions = {(1,): 0} if target == "X0" else blowup.DIRECTIONS[target]
    direction = directions.get(tuple(query["class"]))
    marks = query["insertions"]
    if direction is None or query["genus"] != 1 or len(marks) != 1 or marks[0][1] != 1:
        return None

    _, pin = jet.frame_request(target)
    reports, _ = blowup.archive_evidence(target, blowup.DIRECTORY, pin)
    rows = [row for row in reports["elliptic"] if row["genus"] == 1 and row["class"] == query["class"]
            and row["labels"] == [marks[0][0]] and row["powers"] == [1]]
    if len(rows) != 1:
        raise ValueError("Expected one archived elliptic row for this exact primitive request")
    surface = {"X0": "Plane", "X1": "OneBlowup", "X2": "TwoBlowups"}[target]
    return {"archive": f"PrimitiveEllipticReplay.{surface}.Generator{direction}",
            "direction": direction, "ordinary": rows[0]["ordinary"]}


def labelled_elliptic_source(query_namespace, row, state_index):
    """Join the actual labelled packet expression to the matching equivariant and ordinary outputs."""
    archive, d, j = row["archive"], row["direction"], state_index
    number = rational_text(rational(row["ordinary"]))
    audits = "\n".join(f"#print axioms {query_namespace}.{name}" for name in ELLIPTIC_AUDITED)
    return f"""
namespace {query_namespace}
open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
noncomputable section

/-- The archived native row has this genus, full curve, insertion label and cotangent power. -/
theorem native_elliptic_request : request = {archive}.requests 1 {j} := by decide +kernel

variable {{C : StableCurveCohomology Coefficient}} {{I : StableCurveIntegration C}}
    (Z : StrataRealization C 1 Marks) (P : PsiClasses C)
    (F : ForgetfulPushforward C I) (N : NonseparatingPushforward C I)
    (H : PrimitiveNovikovWindow.EllipticRealization Z P F N)
include H

/-- Integrating the packet with the native two-point tail gives the archived equivariant value. -/
theorem native_elliptic_value :
    value Z P I (PrimitivePacketTails.calibration X) = {archive}.equivariant 1 {j} := by
  rw [native_value]
  let direction : Fin (PrimitiveNovikovWindow.count X) := ⟨{d}, by decide⟩
  have hc : curve = PrimitiveNovikovWindow.curve X direction := by decide +kernel
  have hb : PrimitiveNovikovWindow.curve X direction ∈ D.bounded (PrimitiveNovikovWindow.bound X) :=
    hc ▸ retained
  have hp : powers = 1 := by funext s; fin_cases s; rfl
  have ha : insertions = fun _ ↦ Pi.single {j} 1 := by funext s; fin_cases s; rfl
  simpa only [hc, hp, ha] using
    (PrimitiveNovikovWindow.elliptic_descendant_one X direction {j} hb Z P F N H).trans
      ({archive}.descendant_accepted {j})

/-- Ordinary specialization of the packet for this request under the same elliptic realization. -/
theorem native_elliptic_ordinary :
    Specializes (value Z P I (PrimitivePacketTails.calibration X)) {number} := by
  rw [native_elliptic_value Z P F N H]
  have h : {archive}.ordinary 1 {j} = {number} := by norm_num [{archive}.ordinary]
  exact h ▸ {archive}.specializes 1 {j}

{audits}
end
end {query_namespace}
"""
