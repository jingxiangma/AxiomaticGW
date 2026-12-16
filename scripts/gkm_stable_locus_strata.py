"""Assemble a checked native GKM rational-locus packet as labelled Lean strata.

The coefficient replay supplies the request, incidence lists, powers and
rowCoefficient. Each stratum below uses the same row index and power vector.
"""
from check_gkm_inputs import integer, require
from export_belorousski_pandharipande import nested, vec


STRATA_IMPORTS = ("AxiomaticGW.Tautological.GraphEnumeration", "AxiomaticGW.Tautological.StrataRealization")


def strata_source(request, packet, *, contraction=None):
    """Generate declarations inside the coefficient replay's Lean namespace."""
    n = len(request["insertions"])
    stable = list(range(len(request["vertices"])))
    if contraction is not None:
        n += len(contraction["auxiliary"])
        stable = contraction["stable_vertices"]
    v, e = len(stable), len(packet["nodes"])
    marks = "vertices.map Prod.snd" if contraction is None else "upperMarkGroups"
    ends = "edges.map (fun edge ↦ (edge.1,edge.2.1))" if contraction is None else "upperEndpoints"
    old_powers = ("List.ofFn (rowGraph i).legPsiPower = request.insertions.map SurfaceInsertion.psi ∧\n    "
                  if contraction is None else "")
    require(len(packet["legs"]) == v and len(packet["nodes"]) == e, "Wrong stabilized graph size")
    owners = {}
    for vertex, labels in enumerate(packet["legs"]):
        for label in labels:
            require(integer(label) not in owners, "Repeated stabilized label")
            owners[label] = vertex
    require(set(owners) == set(range(1, n + 2*e + 1)), "Incomplete stabilized graph labelling")
    require(all(isinstance(pair, list) and len(pair) == 2 for pair in packet["nodes"]),
            "A stabilized node must have two flags")
    endpoints = [[owners[integer(label)] for label in pair] for pair in packet["nodes"]]
    old = [owners[j] for j in range(1, n + 1)]
    genera = [integer(request["vertices"][i]["genus"]) for i in stable]
    return f"""
/-- Incidence reconstructed from the submitted stabilized leg groups and node pairs. -/
def stabilizedIncidence : StableGraphCode.Candidate (Fin {n}) {v} {e} :=
  ⟨{vec(old)}, {nested(endpoints)}, {vec(genera)}⟩

/-- Check the actual candidate's connectedness, vertex stability, and arithmetic genus. -/
theorem incidence_valid : stabilizedIncidence.Valid request.genus := by decide +kernel

private def oldLabelsAt (v : Fin {v}) : List ℕ :=
  (List.ofFn (fun j : Fin {n} ↦
    if stabilizedIncidence.legVertex j = v then [j.val + 1] else [])).flatten

private def flagLabelsAt (v : Fin {v}) : List ℕ :=
  (List.ofFn (fun j : Fin {e} ↦ (List.ofFn (fun b : Fin 2 ↦
    if stabilizedIncidence.endpoint j b = v then [{n} + 2*j.val + b.val + 1] else [])).flatten)).flatten

/-- Vertex membership of every original marking agrees with the submitted map. -/
theorem markings_bound : List.ofFn oldLabelsAt = {marks} := by decide +kernel

/-- The ordered ends of each distinct stable node agree with those of its covered wall. -/
theorem endpoints_bound :
    List.ofFn (fun j : Fin {e} ↦ ((stabilizedIncidence.endpoint j 0).val,
      (stabilizedIncidence.endpoint j 1).val)) = {ends} := by
  decide +kernel

/-- Every old marking and every oriented half-edge has the same local position
in the admcycles pushforward and in the numbered graph. -/
theorem labelled_legs_bound :
    List.ofFn (fun v : Fin {v} ↦ oldLabelsAt v ++ flagLabelsAt v) = legs ∧
      List.ofFn (fun j : Fin {e} ↦ ({n} + 2*j.val + 1, {n} + 2*j.val + 2)) = nodes := by
  decide +kernel

/-- The rational contracted components carry the submitted external and flag psi powers. -/
def rowGraph (i : Fin powers.length) : DecoratedStableGraph (Fin {n}) where
  graph := stabilizedIncidence.toGraph incidence_valid
  kappaPower := fun _ ↦ 0
  legPsiPower := fun j ↦ (rowPowers i).getD j.val 0
  halfEdgePsiPower := fun j b ↦ (rowPowers i).getD ({n} + 2*j.val + b.val) 0

/-- Reading off all powers reproduces each complete submitted vector in its original order. -/
theorem row_powers_bound : ∀ i : Fin powers.length,
    {old_powers}List.ofFn (rowGraph i).legPsiPower ++
      (List.ofFn (fun j : Fin {e} ↦ List.ofFn ((rowGraph i).halfEdgePsiPower j))).flatten =
        rowPowers i := by decide +kernel

/-- Raw stratum, before any geometric identification of the fixed-map contribution. -/
def rowStratum (i : Fin powers.length) : TautologicalStratum request.genus (Fin {n}) :=
  .mk (rowGraph i) (stabilizedIncidence.toGraph_totalGenus incidence_valid)

/-- Degree includes each stabilized node and every external and internal psi power. -/
theorem row_codimension : ∀ i : Fin powers.length,
    (rowStratum i).codimension = codimensions.getD i.val 0 := by decide +kernel

/-- Formal stabilized class in the character field. The submitted coefficient
already includes the stable-map automorphism denominator. -/
noncomputable def rawClass : TautologicalStratum request.genus (Fin {n}) →₀ Coefficient :=
  ∑ i : Fin powers.length, Finsupp.single (rowStratum i) (rowCoefficient i)

/-- The checked localization factor of each ordered power vector is attached to precisely
the stratum decoded from that vector, before summing isomorphic presentations. -/
theorem rawClass_eq_assembled :
    rawClass = ∑ i : Fin powers.length,
      Finsupp.single (rowStratum i) (assembled (rowPowers i)) := by
  simp only [rawClass, all_coefficients]

/-- Evaluate the actual labelled raw class in any supplied strata realization.
Identifying this class with a virtual localization pushforward requires geometric input. -/
theorem realize_rawClass {{C : StableCurveCohomology Coefficient}}
    (Z : StrataRealization C request.genus (Fin {n})) :
    Finsupp.linearCombination Coefficient (fun s ↦ Z.map (StrataModule.basis s)) rawClass =
      ∑ i : Fin powers.length, assembled (rowPowers i) • Z.map (StrataModule.basis (rowStratum i)) := by
  classical
  simp only [rawClass_eq_assembled, map_sum, Finsupp.linearCombination_single]
"""
