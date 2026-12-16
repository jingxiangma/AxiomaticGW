# Three nonzero genus-two descendants

The [Lean test](../../AxiomaticGWTest/GKM/NonzeroDescendants.lean) compares a frozen localization value with a separate surface reconstruction for each target. Each theorem checks the full request, geometric domain, virtual dimension, exact nonzero rational and agreement with the descendant evaluator. Powers refer to cotangent lines on the stable-map space. The single insertion is labelled.

| Lean theorem | Target and effective basis | Curve | Insertion | Ordinary value | Archived row |
| --- | --- | --- | --- | ---: | --- |
| `plane` | $\mathbb P^2$, line | $(1)$ | $\tau_3(\mathrm{pt})$ | $-1/240$ | `Plane.requests 2` |
| `oneBlowup` | $F_1$, $(E,F)$ | $(1,0)$ | $\tau_3(1)$ | $13/2880$ | `OneBlowup.requests 0` |
| `twoBlowups` | $\mathrm{Bl}_{p,q}\mathbb P^2$, $(E_1,E_2,H-E_1-E_2)$ | $(1,0,0)$ | $\tau_3(1)$ | $13/2880$ | `TwoBlowups.requests 0` |

## Offline replay

Use the repository root, the pinned Lean toolchain and locally installed dependencies. Build the test once to prepare the imported modules. The second command rechecks the saved data and the proofs without Sage, admcycles, a producer checkout or network access.

```sh
lake --no-cache --no-ansi --wfail build AxiomaticGWTest.GKM.NonzeroDescendants
python3 -BS scripts/gkm_nonzero_descendants.py
```

The [runner](../../scripts/gkm_nonzero_descendants.py) pins the [17-row archive](../../environments/gkm-genus-two-one-marking.json) at SHA-256 `cba8ce4fcd85491c7244e570db8ac888e5ccb02081f13d68d6c167f4fcd300fd`. It reuses the [one-marking exporter](../../scripts/gkm_genus_two_one_marking.py) to validate all request keys and exact ordinary specializations and checks equality with the [saved Lean claims](../../AxiomaticGW/GKM/Fixtures/GenusTwoOneMarkingClaims.lean). It compiles the regenerated claims as a fresh temporary module, redirects the test's data import there and checks the three theorems with the [existing Lean replay helper](../../scripts/gkm_packet_descendant.py). The [axiom audit](../../scripts/gw_query.py) permits only `propext`, `Classical.choice` and `Quot.sound`.

The runner passed on macOS with networking denied by the following command.

```sh
sandbox-exec -p '(version 1)(allow default)(deny network*)' python3 -BS scripts/gkm_nonzero_descendants.py
```

A modified archive failed the digest check. Substituting row 5 for row 0 of the two-blowup block in a temporary copy of the test failed the Lean request check. Both rows have value $13/2880$, so checking only the scalar would miss the change from $E_1$ to $E_2$.

## Packet-to-number replay

Run this from the research checkout with the pinned dependencies already installed. The commands reconstruct each calibration from the local inputs, export its packet and verify the resulting Lean theorem. Run the three surfaces serially to limit peak memory.

~~~sh
set -e
lake --no-cache --no-ansi --wfail build AxiomaticGW AxiomaticGWTest.GKM.NonzeroDescendants \
  AxiomaticGW.GKM.Fixtures.GenusTwoOneMarkingReplay \
  AxiomaticGW.GKM.Fixtures.GenusTwoEnergyOneEquivariant \
  AxiomaticGW.GKM.Fixtures.PrimitiveCubicNativeTails \
  AxiomaticGW.GKM.Fixtures.IncomingCalibrationOperators
out=$(mktemp -d)
for t in X0 X1 X2; do
  d="$out/$t"
  mkdir "$d"
  case "$t" in
    X0) energy=3; beta='[1]'; label=pt ;;
    X1) energy=1; beta='[1,0]'; label=unit ;;
    X2) energy=1; beta='[1,0,0]'; label=unit ;;
  esac
  printf '{"target":"%s","genus":2,"class":%s,"insertions":[["%s",3]]}\n' \
    "$t" "$beta" "$label" >"$d/request.json"
  python3 -BS scripts/gkm_primitive_cubic.py export "$d/calibration.json" --target "$t"
  python3 -BS scripts/gkm_novikov_action.py export --target "$t" --order 3 --energy "$energy" \
    --calibration "$d/calibration.json" --output "$d/packet.json"
  python3 -BS scripts/gkm_packet_descendant.py "$d/request.json" \
    --packet "$d/packet.json" --calibration "$d/calibration.json" \
    --native-cubic --compare-nonzero --certificate "$d/Full.lean" >"$d/full.json"
done
~~~

The `packet_result` field in each receipt names `packet_nonzero_of_wdvv`. It concludes that the [packet with its two-point tails](GKMExchange.md#higher-cotangent-powers-in-the-primitive-window) specializes to the displayed nonzero rational. The field `submitted_result` names `submitted_nonzero_of_wdvv`. In this version the primitive ancestor and every curve-zero ancestor use the same submitted cubic packet. The [curve-zero identity](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicZero.lean) proves equality before any exterior cotangent test. It therefore covers the last term with exponent zero. The [resulting expression](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicSubmitted.lean) still uses the two-point columns, the stable-curve realization, the cotangent classes and integration. The same ordered request is checked in the ordinary reconstruction and in the packet computation. Changing $E_1$ to $E_2$ on the two-point blowup changes the request even though the numbers agree.

The receipt also gives `native_operator_result` and the SHA-256 digests of the [first](../../environments/gkm-first-calibration-comparison.json) and [higher](../../environments/gkm-higher-calibration-comparison.json) two-point reports. The replay regenerates both the paired coefficients and the operators with the attaching index raised. Lean checks all entries of $\eta(0)S_{m+1}=B_m$ for $m=0,1,2$ in the selected direction. Both matrices use the retained insertion as the column. The row of $B_m$ is the attaching input and the row of $S_{m+1}$ is the raised output coordinate. Each generated proof includes the three literal matrices from the two pinned reports. Lean checks each against the compiled import before using it. The [operator uniqueness proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicNativeTails.lean) identifies the imported matrices with the fixed-locus operators before applying the tensor. In `native_nonzero_of_wdvv` the three curve-zero terms use these imported columns at the remaining cotangent powers two, one and zero. Both tables come from the same native computation. Their agreement checks the import and raising convention. The independent ordinary reconstruction supplies the comparison with the number.

The [comparison code](../../scripts/gkm_nonzero_descendants.py) first calls the ordinary evaluator and checks the pinned incoming fraction. Lean's `ordinary_request` proves equality of the two requests. The theorem `packet_checked_of_wdvv` relates the complete expression to the checked stable-map descendant. The equivalence `packet_numeric_iff` uses uniqueness of specialization. Applying it to the ordinary reconstruction theorem preserves that theorem's geometric assumptions and seeds. Lean then rewrites the result using `submitted_value`, which checks the norm, inverse norm, loop, translation and forward basis against the finite primitive window. No equality to the requested number is added as an assumption.

The original `packet_nonzero` accepts identification of the entire ordinary calibration as a separate hypothesis. The new `packet_nonzero_of_wdvv` derives it with [`SurfaceDescendant.reconstructedCalibrationMatrix_eq`](../../AxiomaticGW/Surfaces/CalibrationRecursion.lean). Both sides use the same surface identification, divisor laws, WDVV realization, line seed and rational-tail intersection. Each blowup uses its existing genus-zero exceptional seeds. On the plane there are no exceptional indices. The higher-genus inputs of the ordinary reconstruction remain explicit.

The packet calculation uses the hypotheses in the [exchange guide](GKMExchange.md#from-a-submitted-packet-to-a-stable-map-descendant), including the virtual localization and regularity of complete classes. The geometric conclusions are conditional. The scalar comparisons below are unconditional equalities of the two algorithms on the recorded requests.

## Provenance and independence

**Localization.** The [exploration code](../../scripts/gkm_three_point_descendants.py) calls `gkm_localization.StableMapsGKM.integrate` on a toric target with the [fixed-point frame](../../environments/gkm-inputs-osx-arm64.json). The saved archive records producer revision `a09c6625b280312721c5e0f2f915791781339aa5`, module hashes, Sage 10.9 and admcycles 1.4. For these three entries the two-character rational functions are constant with denominator one. Replay checks the recorded fractions at zero and does not rerun the producer.

**Plane reconstruction.** The private `plane_line` lemma substitutes the [accepted degree-zero and degree-one table](../../AxiomaticGW/Surfaces/Fixtures/GenusTwoPlaneLine.lean) via [`planeQueryValueWith?_eq`](../../AxiomaticGW/Surfaces/PlaneGenusTwoQueryCertificate.lean), then evaluates the closed query in the kernel. The canonical table checks the shifted Belorousski–Pandharipande equations. This calculation uses no localized scalar as a seed.

**Blowup reconstruction.** The [first](../../AxiomaticGW/Surfaces/Fixtures/BlowupF1ExceptionalOneMarkingValues.lean) and [second](../../AxiomaticGW/Surfaces/Fixtures/BlowupTwoExceptionalOneMarking.lean) blowup proofs share the [ten-term cotangent-square reduction](../../AxiomaticGW/Surfaces/GenusTwoOneMarkingSquare.lean), lower-genus evaluation and [signed calibration formula](../../AxiomaticGW/Surfaces/GenusTwoExceptionalOneMarking.lean). Each gives an ancestor contribution $1/240$. The [degree-zero boundary](../../AxiomaticGW/Surfaces/GenusTwoBlowupBoundary.lean) supplies $K_1=-1/2880$ and $N=0$. The descendant is $1/240-K_1-2N=13/2880$. On the second blowup, the [component calculation](../../AxiomaticGW/Surfaces/Fixtures/GenusTwoBlowupTwoOneMarkingSquareValues.lean) uses checked genus-zero and genus-one tables. These two evaluations share the same method and provide one comparison with localization on each surface.

Both sides use the same surface conventions, Mori coordinates, basis labels, complex grading and ordinary specialization convention. The Lean reconstruction imports no GKM result table. Only the final comparison imports the exported requests and scalars. The two methods also draw on stable-curve intersection theory, and admcycles is used in the project’s relation work and the producer environment. Agreement does not independently verify those common mathematical inputs.

## Geometric scope

The three unconditional conclusions in the short replay concern exact scalar algorithms. Identifying them with geometric invariants uses [the plane theorem](../../AxiomaticGW/Surfaces/PlaneGenusTwoDescendants.lean) `planeQueryValue?_eq_checkedEval` or [the blowup theorem](../../AxiomaticGW/Surfaces/GenusTwoBlowupDescendants.lean) `queryValue?_eq_checkedEval_from_original_equations`. The [geometric hypotheses and seeds](../mathematics/SurfaceReconstructionInputs.md) remain explicit. In particular, the genus-two divisor seeds are $-1/960$ for the hyperplane and $-1/2880$ per exceptional divisor. The scalar comparisons establish no virtual localization identity or class-level CohFT equality. The longer packet replay uses the separate class theorem.

The [research query interface](ResearchQueries.md) can additionally generate a conditional geometric theorem and a Lean comparison with each incoming fraction. Run the [packet preparation build](#packet-to-number-replay) before this snippet. It prepares both the ordinary reconstruction and the archived equivariant fractions.

```python
from pathlib import Path
import sys

sys.path.insert(0, "scripts")
from gw_query import reconstruct

archive = Path("environments/gkm-genus-two-one-marking.json")
for target, beta, label in [("X0", [1], "pt"), ("X1", [1, 0], "unit"), ("X2", [1, 0, 0], "unit")]:
    query = {"target": target, "genus": 2, "class": beta, "insertions": [[label, 3]]}
    result, proof = reconstruct(query, gkm_report=archive)
    print(target, result["ordinary_rational"], result["geometric_theorem"], result["comparison_theorem"])
```

These additional checks share the existing replay proofs and archive. They provide the geometric dependencies and fraction binding for the same requests.
