# GKM input exchange and state transport

## Importing semisimple data

The pinned `gkm_localization` package supplies signed tangent characters, fixed points, wall classes, insertion restrictions, and integrated descendants. The native adapter turns its tangent characters into a degree-zero Hodge CohFT for all stable genera and arities, given the total Chern polynomial of the Hodge bundle on the chosen stable-curve cohomology. It also constructs the tangent Bernoulli calibration. A positive-degree quantum calibration requires additional identified data and a moving state frame. [Producer pin](../../environments/gkm-localization-source.json) · [Hodge class construction and sewing proofs](../../AxiomaticGW/GKM/HodgeCohFT.lean)

### Live tangent export and offline replay

From the research checkout, build the GKM entry point with the repository's pinned Lean toolchain and mathlib dependencies. This supplies the compiled proof imports for the Sage-free replay commands below.

```bash
lake build AxiomaticGW.GKM.Interoperability
```

The following commands target the plane. They also accept `X1` for the one-point blowup or `X2` for the two-point blowup.

```bash
conda run -n axiomatic-gw-sage python -B scripts/gkm_semisimple_action.py export \
  --producer /Users/jma/Documents/gitlab/gkm_localisation/gkm_localization \
  --target X0 --order 2 --output /tmp/plane-jet.json
python3 -B scripts/gkm_semisimple_action.py check /tmp/plane-jet.json --target X0 --order 2
python3 -B scripts/gkm_semisimple_action.py replay /tmp/plane-jet.json \
  --target X0 --order 2 --output /tmp/PlaneJet.lean
lake env lean /tmp/PlaneJet.lean
```

Only the live export needs Sage and the producer checkout. The packet keeps the two equivariant variables symbolic, retains rational-function denominators, and binds both signed weights at every ordered fixed point. Replay also checks the target's restriction basis, Euler metric, and flat unit. The generated Lean namespace includes `certified` for the finite loop, `classTheory` for the degree-zero Hodge classes, and `inSurfaceBasis` for their transport. For a native request of order $N$, the kernel identifies every submitted matrix coefficient through $N$ with the Taylor coefficient of the signed Bernoulli exponential. The signed substitution $z\mapsto-z$ in the same series identifies the translation through $N+1$. The resulting graph comparison applies whenever the stable dimension is at most $N$. The Hodge classes and the Bernoulli loop have separate constructions. Identifying their graph formula in a geometric model requires the corresponding Hodge comparison. [Action adapter](../../scripts/gkm_semisimple_action.py) · [Taylor coefficients](../../AxiomaticGW/GKM/Fixtures/ClassicalBernoulliTaylor.lean) · [Signed surface comparison](../../AxiomaticGW/GKM/Fixtures/SurfaceHodgeCohFT.lean)

For an independently supplied localized-field loop, pass the same `--calibration supplied.json` to export, check, and replay. It contains `r_matrix` through order $N$ and `translation` through order $N+1$, in the ordered unnormalized idempotents. The adapter checks $R(0)=1$, $R(-z)^t G R(z)=G$ and $R(z)T(z)=z(R(z)\mathbf{1}-\mathbf{1})$ through the stated orders. The generated `classExpression` uses the inverse loop at each labelled leg, the mixed bivector at each node, and the flat-unit correction at each vertex. For a stable request, $N\geq 3g-3+n$ suffices for this expression in cohomology. The graph sum uses a supplied realization of decorated stable strata. [Loop identities](../../AxiomaticGW/GKM/GiventalJet.lean) · [Graph expression and precision](../../AxiomaticGW/GKM/GiventalGraphAction.lean)

### Carry a native tangent jet into the Novikov adapter

For each of the three targets, a native tangent jet determines the energy-zero row of the version-two packet. The translation includes the coefficient one order above the loop. The following example uses the one-point blowup. Replace `X1` by `X0` or `X2` to repeat it on the plane or the two-point blowup.

```bash
conda run -n axiomatic-gw-sage python -B scripts/gkm_semisimple_action.py export \
  --producer /Users/jma/Documents/gitlab/gkm_localisation/gkm_localization \
  --target X1 --order 1 --output /tmp/native-X1.json
python3 -B scripts/gkm_tangent_calibration.py export /tmp/native-X1.json \
  --target X1 --order 1 --output /tmp/calibration-X1.json
python3 -B scripts/gkm_novikov_action.py export --target X1 --order 1 --energy 0 \
  --calibration /tmp/calibration-X1.json --output /tmp/packet-X1.json
python3 -B scripts/gkm_tangent_calibration.py replay /tmp/packet-X1.json \
  --calibration /tmp/calibration-X1.json --native-jet /tmp/native-X1.json \
  --target X1 --order 1 --output /tmp/TangentX1.lean
```

The first command reads the signed weights from the pinned producer. Omit `--producer` to regenerate from the archived frame. The remaining commands replay from files offline. The calibration carries the source jet hash, fixed-point order, full zero curve vector, basis maps, metric and inverse, loop and translation. The combined certificate identifies the version-two loop entrywise with the signed toric Bernoulli series and its translation through the extra shifted order. For stable dimension at most the loop order, `tangent_graphClass` identifies the entire zero-curve class in projector coordinates. Use `tangent_surfaceGraphClass` in the original surface basis. Both identities use the same geometric realization of the decorated strata on each side. [Native tangent adapter](../../scripts/gkm_tangent_calibration.py) · [Classical specialization](../../AxiomaticGW/GKM/GiventalNovikovClassical.lean)

For a zero-curve handle request, `--native-tangent` binds the truncated class even when the ambient dimension exceeds the supplied loop order. For example, the order-two plane calibration below gives an exact contribution to a genus-one four-marking test. The curve is `[0]`; the new plus flag carries one test power, and the selected original loop carries one minus-flag power.

```bash
run_dir=$(mktemp -d)
python3 -B scripts/gkm_semisimple_action.py export --target X0 --order 2 --output "$run_dir/jet.json"
python3 -B scripts/gkm_tangent_calibration.py export "$run_dir/jet.json" \
  --target X0 --order 2 --output "$run_dir/calibration.json"
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 2 --energy 0 \
  --calibration "$run_dir/calibration.json" --output "$run_dir/packet.json"
cat > "$run_dir/handle.json" <<'JSON'
{"target":"X0","genus":1,"class":[0],"insertions":[["H",0],["pt",0],["unit",0],["H",0]],"node_psi":[1,0],"expand_branch":"plus","original_loop_psi":"minus"}
JSON
python3 -B scripts/gkm_packet_handle_cycles.py "$run_dir/handle.json" \
  --packet "$run_dir/packet.json" --calibration "$run_dir/calibration.json" \
  --native-tangent "$run_dir/jet.json" --certificate "$run_dir/Handle.lean"
```

The certificate proves that the complete retained graph class agrees with the native signed tangent jet in the original surface basis. It then proves that the selected raw loop in the formal cut contributes four times its submitted curve coefficient, when supported, and displays the exact sum over all other input graphs. The same request can be run from a live signed-weight export. [Finite-order comparison](../../AxiomaticGW/GKM/GiventalGraphAction.lean) · [Ordered node and original graph conventions](#testing-an-ordered-node-cotangent)

### Positive curve classes

For the three first positive energy windows formalized in Lean, `PrimitiveNovikovWindow.surfaceClass_zero_eq_bernoulli X st hd Z a` identifies the zero-curve graph in the original surface coordinates with the toric Bernoulli graph. Here `st` is stable arity, `hd` bounds its dimension by one, `Z` realizes the strata, and `a` supplies the labelled Novikov-valued surface states. The proof uses the primitive metric, toric restriction matrix, linear loop and uniqueness of its flat-unit translation. [Primitive-window comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveClassicalGraph.lean)

The Lean entry point accepts native primitive calibrations on all three surfaces. `PrimitiveNovikovWindow.certified X` checks the loop, translation, and moving norms at the complete lowest positive energy. `PrimitiveNovikovWindow.frame X` supplies the forward and inverse surface basis, flat pairing, and unit at that same precision. The retained positive classes are $H$ for the plane, $E$ for the one-point blowup, and $E_1,E_2,H-E_1-E_2$ for the two-point blowup. Apply `(PrimitiveNovikovWindow.frame X).surfaceClass (PrimitiveNovikovWindow.certified X)` to a retained class, its membership proof, genus, stratum realization and marked surface states. [Complete primitive windows](../../AxiomaticGW/GKM/Fixtures/PrimitiveNovikovWindow.lean) · [Native moving frames](../../AxiomaticGW/GKM/Fixtures/PrimitiveNovikovFrame.lean)

The plane has a native first-positive calibration workflow. It retains curve classes zero and the line, with anticanonical energy bound three. Six independent genus-zero two-point entries determine the off-diagonal first loop coefficient, ten symmetric three-point entries determine the moving product, and three elliptic basis primaries fix the diagonal under the named elliptic graph comparison. The live run reads all nine ordered two-point entries, for 22 integrations in total. The output includes both basis matrices, the moving norms, the loop through order one, and its flat-unit translation through order two. This order is sufficient for stable-curve dimensions zero and one.

```bash
conda run -n axiomatic-gw-sage python -B scripts/gkm_plane_primitive_calibration.py \
  export /tmp/line.json --producer /Users/jma/Documents/gitlab/gkm_localisation
python3 -B scripts/gkm_plane_primitive_calibration.py replay /tmp/line.json \
  --output /tmp/Line.lean
lake env lean /tmp/Line.lean
```

Omit `--producer` to generate from the previously exported native evidence without Sage. The specialized replay checks that the accepted positive packet contains precisely the coefficients derived from those two-point, cubic, and elliptic inputs. The source and hypotheses are recorded alongside the general finite-energy action proof. [Native positive exporter](../../scripts/gkm_plane_primitive_calibration.py)

To check the classical limit of that **same quantum packet**, independently export its native tangent jet at the same loop order. Give the tangent adapter the full quantum calibration and its original energy bound. These commands use the plane-line calibration just produced.

```bash
python3 -B scripts/gkm_semisimple_action.py export --target X0 --order 1 --output /tmp/native-plane.json
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 1 --energy 3 \
  --calibration /tmp/line.json --output /tmp/line-packet.json
python3 -B scripts/gkm_tangent_calibration.py replay /tmp/line-packet.json --target X0 --order 1 \
  --energy 3 --calibration /tmp/line.json --native-jet /tmp/native-plane.json --output /tmp/LineClassical.lean
lake env lean --threads=1 -DwarningAsError=true /tmp/LineClassical.lean
```

The certificate checks every retained quantum row against the held calibration. The two graph comparison theorems concern curve class zero. They do not require a geometric identification of the positive line class. The output includes the hashes of the packet, calibration and native tangent jet.

For the one-point and two-point blowups, the energy-one exporter reconstructs the moving basis and its inverse, both metric weights, the linear loop and its quadratic translation from three pinned native reports. It uses the full paired two-point matrix, every symmetric basis cubic and every elliptic basis primary at each retained positive curve. On the two-point blowup, `[0,0,1]` is the strict transform of the line and `[0,1,0]` and `[1,0,0]` are the two exceptional curves. On the one-point blowup the exceptional curve is `[1,0]`. [Native blowup exporter](../../scripts/gkm_blowup_primitive_calibration.py)

```bash
python3 -B scripts/gkm_blowup_primitive_calibration.py export /tmp/blowup.json --target X2
python3 -B scripts/gkm_blowup_primitive_calibration.py check /tmp/blowup.json --target X2
python3 -B scripts/gkm_novikov_action.py export --target X2 --order 1 --energy 1 \
  --calibration /tmp/blowup.json --output /tmp/blowup-packet.json
```

For a live comparison, run the first command under the pinned Sage environment and add `--producer /path/to/gkm_localisation`. Use `X1` for the one-point blowup. The live calculation makes 40 calls on the one-point blowup and 195 on the two-point blowup. All 235 returned exactly the archived equivariant rational functions. The elliptic graph comparison selects the diagonal of the positive loop when that comparison applies to the target.

Obtain the precise request frame before providing a positive-degree calibration. For example, energy two on the one-point blowup includes both $2E$ and $F$. Their rows carry different curve coordinates.

```bash
python3 -B scripts/gkm_novikov_action.py request --target X1 --order 2 --energy 2 \
  --output /tmp/request.json
python3 -B scripts/gkm_novikov_action.py export --target X1 --order 2 --energy 2 \
  --calibration supplied.json --output /tmp/positive.json
python3 -B scripts/gkm_novikov_action.py check /tmp/positive.json --target X1 --order 2 \
  --energy 2 --calibration supplied.json
python3 -B scripts/gkm_novikov_action.py replay /tmp/positive.json --target X1 --order 2 \
  --energy 2 --calibration supplied.json --output /tmp/PositiveJet.lean
```

Successful replay reports `unit_translation`, the equality for the translation and the inverse leg of the submitted packet through every available order. At order one and above, `surface_four_point_unit` gives the four-point forgetful pullback and `surface_two_point_elliptic_sewing` gives the two-marked elliptic boundary restriction. Both are in the original surface basis. Applying either to a retained curve class exposes its stable-curve geometry hypotheses. At the same order replay also returns `surface_rational_tail_self` and `surface_rational_tail_handle` for supported individual decorated graphs. An order-zero packet certifies the constant unit identity. [Certificate generator](../../scripts/gkm_novikov_action.py)

The independent source file has keys `request` and `rows`. Copy the request object and supply one row per ordered full curve class. Each row contains `class`, diagonal `metric` and `inverse_metric` vectors, the matrices `surface_to_projector` and `projector_to_surface`, the `r_matrix` coefficients, and `translation`. Both basis matrices are checked inverse at every retained curve coefficient. Their constant terms are bound to the original restrictions. Pulling back the moving diagonal metric must recover the held flat surface pairing, and the surface unit must restrict to one at each projector. Use the same exact sparse fractions as the native packet. This frame assumes the supplied moving idempotents sum to the unit. Its constant inverse metric is bound to the held Euler classes. The metric and its inverse can both move in positive degree. Multiplication uses every ordered splitting of the full class. The resulting certificate proves the loop laws in the finite-energy quotient. Its `surfaceClassExpression` takes insertions in the original surface basis and computes one specified curve coefficient after all vertex, leg and edge products. [Bounded adapter](../../scripts/gkm_novikov_action.py) · [Quotient interpretation](../../AxiomaticGW/GKM/GiventalNovikovJet.lean) · [Moving basis and product](../../AxiomaticGW/GKM/GiventalNovikovFrame.lean) · [Positive graph classes](../../AxiomaticGW/GKM/GiventalNovikovGraphAction.lean)

The quotient map from a larger energy window to a smaller one preserves each retained curve coefficient through the full graph contraction. Two certified packets give the same surface class at a retained curve class when their metrics, required loop and translation entries, forward basis matrices and insertions agree on the smaller window. Each loop order must cover the stable dimension for this comparison of different orders. [Energy-window comparison](../../AxiomaticGW/GKM/GiventalNovikovRestriction.lean)

The realized graph sum is multilinear in every external state. Relabelling the markings transports the whole class and preserves its integral against a transported test class whenever the raw strata are realized compatibly. In genus zero with three markings, only the fundamental stratum survives. Inserting the unit recovers the localized Frobenius pairing or, at positive curve class, the requested Novikov coefficient of the moving pairing. These statements apply to every calibrated input that passes its finite jet checks. [Multilinear action](../../AxiomaticGW/GKM/GiventalActionTensor.lean) · [Relabelling](../../AxiomaticGW/GKM/GiventalGraphNaturality.lean) · [Three-point normalization](../../AxiomaticGW/GKM/GiventalThreePoint.lean)

In the flat surface basis, inserting the unit in genus zero with two more basis insertions recovers the original surface metric coefficient. When the metric is constant, every positive curve coefficient of this three-point class vanishes. [Surface normalization](../../AxiomaticGW/GKM/SurfacePacketNormalization.lean)

For every stable genus and marking set, the **codimension-zero part on the moduli of curves** has a stronger identification. After normalizing the fundamental stratum to one, its projection equals the requested curve coefficient of the topological CohFT of the moving diagonal Frobenius algebra. This gives the flat unit and both sewing laws in that part, including positive curve classes and all ordered decompositions of the curve. [Topological projection](../../AxiomaticGW/GKM/GiventalNovikovTopological.lean)

To test a geometric pullback at any stable genus, apply the imported frame’s `unit_mul_top`, `separating_mul_top` or `handle_mul_top` to its checked jet and a retained curve. These compare cohomology classes after multiplication by any top-degree test on the space with an extra marking or on the ordered normalization. Their integrated forms are `unit_top_pairing`, `separating_top_pairing` and `handle_top_pairing`. The separating result accepts any tensor of total top degree. Both node contractions take place before extracting the curve coefficient, including the moving inverse metric. [Unit and boundary tests](../../AxiomaticGW/GKM/GiventalTopSewing.lean)

### Quadratic calibration and two ordered elliptic insertions

The version-two [calibration files](../../environments/gkm-primitive-quadratic) retain the complete first positive window of each surface. The plane has energy bound three, the two blowups have bound one. This includes the plane line, the exceptional curve on $F_1$ and all three generators on the two-point blowup. The ruling on $F_1$ has energy two and is rejected by this replay.

Let $D$ be diagonal with entries $b_i=-\chi_i/(12e_i)$ for the tangent sum $\chi_i$ and tangent Euler class $e_i$. For each retained positive class, write $B_m$ for the matrix with zero diagonal and entries $-A_{ij}/t_{ij}^{m+1}$ off the diagonal, where $A$ is the raised operator in fixed coordinates and $t_{ij}$ is the tangent-sum gap divided by the curve energy. In the energy quotient, products of two positive classes vanish. The reconstructed coefficients are

$$
R_1=D+B_1,\qquad R_2=D^2/2+B_1D+B_2,\qquad
T_2=R_1\mathbf 1,\qquad T_3=(R_2-R_1^2)\mathbf 1.
$$

[Quadratic transport](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticTransport.lean) proves uniqueness under the normalized resolvent recurrence and signed adjoint identity after stripping the classical term on the right. The [metric identity](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticLoop.lean) alone allows an incorrect ordering. A [split Hodge row](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticMixed.lean) detects it. In the plane at $(11,3)$ the two correct contributions are $1/1536$ and $-1/1536$. Reversing the product gives a sum of $-7/1216512$.

With a built Lean library, run the following from the repository root.

~~~sh
python3 -B scripts/gkm_primitive_quadratic_replay.py \
  environments/gkm-primitive-quadratic/X1.json --target X1 \
  --pair environments/gkm-elliptic-pairs/both --lean-output /tmp/Pair.lean
lake env lean -DwarningAsError=true /tmp/Pair.lean
~~~

Omit `--pair` to check just the calibration and its general theorems. The three digest options `--expected-sha256`, `--inventory-sha256` and `--classes-sha256` pin the input files. The replay reconstructs the source offline, binds all literal matrix and translation entries to the [certified jet](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticWindow.lean), and checks the axiom reports. With a pair, `submitted_pair` compares the submitted descendant to the integral of the recorded labelled class and proves its ordinary specialization under explicit hypotheses. Each certificate records the exact query, inventory and class packet. The order-two cutoff suffices because $\dim \overline{\mathcal M}_{1,2}=2$. Descendant powers may exceed two because the two-point operators enter separately.

| Target | Pair directory | Ordinary value | Realization used in `submitted_pair` |
| --- | --- | ---: | --- |
| X0 | plane | $0$ | Top strata |
| X1 | both | $1/12$ | Divisors |
| X1 | exceptional | $-1/12$ | Top strata |
| X1 | power5 | $0$ | Top strata |
| X2 | strict-line | $-1/12$ | Top strata |

All five comparisons use elliptic geometry and $\lambda_1=\psi_1$ on the one-marked curve. When both powers are positive the correction on the other marking retains positive power. The [divisor realization](../../AxiomaticGW/GKM/Fixtures/EllipticPairClassicalComparison.lean) then suffices, and even this input drops out when both powers exceed two. With a zero power the replay uses the [sewing geometry](../../AxiomaticGW/GKM/GiventalEllipticTwoGeometricSewing.lean) and [top-stratum operations](../../AxiomaticGW/GKM/Fixtures/EllipticPairTopVolumeSmooth.lean). These specify the forgetful, cotangent, gluing and normalization laws used to evaluate the graphs. The receipt flags `primary_comparison` and `classical_bare_integral` are both false. The remaining operations are recorded by `divisor_realization` and `codimension_two_operations`.

The [all-powers theorem](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticComparison.lean) identifies the integrated descendant with the integrated fan. In primary tests of total power two the classes agree after multiplication by the cotangent monomial. For a single power, the two integrals reduce to the same [linear trace](../../AxiomaticGW/GKM/Fixtures/EllipticPairLinearTrace.lean). With no powers, [nineteen strata](../../AxiomaticGW/GKM/Fixtures/EllipticPairTopFrame.lean) contribute before cancellation. Their [classical integral](../../AxiomaticGW/GKM/Fixtures/EllipticPairTopIntegral.lean) is zero. Use $B_1$ and $B_2$ as above for the linear and pure quadratic coefficients in a primitive direction. For restriction columns $A,B$, the [packet](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticIntegral.lean) and [oriented fan](../../AxiomaticGW/GKM/Fixtures/EllipticPairQuadraticWalls.lean) give

$$
\frac{1}{24}\sum_{i,k}((B_2)_{ik}+12b_i (B_1)_{ik})(A_i-A_k)(B_i-B_k).
$$

The stronger [class comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticClassComparison.lean) identifies the two primary classes before integration. Both marked cotangents annihilate the rational tail $\delta$. The identities $\psi_i=\lambda_1+\delta$ and $\kappa_1=\lambda_1+\psi_0$ follow from [forgetting and relabelling](../../AxiomaticGW/GKM/Fixtures/EllipticPairTailGeometry.lean). To see the missing contribution, project away the span of $1$ and $\lambda_1$ and the degree-two subspace. In this quotient the coefficient multiplying the image of $\delta$ on both sides is

$$
\sum_{i,k}(B_1)_{ik}(A_i-A_k)(B_i-B_k).
$$

The [packet calculation](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticTailWeights.lean) keeps the separating bridge with positive sign. The [fan calculation](../../AxiomaticGW/GKM/Fixtures/EllipticPairTailFan.lean) combines all four placements of the two marks. The [orientation identity](../../AxiomaticGW/GKM/Fixtures/EllipticPairTailWalls.lean) matches their coefficients. The [detection proof](../../AxiomaticGW/GKM/Fixtures/EllipticPairClassDetection.lean) then uses the tests $\psi_0^2$, $\psi_0$ and $1$ in that order. It assumes that integration detects the degree-two subspace. It needs no generation assumption on the divisor space.

For an exact arithmetic check of the divisor coefficient, run `python3 -B scripts/check_gkm_elliptic_tail_trace.py`. The [script](../../scripts/check_gkm_elliptic_tail_trace.py) also checks each oriented matrix entry before the symmetric sum. It covers 100 ordered basis pairs across the five retained directions. Thirteen coefficients are nonzero. In particular the plane point pair has coefficient $1$ and the exceptional pair on the one-point blowup has coefficient $-1$.

Use `native_pair_class G H L hL R detect d j l a b` in the generated calibration namespace for any ordered pair of nonnegative powers. The [primitive expansion](../../AxiomaticGW/GKM/Fixtures/EllipticPairPacketClass.lean) retains the original ancestor and the two possible single-tail sums as a class. The [classical equality](../../AxiomaticGW/GKM/Fixtures/EllipticPairClassicalEquality.lean) evaluates the zero-curve classes in the two sums, including the calibrated inputs. The [all-powers proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticDescendantClass.lean) uses the submitted tensor through its verified coefficient agreement. `native_pair_class_integral` recovers the packet descendant evaluator on arbitrary input states.

With `--pair`, `submitted_pair_class` compares this class directly to the inventory’s `recordedClass` for the requested curve, states and powers. It requires the geometric sewing and top-stratum operations, the Hodge identification and degree-two detection. The receipt marks the last requirement with `class_comparison_requires_top_detection`. The flags in the table above describe the separate scalar theorem `submitted_pair`, which needs no top-degree detection. Identifying these constructions with geometric stable-map descendants still requires the [stable-map hypotheses](GKMFixedLocusInventory.md#two-marked-elliptic-covers).

To refresh the independent scalar evidence under Sage, set `GKM_PRODUCER` to the pinned local checkout of `gkm_localisation` and run

~~~sh
conda run -n axiomatic-gw-sage python -B scripts/gkm_primitive_quadratic.py check \
  environments/gkm-primitive-quadratic/X1.json --target X1 --producer "$GKM_PRODUCER"
~~~

This checks the reconstruction against native scalar calculations. The producer supplies signed tangent characters and integrals. The quadratic jet is derived here and remains candidate data until replay. Neither those scalars nor the jet identities establish the virtual localization theorem.

### Cubic calibration in the first positive window

The adapter retains the full class vectors below. In each window a product of two positive curve coefficients vanishes after truncation. The surface basis, metric and all coefficients through $R_2,T_3$ are inherited from the [quadratic reconstruction](#quadratic-calibration-and-two-ordered-elliptic-insertions).

| Target | Energy bound | Retained vectors in packet order |
| --- | ---: | --- |
| X0 | 3 | `[0]`, `[1]` |
| X1 | 1 | `[0,0]`, `[1,0]` |
| X2 | 1 | `[0,0,0]`, `[0,0,1]`, `[0,1,0]`, `[1,0,0]` |

Let $D$ be the diagonal linear Bernoulli coefficient, and $B_m$ the pure primitive terms in the moving projector basis. For a primitive direction the [new coefficients](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicLoop.lean) are
$$
R_3^{+}=B_3+B_2D+B_1D^2/2,\qquad
T_4^{+}=(B_3-DB_2+(D^2/2)B_1)\mathbf 1.
$$
The mixed terms in the loop use the input column. Those in the translation use the output row. For the full series write $L=R_1$, $Q=R_2$ and $C=R_3$. The [finite certificate](../../AxiomaticGW/GKM/GiventalNovikovCubic.lean) checks
$$
gC+Q^t gL=L^t gQ+C^t g,\qquad
T_4=(C-QL-L(Q-L^2))\mathbf 1
$$
with the moving metric $g$ and all ordered effective splittings.

**What fixes the diagonal?** The [normalized transport equations](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicTransport.lean) determine the off-diagonal entries through the inverse spectral gap. Extension to the next commutator forces the primitive cubic diagonal to vanish. Lean proves existence and uniqueness under these equations. A [regression test](../../scripts/test_gkm_primitive_cubic.py) shifts that diagonal and adjusts the translation. The altered packet still satisfies the metric and unit laws, and the normalized reconstruction rejects it. Identifying this normalization with the geometric quantum connection remains open.

Generate a calibration from the pinned evidence and replay its Lean proof offline. Change `target` to select another surface.

```sh
out=$(mktemp -d)
target=X1
python3 -B scripts/gkm_primitive_cubic.py export "$out/calibration.json" --target "$target"
python3 -B scripts/gkm_primitive_cubic_replay.py "$out/calibration.json" --target "$target" \
  --lean-output "$out/Replay.lean" >"$out/receipt.json"
lake env lean --threads=1 -DwarningAsError=true "$out/Replay.lean"
```

Use `--expected-sha256` on the replay to require a particular [calibration digest](../../scripts/test_gkm_primitive_cubic.py). To repeat the source comparison under Sage, set `GKM_PRODUCER` to the pinned local `gkm_localization` package directory and run

```sh
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/gkm_primitive_cubic.py \
  check "$out/calibration.json" --target "$target" --producer "$GKM_PRODUCER"
```

The generated `native_cubic_transport` theorem identifies each retained positive $R_3$ with the normalized candidate. The `native_translation` theorem checks the entire translation through order four. The `native_genusTwoHodge` comparison concerns only the [zero curve](#the-unmarked-tangent-class-at-curve-zero). Native scalar correlators supply evidence for the calibration inputs. Identifying positive-degree classes with virtual stable-map pushforwards requires additional geometry.

The [moving-frame proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicConnection.lean) works over the square-zero ring with one coordinate for each generator. Let $P$ be the transformation from fixed points to the moving spectral basis, $U$ the diagonal anticanonical spectrum and $\delta$ the operator multiplying each primitive coefficient by its energy. For $H=(\delta P)P^{-1}$, the normalized matrix equation is
$$
[U,R_{m+1}]=\delta R_m-HR_m+R_m\operatorname{diag}(H).
$$
With the given $R_2$ and prescribed classical parts, `PrimitiveCubicConnection.existsUnique` singles out the cubic solution of the equation at $m=2$ which extends to $m=3$. The generated `native_cubic_connection` theorem equates the imported $R_3$ coefficients to those of any such solution in each primitive direction. A geometric use still needs the equations for the producer's calibration, including their normalization.

#### Testing one primitive direction with a marked cotangent integral

The equation at $m=2$ leaves an [arbitrary diagonal shift](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicDiagonal.lean) at each generator. A second way to test that shift uses the cubic contribution on $\overline M_{2,1}$ paired with $\psi_1$. With the existing source-curve hypotheses, [`GenusTwoCubicMoment.evaluate_cubic`](../../AxiomaticGW/GKM/Fixtures/GenusTwoCubicMoment.lean) obtains
$$
120\int_{\overline M_{2,1}} \lambda_1\lambda_2\psi_1=120/2880=1/24.
$$
At fixed projector $i$, vary the cubic logarithm by $s_i$ while keeping the linear coefficient fixed. The [response proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicResponse.lean) takes the difference of the 49 weighted profiles. All terms from three linear factors cancel. The change is $e_i s_i/24$, so the marked response detects each diagonal entry over the exact coefficient field.

To use `native_cubic_moment`, supply the linear functional on rational strata, its normalization above, a proposed cubic matrix with its classical part, and the equation after order two. For **one retained curve** the theorem equates agreement with the packet to vanishing of the residual diagonal response at every projector. No extension to order four is required. In particular the X1 test at energy one makes no claim about the ruling. For all generators at once use `PrimitiveCubicResponse.marked_iff`.

#### Native genus-two first moments at primitive curves

For one insertion $\tau_1(a)$ on $\overline M_{2,1}$, the external cotangent uses one of the four available degrees. A cubic packet can therefore test this integral. It does not determine the complete one-marked class.

The [native archive](../../environments/gkm-primitive-cubic-moment.json) covers all six primitive directions, including the X1 ruling. The [exporter](../../scripts/gkm_primitive_cubic_moment.py) calls `gkm_localization` with the equivariant point insertion $e_i\delta_i$ and divides by the signed Euler class $e_i$. For each incident wall and each marked end, the three choices of genus at that end give the common moving factor times $(1,2,-3)/1152$. The [localization calculation](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicLocalization.lean) derives these factors from the edge and vertex routines. The [Lean replay](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMomentReplay.lean) checks 17 nonzero denominators, 54 individual nonzero contributions, and 26 projector totals including 11 empty lists. Every total vanishes. A sign change can preserve that total and still fail the individual checks.

The [infinitesimal action](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicAction.lean) uses the same theory's degree-zero vertices with inverse-column projectors. It varies the marking and handle in the moving frame, inserts the translation at an extra marking, acts by the inverse loop at the original marking, glues two elliptic components, and adds the diagonal cubic row. The marking orders the components. For loop order $m$, the node powers are $m-1-\ell$ and $\ell$ with sign $(-1)^\ell$. The [forgetful proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicForget.lean) kills the section correction using the new cotangent, and the [gluing proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicNode.lean) puts the old cotangent on the marked component.

The [mixed terms and frame motion cancel](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicBackground.lean) independently of the producer totals. For a proposed matrix $Y$ with the prescribed classical part and equation at $m=2$, the remaining discrepancy at projector $i$ is $e_i Y^{+}_{ii}/24$ under the rational normalization above. [`archive_iff`](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicBinding.lean) makes agreement with the archive equivalent to matching the submitted normalized coefficient in that direction. [`basis_iff`](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMoment.lean) gives the equivalent test on the original surface basis. This uses invertibility of the restriction matrix.

**Replay a named request offline.** The [query adapter](../../scripts/gkm_primitive_cubic_query.py) accepts each basis state at each of the five positive vectors in the first-window table. X1's ruling `[0,1]` lies outside its energy-one packet. On X2 the first positive packet row `[0,0,1]` corresponds to generator index 2. Lean checks both indices against the full curve and verifies the ordered label independently.

```sh
lake build AxiomaticGW.GKM.Interoperability
out=$(mktemp -d)
python3 -B scripts/gkm_primitive_cubic.py export "$out/calibration.json" --target X1
python3 -B scripts/gkm_novikov_action.py export --target X1 --order 3 --energy 1 \
  --calibration "$out/calibration.json" --output "$out/packet.json"
printf '%s\n' '{"target":"X1","genus":2,"class":[1,0],"insertions":[["pt",1]]}' >"$out/request.json"
python3 -B scripts/gkm_packet_descendant.py "$out/request.json" --packet "$out/packet.json" \
  --calibration "$out/calibration.json" --native-cubic \
  --certificate "$out/First.lean" >"$out/receipt.json"
lake env lean --threads=1 -DwarningAsError=true "$out/First.lean"
```

The receipt records the request, calibration, packet and projector archive digests. `coefficient_test` compares the actual submitted matrix to the projector tests. `archive_terms` expresses the named `moment_prediction` as the restriction-weighted sum. `cubic_moment_value` is the exact scalar $0$. The flag `geometric_comparison` stays `required`.

#### Comparing the primitive classes before integration

The [fixed-locus sum](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicClassComparison.lean) is a class on $\overline M_{2,1}$ with exact equivariant coefficients. A primitive vector selects a degree-one edge. For each active wall the calculation uses its deformation factor once and includes both orientations. With outgoing tangent $u$ at the end $i$ and tangent $-u$ at $j$, the [three contributions](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicCovers.lean) are as follows.

- When the marking lies at the far rational tip $j$, stabilization retains the flag at $i$ as the marking. Its insertion carries the restriction at $j$.
- When the genus-two vertex at $i$ carries the marking, the empty tip contributes $-u$ and the extra flag is forgotten. The [forgetful expansion](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicStabilization.lean) uses projector pullback and $\kappa_0=3$ for the first two powers, then produces the translation.
- When both vertices have genus one, the marking orders the branches. Expanding the two [smoothing factors](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicNodeSeries.lean) gives the divided difference and a term with coefficient $u^{-5}$ and powers $(2,1)$. Pushing this term forward gives codimension four.

The [oriented contraction](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicOriented.lean) recovers the moving frame and the normalized cubic loop. `through_three` proves that the fixed-locus class minus this action lies in codimension four. It uses projector pullback and the dilaton identity above. `test` therefore gives equality of pairings against **every homogeneous stable-curve class of positive codimension**. The untested degree-four part can affect the primary integral.

**Reading the certificate.** The [geometric inputs](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicRealization.lean) include the flat unit, constant-map class identifications, the rational tautological and Hodge relations, coefficient extensions, cotangent and pushforward laws, and the dilaton identity. [Projector pullback](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicProjector.lean) follows from the two-marked constant-map class and the unit. These data also give all four families of source moments. The receipt names four further proofs.

- `localization_action_comparison` names `class_comparison` for the selected direction and basis insertion.
- `native_terms` [decomposes the entire class](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicPieces.lean) by wall, marked end and genus at that end. [Each unweighted pairing](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicTermwise.lean) equals the nonzero fraction in the corresponding archive slot. The marked end switches in the far-tip case. The three ratios before multiplying by the moving factor are $1/1152$ for the [marked rational tip](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicCarriedPairing.lean), $1/576$ for the [elliptic split](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicBridgePairing.lean) and $-1/384$ for the [empty rational tip](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicForgottenPairing.lean). The insertion restriction can vanish and is applied separately.
- `localized_moment` pairs the fixed loci with the stable cotangent and recovers `moment_prediction`. This step uses no positive-curve virtual class.
- `ordinary_of_localization` assumes that the supplied CohFT class at this curve agrees with the stabilized sum through codimension three. The receipt records this as `virtual_localization`. For these requests `ordinary_comparison` names `packet_invariant`. The earlier helper accepting a direct class comparison and degree-zero moments is listed as `reduction_of_action_comparison`.

The stable cotangent and the moving-tip descendant require separate treatment. [`descendant_eq_integral`](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveFirst.lean) removes the only positive tail by the vanishing of the classical primary at its attached state. The conclusion specializes the calibrated reduction to zero. The [stable-map comparison](#from-a-submitted-packet-to-a-stable-map-descendant) below makes the geometric hypotheses explicit. At this power the result is independent of the tail calibration.

#### Reading the composed cubic packet

The [import comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicImported.lean) checks the following statements for the named surface state. `packet_graph` identifies the submitted truncated `surfaceClass` with the graph sum of the normalized candidate at the full curve vector. It uses the exported moving frame, both norms, the loop through order three and the translation through order four. Equality is required only in the certified energy window. `packet_entries` verifies the highest-order leg, translation and three ordered node entries of that graph.

Write $L,Q,C$ for the three positive loop coefficients, $A_3$ for the cubic adjoint in the moving metric, $P$ for the forward change of basis and $H$ for the diagonal inverse metric. The [inverse legs](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicAdjoint.lean) carry the sign $(-1)^m$ in order $m$. The [marked coefficient](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMarkedLeg.lean) in the submitted basis is $-A_3 P$. The quartic unit translation is $A_3 \mathbf 1$. Taking the primitive curve coefficient of the leg includes the derivative of $P$.

| Flag powers | [Ordered node matrix](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicPacketEdge.lean) |
| --- | --- |
| $(2,0)$ | $A_3 H$ |
| $(1,1)$ | $(LQ-C)H$ |
| $(0,2)$ | $(A_3 H)^{\mathsf T}$ |

For the [mixed term](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMixed.lean), put $b_i$ equal to the first classical Bernoulli coefficient and $B_m$ equal to the pure positive correction at order $m$ in the selected direction. Before raising the second index the primitive entry is
$$
b_i b_j (B_1)_{ij}+(b_i-b_j)(B_2)_{ij}-(B_3)_{ij}.
$$
The [two-flag division](../../AxiomaticGW/GKM/GiventalCubicEdge.lean) also retains the contribution of the moving inverse metric on the diagonal.

#### Primitive graph decomposition

For a retained primitive vector $\beta$, `packet_decomposition` starts with the **submitted** surface class at the requested basis column. The only ordered effective splittings are $(0,\beta)$ and $(\beta,0)$. The [primitive product rule](../../AxiomaticGW/GKM/GiventalPrimitiveCoefficient.lean) chooses one vertex, leg or edge for the positive coefficient. Every other factor is evaluated at zero. This argument works even when a classical factor vanishes.

The [graph formula](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicGraphVariation.lean) separates two contributions on each decorated isomorphism class. Both initially carry the reciprocal automorphism order of the original graph.

* **Constant color.** At fixed point $i$ write $m_i$ for the diagonal infinitesimal motion of the projector frame. The [metric calculation](../../AxiomaticGW/GKM/GiventalPrimitiveMetric.lean) gives $2m_i(\sum_v(g_v-1)+|E|)=2m_i(g-1)$. At genus two this combines with the moving input column to give `PrimitiveCubicExpansion.motion`. The [unit variation](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicKappa.lean) removes one copy of a supported $\kappa_r$ at a vertex. Repeated copies contribute once per distinct index, by the forgotten-mark factorials. The [marked leg](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicLegVariation.lean) has the opposite sign on the pure Taylor insertion.
* **Change of color.** Every other edge preserves color, so only a separating edge can contribute. The [cut formula](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicBridgeCut.lean) retains both classical components. At first and second flag powers $p,q$, the factor joining colors $i,j$ is
  $$
  e_j\sum_{l=0}^{p}\sum_{r=0}^{q}
    c_i(p-l)c_j(q-r)(-1)^r(B_{l+r+1})_{ij},
  $$
  where $c_i$ is the classical inverse leg and $e_j$ is the Euler weight. The [orbit formula](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicBridgeOrbits.lean) divides by the two component automorphism orders. An old marking rules out exchanging the branches. There is no extra factor of two. For one marking in genus two, both components have genus one and exactly one carries the old marking.

With `Z.LegPsiCompatible`, `packet_reduction` turns the marked insertion of order $r$ into ordinary multiplication by $\psi^r$ on the classical graph through order $3-r$. The [precision theorem](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMarkedPrecision.lean) permits the full classical graph in this product modulo codimension four.

The [comparison criterion](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicMarkedResidual.lean) splits the remaining difference into a forgetful term and an elliptic term. Both can be computed before integration.

1. **Forgetting an extra mark.** [Counting isomorphisms](../../AxiomaticGW/GKM/GiventalKappaCount.lean) transfers the automorphism denominator when a distinguished decoration is removed. [Reindexing](../../AxiomaticGW/GKM/GiventalKappaTransfer.lean) gives one insertion at each vertex of the smaller graph, with that graph's own symmetry divisor. The [realization proof](../../AxiomaticGW/GKM/GiventalKappaRealization.lean) starts with the forgetful formula for a corolla. At a separating node the logarithmic kappa class pulls back to the sum on the two components. At a handle there is one connected source. Thus [the unit term](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicKappaComparison.lean) is exactly multiplication by $\kappa_r$ on the classical sum through degree $3-r$ for $1\le r\le3$.
2. **Gluing the elliptic branches.** The [ordered source pairs](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicEllipticOrbits.lean) have total codimension at most two, since the node adds one. The first component has the original mark and the first flag. The second has the other flag. [Gluing and relabelling](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicEllipticPush.lean) transport the decorated sum to the separating pushforward. The [power expansion](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicEllipticExpansion.lean) separates the two cotangent powers from the classical legs, preserving the sign on the second branch. Source degree three pushes to degree four, and larger terms vanish by dimension. The [two classical elliptic components](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicEllipticClassical.lean) are identified using the constant-map Hodge formulas and injectivity of integration on the top degree of $\overline M_{1,2}$.

#### From a submitted packet to a stable-map descendant

For a retained generator $\beta$ and basis column $j$, let $B_{\beta,j}$ be the submitted graph coefficient and $L_{\beta,j}$ the stabilized fixed-locus sum. The generated `submitted_graph` transports the graph identity to the exact request. Then `packet_truncated` applies [the class theorem](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicClassClosure.lean) in the quotient of the equivariant cohomology module by its top degree,
$$
[B_{\beta,j}]=[L_{\beta,j}]\quad\text{in } H(\overline M_{2,1})/H^{8}(\overline M_{2,1}).
$$
Here $H^8$ is complex codimension four. The hypotheses include [constant-map and stable-curve geometry](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicRealization.lean), [realization and universal-curve laws](../../AxiomaticGW/GKM/GiventalKappaRealization.lean), elliptic top-degree detection, and compatibility of the rational realization with coefficient extension on decorated strata through codimension three. This equality uses no positive-curve virtual localization hypothesis. It leaves the top degree, and hence the primary integral, undetermined.

**The curve-zero projector.** [The comparison](../../AxiomaticGW/GKM/Fixtures/MarkedProjectorComparison.lean) computes the projector from the one-marked constant-map formula in the rational realization. It needs no further hypothesis equating the projector to the full order-four Bernoulli graph. The [constant and linear terms](../../AxiomaticGW/GKM/Fixtures/MarkedProjectorLow.lean) combine the two orientations of the separating edge, each with half weight. The [quadratic formula](../../AxiomaticGW/GKM/Fixtures/MarkedClassicalQuadratic.lean) accounts for all 17 strata. In degree three the [formal frame](../../AxiomaticGW/GKM/Fixtures/MarkedCubicFrame.lean) consists of the 49 archived columns and 13 further graphs. The latter have an overdecorated elliptic leaf or trivalent rational component. [Component dimension and gluing](../../AxiomaticGW/GKM/Fixtures/MarkedCubicExcess.lean) force all 13 images to vanish for arbitrary weights. The [remaining graph terms](../../AxiomaticGW/GKM/Fixtures/MarkedProjectorDegrees.lean) give the complete vertex, since the rational quartic part vanishes by the original relation witnesses. Replacing the full Bernoulli graph by its cubic truncation then changes at most degree four.

| Step | Checked calculation | Geometric input |
| --- | --- | --- |
| Two-point $S$ | `packet_calibration` lowers the reconstructed coefficient $k+1$ at $\beta$ to the [one-sheeted toric two-point column](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicCalibration.lean) with powers $(0,k)$. Together all basis columns determine the operator uniquely. `packet_first` specializes its first raised column to the ordinary reconstruction. | Identifying the metric and lowered two-point fixed loci with the geometric pairing and invariants. The exchange reconstructs $S$ separately from the submitted $R$ and translation. |
| $R$ and translation | The [normalized equation](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicConnection.lean) fixes the cubic candidate in the first window. Replay checks the moving metric, loop and inverse legs through order three, and flat-unit translation through order four. | Identifying the geometric connection with that normalized differential equation and its initial data requires geometric justification. |
| Virtual pushforward | `packet_truncated` computes the class of the stabilized sum. The fixed-locus weights, smoothing factors and both orientations are explicit. | The virtual class pushed to curves must equal $L_{\beta,j}$ through degree three. The imported scalar archive cannot supply this hypothesis. |
| Stable-map cotangent | [The descendant theorem](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicDescendant.lean) reduces the original cotangent using the rational-tail identity. | Regular base change of the complete virtual classes at zero and $\beta$, together with the ordinary stable-map intersection, stabilization and rational-tail laws. |

[The native fan sum](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicFan.lean) ranges over every wall in the producer tables with the requested full primitive curve. `defined_at` proves that the outgoing weight is nonzero and the edge factor is defined. `stabilized_eq` identifies the two orientations and the three genus distributions per orientation with the quantum presentation's sum in the entire cohomology ring. The reindexing preserves the top degree. The subsequent comparison with the cubic graph in `PrimitiveCubicFan.packet` takes place modulo degree four. Use `localized_eq` to express the virtual-localization input directly in the fan basis.

The equivariant `CurveClassCohFT` has no virtual dimension grading over the localized character field. The [base change relation](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassSpecialization.lean) expresses each complete pushforward as a finite sum of rational classes with regular coefficients. It specializes its integral against any rational test class. Only the ordinary `GromovWittenTheory` over $\mathbb Q$ carries the virtual dimension grading.

The resulting `packet_invariant` proves that $\int B_{\beta,j}\psi_1$ specializes to the ordinary stable-map $\tau_1$ invariant and that this invariant is zero. The only possible positive tail leaves a vanishing curve-zero primary. Consequently this deduction is independent of the two-point column. The separate calibration theorem is needed to use that column in other reductions. For genuinely nonzero tests see [three nonzero scalar comparisons and their shared inputs](GKMNonzeroDescendants.md).

Verify the archive offline with the first two commands. The last command optionally regenerates it from the pinned local producer under Sage and admcycles.

```sh
python3 -B scripts/gkm_primitive_cubic_moment.py check environments/gkm-primitive-cubic-moment.json
python3 -B scripts/gkm_primitive_cubic_moment_replay.py --check
conda run -n axiomatic-gw-sage python -B scripts/gkm_primitive_cubic_moment.py \
  check environments/gkm-primitive-cubic-moment.json --producer "$GKM_PRODUCER"
```

#### Higher cotangent powers in the primitive window

For one insertion $\tau_r(a)$ with $r>0$, the missing degree-four component of the positive class pairs to zero. The [stable-map formula](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicPowers.lean) adds a separate contribution for each surviving two-point tail. Write $C_0$ for the full constant-map graph and $S_m[\beta]$ for the raised column at inverse-loop power $m$. The complete expression is
$$
\int B_{\beta,a}\psi^r+
  \sum_{k=\max(0,r-5)}^{r-1}
  \int C_0(S_{k+1}[\beta]a)\psi^{r-1-k}.
$$
A primitive curve has just one possible positive tail splitting. The bound leaves at most five orders because $\dim_\mathbb C\overline M_{2,1}=4$. The order-three loop suffices for the positive class even when the independently reconstructed two-point column has higher order. The [curve-zero comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicZero.lean) identifies the full rational graph with the cubic tensor on every flat input. It uses the marked projector identity, including its degree-four relation. This step matters when $k=r-1$, since the exterior cotangent exponent is then zero. The [submitted expression](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicSubmitted.lean) uses both rows of the same jet and the independently calculated two-point columns. This calculation does not cover the primary $r=0$.

[Every raised column](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicTailColumns.lean) specializes to the corresponding reconstructed ordinary matrix. Its geometric identification follows from the WDVV reconstruction, the line and exceptional seeds and the surface laws in `SurfaceDescendant.reconstructedCalibrationMatrix_eq`. [Multilinearity](../../AxiomaticGW/GKM/Fixtures/PrimitiveCubicTailBaseChange.lean) extends regular base change on rational basis states to each complete moving column. Individual fixed-locus fractions can still have poles.

For $r\ge 2$ the receipt lists the inverse-loop orders under `tail_orders`. The receipt's `ordinary_comparison` points to `packet_checked_of_wdvv`, which derives the calibration identity from the ordinary reconstruction inputs and relates the complete expression to `request.checkedEval U`. The earlier `packet_checked` remains available when that identity has already been supplied. The theorem `submitted_value` rewrites the entire expression with the submitted tensor. The theorem `submitted_checked_of_wdvv` specializes this expression. The [three nonzero replays](GKMNonzeroDescendants.md#packet-to-number-replay) additionally compose this theorem with the ordinary reconstruction. Only the first power uses the archive of vanishing first moments.

#### A labelled descendant from a cubic packet

For the X1 calibration above, the following request has no markings and curve vector `[0,0]`. The packet includes the exceptional direction too.

```sh
python3 -B scripts/gkm_novikov_action.py export --target X1 --order 3 --energy 1 \
  --calibration "$out/calibration.json" --output "$out/packet.json"
printf '%s\n' '{"target":"X1","genus":2,"class":[0,0],"insertions":[]}' >"$out/request.json"
python3 -B scripts/gkm_packet_descendant.py "$out/request.json" --packet "$out/packet.json" \
  --calibration "$out/calibration.json" --native-cubic \
  --certificate "$out/Descendant.lean" >"$out/descendant.json"
lake env lean --threads=1 -DwarningAsError=true "$out/Descendant.lean"
```

Use the target, energy and class vectors in the table above for X0 and X2. The [query adapter](../../scripts/gkm_packet_descendant.py) independently reconstructs the held calibration and binds the proof to the submitted coefficients. It accepts stable requests with $3g-3+n\le 3$ in that window and [one positive genus-two cotangent power](#higher-cotangent-powers-in-the-primitive-window) at a retained primitive curve in dimension four. Keep the ordered insertions and the entire curve vector in the request. The receipt records separate digests for request, packet and calibration.

Only the unmarked genus-two request at curve zero receives `unmarked_specialization` and `unmarked_ordinary_value: [0, 1]` under the [stated geometric assumptions](#the-unmarked-tangent-class-at-curve-zero). With no labels, [descendant reduction](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoDescendant.lean) has no rational tails. The mixed Hodge contribution at a fixed point with weights $u_i,v_i$, Euler factor $e_i$ and logarithmic coefficients $b_i,c_i$ satisfies
$$
e_i(576 b_i^3 + 120 c_i) = -(1/u_i + 1/v_i).
$$
These fractions cancel after summation over all fixed points. This proves regularity and zero for the integrated expression. It gives no vanishing statement for the ambient class or for individual fractions. Other requests retain the conditional `ordinary_comparison` theorem and require their own geometric comparison and regularity proof.

### Energy two on the one-point blowup

The [X1 calibration](../../environments/gkm-hirzebruch-two/X1.json) uses the version-two exchange through loop order two and translation order three. The ordered rows are $0$, $E=(1,0)$, $F=(0,1)$ and $2E=(2,0)$, with energy weights $(1,2)$. The two rows of the original window are unchanged. At $F$ the only splittings are $(0,F)$ and $(F,0)$. At $2E$ there is also $(E,E)$. For example, the latter contributes $R_1[E]T_2[E]$ to the coefficient of the translated-unit equation. Dropping this term fails the [exact regression](../../scripts/test_gkm_hirzebruch_two.py).

Run the following from the research checkout with the Lean toolchain and dependencies already installed. Neither calibration checking nor certificate replay needs Sage or network access.

~~~sh
lake --no-cache --no-ansi --wfail build AxiomaticGW
python3 -B scripts/gkm_hirzebruch_two.py check environments/gkm-hirzebruch-two/X1.json
python3 -B scripts/gkm_hirzebruch_two.py replay environments/gkm-hirzebruch-two/X1.json \
  --output /tmp/HirzebruchTwo.lean
~~~

The [adapter](../../scripts/gkm_hirzebruch_two.py) reconstructs the proposed data from five pinned reports. The last two add [twenty symmetric cubics](../../environments/gkm-hirzebruch-two/cubics.json) and [four elliptic primaries](../../environments/gkm-hirzebruch-two/primaries.json) at $2E$. All are zero. Nevertheless the linear loop has nonzero diagonal at $2E$. In zero-based projector order, `double_diagonal` proves

$$
R_1[2E]_{11} = \frac{xy}{2(x-y)^5}\ne 0 .
$$

To recheck all scalar inputs with the pinned producer, set `GKM_PRODUCER` to the local `gkm_localisation` checkout or its `gkm_localization` package directory and run

~~~sh
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/gkm_hirzebruch_two.py check \
  environments/gkm-hirzebruch-two/X1.json --producer "$GKM_PRODUCER"
~~~

This repeats 16 ordered two-point entries, 20 symmetric cubics and four elliptic primaries for each of the three positive classes. Exact rational functions are compared before specialization.

**Choice of calibration.** On the exceptional ray write $q=Q^E$, $\delta=q\,d/dq$, and work in the classical fixed-point basis. The [second coefficient calculation](../../scripts/gkm_hirzebruch_two_loop.py) solves $P C=U P$ for anticanonical multiplication $C$ and diagonal $U$ with $P\mathbf1=\mathbf1$. If $P=I+qM+q^2 N$, its inverse has second coefficient $M^2-N$. Set $H=(\delta P)P^{-1}$, so $H[2E]=2N-M^2$. The normalized divisor equation used to select the candidate is

$$
[U,R_{k+1}]=\delta R_k-HR_k+R_k\operatorname{diag}(H),\qquad R_0=I.
$$

Classical eigenvalue differences determine the off-diagonal entries. The next equation determines the diagonal, for instance $2R_1[2E]_{ii}=\sum_{j\ne i} M_{ij}R_1[E]_{ji}$. At $F$ the primitive resolvent uses the tangent-sum gap divided by two. The independent Python test checks the equation at every retained class with the full energy derivation, including the diagonal at $k=2$. The full matrix $R_3$ is outside the truncation.

**What Lean checks.** The [replay](../../scripts/gkm_hirzebruch_two_binding.py) verifies both inverse transformations, metric, flat unit and opposite-parameter loop equations by full convolution in $\mathbb Q(x,y)$. Its `native_generator` matches the moving basis, both metric weights and $R_1,R_2$ to the [native first-order data](../../AxiomaticGW/GKM/Fixtures/GeneratorCalibration.lean) for both generators. The [ring projection](../../AxiomaticGW/GKM/Fixtures/GeneratorProjection.lean) keeps the zero class and that generator in dual numbers. It [commutes with graph evaluation](../../AxiomaticGW/GKM/Fixtures/GeneratorGraphProjection.lean), including edge and symmetry factors. The [agreement theorem](../../AxiomaticGW/GKM/Fixtures/GeneratorGraphAgreement.lean) then gives `generator_class` for all surface inputs through stable dimension two, even across different energy bounds. This projection loses the double coefficient, which is checked separately in the full packet.

The [first-window comparison](../../AxiomaticGW/GKM/Fixtures/GeneratorFirstWindow.lean) transports the elliptic primary class identity at $E$. At $F$ the adapter instead compares the projected coefficients directly with the two ruling walls. The normalized divisor equation at $2E$ is a calibration choice checked symbolically in Python. Identifying it with the geometric reconstruction and identifying the imported correlators with virtual localization remain separate obligations.

The same replay now returns `surface_window` and `double_separating`. Use `surfaceWindow G H K` with the [geometric inputs below](#class-valued-unit-and-sewing) for the six laws at all four classes. For a separating boundary with stable components `s` and `t` and ambient dimension bound `hd`, apply `double_separating G H K s t hd`. Its [three terms](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoWindow.lean) contract the submitted class tensors at $(0,2E)$, $(E,E)$ and $(2E,0)$ in the accepted pairing. The middle term occurs once. The ruling cannot occur in this sum.

**Replay a labelled ruling query.** Choose one of the two directories below. Each invocation checks the four calibration rows, the ordered query, the native fixed loci and the proposed stabilized classes. It writes one Lean file after all axiom audits pass. Use separate output paths for each claim.

~~~sh
python3 -B scripts/gkm_hirzebruch_two.py replay environments/gkm-hirzebruch-two/X1.json \
  --cover environments/gkm-elliptic-covers/ruling --output /tmp/RulingCover.lean
python3 -B scripts/gkm_hirzebruch_two.py replay environments/gkm-hirzebruch-two/X1.json \
  --pair environments/gkm-elliptic-pairs/ruling --output /tmp/RulingPair.lean
~~~

For independent byte checks pass `--calibration-sha256`, `--query-sha256`, `--inventory-sha256` and `--classes-sha256` from a held receipt. The receipt also lists the producer revision, ordered query, full retained classes, ordinary value, Lean digest and audited theorems. The optional `--producer` reruns the 120 calibration measurements. To regenerate the locus and class packets use the [inventory workflow](GKMFixedLocusInventory.md#one-marked-elliptic-covers).

| Submitted query at $F$ | Before integration | Integrated and specialized | Imported family |
|---|---|---|---|
| $\tau_1(\mathrm{pt})$ | `submitted_cover_class` | `submitted_cover` | `imported_cover` |
| $\mathrm{pt},\tau_1(H)$ | `submitted_pair_class` | `submitted_pair` | `imported_pair` |

Both have ordinary value $-1/12$. The first uses eight native fixed loci. The second uses sixteen and preserves the position of each label. A shared numerical result cannot substitute one request for the other. The same commands accept the archived X1 exceptional queries at the corresponding arity. They reject $2E$ as a generator query.

For [one marking](../../AxiomaticGW/GKM/Fixtures/GeneratorEllipticComparison.lean), at power $n+1$ the surviving transfer orders are $n$ with a cotangent on the main component and $n+1$ without one. Order zero keeps the original curve. For [two markings](../../AxiomaticGW/GKM/Fixtures/GeneratorPairComparison.lean), testing the primary against cotangents and integrating its nineteen top strata gives the integral without a top-degree detection hypothesis. The [full class proof](../../AxiomaticGW/GKM/Fixtures/GeneratorPairClass.lean) also tests the rational tail and assumes that integration detects degree two. The proofs use the corresponding stable-curve realization laws and, for two markings, the one-marked Hodge identity.

**Importing a family.** Supply a `FixedPointClassInput` over the accepted frame. Its primary tensors on the restriction columns must match the geometric formulas at zero and the selected generator. [Closure under splitting](../../AxiomaticGW/GKM/Fixtures/GeneratorClassImport.lean) removes any comparison with unrelated curves. The two-point operators need agreement through the largest insertion power. To discharge this last premise from scalar comparisons, import `AxiomaticGW.GKM.Fixtures.GeneratorImportedCalibration` and apply `GeneratorProjection.calibration_of_native X d F cal m hm hloc` for $m\leq3$. Here $F$ denotes the imported family, $hm$ is the bound and $hloc$ compares each lowered entry with `EquivariantCalibrationReplay.paired`. For larger powers, `(GeneratorProjection.calibration_iff_toric X d F cal m).mpr` takes the corresponding single-cover localization comparisons at powers $(0,k)$ for $k<m$. The pairing and metric inverse perform the index raising. These scalar comparisons alone do not identify any primary class.

For both ruling commands the largest power is one. This Lean example discharges exactly the tail hypothesis `hc` of `imported_cover` or `imported_pair` using the sixteen entries at powers $(0,0)$. The indices are in the accepted surface basis, in row and then column order.

~~~lean
import AxiomaticGW.GKM.Fixtures.GeneratorImportedCalibration

open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
open EquivariantCalibrationReplay (accepted paired)
open SmallQuantumGeneratorComparison (generator)
open SurfaceTarget (hirzebruchOne)

example {C : StableCurveCohomology Coefficient}
    (F : FixedPointClassInput (accepted hirzebruchOne) hirzebruchOne.effective C)
    (cal : ℕ → hirzebruchOne.Curve → Module.End Coefficient (Fin 4 → Coefficient))
    (loc : ∀ i j : Fin 4, F.inBasis.pairing.form (Pi.single i 1)
      (cal 1 ![0, 1] (Pi.single j 1)) = paired hirzebruchOne 0 1 i j) :
    ∀ k, 0 < k → k ≤ 1 → cal k (generator hirzebruchOne 1) =
      GeneratorProjection.calibration hirzebruchOne k (generator hirzebruchOne 1) := by
  apply GeneratorProjection.calibration_of_native hirzebruchOne 1 F cal 1 (by decide)
  intro k hk i j
  have e : k = 0 := by omega
  subst k
  rw [show generator hirzebruchOne 1 = ![0, 1] by decide +kernel]
  exact loc i j
~~~

The result for the imported family uses the ungraded `CurveClassCohFT.reduce` over $\mathbb Q(x,y)$. Ordinary specialization applies to the complete integral.

**Composite curves.** For a stable request at $\beta$, import `AxiomaticGW.GKM.PacketClassImport` and use [`F.reduce_eq_packet`](../../AxiomaticGW/GKM/PacketClassImport.lean). Take the first projection of each ordered splitting of $\beta$. These are precisely the possible effective summands, including zero. They stay in the energy bound and are closed under further splitting.

1. For each summand, compare the imported primary class on every tuple of restriction columns with the packet tensor on the corresponding basis vectors. Use the genus and marking set of the request.
2. For each positive summand and each $0\le k<m$, compare the two operators of Taylor order $k+1$ after lowering with the imported pairing. Here $m$ bounds the requested powers. It suffices to compare each ordered pair of basis vectors.
3. Apply the theorem with a jet covering the ambient dimension. Multilinearity and perfectness give the comparisons on arbitrary states. The conclusion is equality between the imported reduction and `PacketDescendant.descendant`.

**The exceptional double.** At $\beta=2E$, [`HirzebruchTwoWindow.reduce_double`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoImport.lean) instantiates these tests with the [native two-point operators](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTails.lean). The [compiled elliptic example](../../AxiomaticGWTest/GKM/HirzebruchTwoWindow.lean) uses powers $(3,1)$, primary comparisons at $0,E,2E$ and three lowered tables at each of $E,2E$. Supplying geometric comparisons for this class is still necessary.

Use the [first](../../environments/gkm-first-calibration-comparison.json) and [higher](../../environments/gkm-higher-calibration-comparison.json) two-point reports with the ordered basis $(1,H,E,\mathrm{pt})$. Check their exact export with `python3 -B scripts/gkm_calibration_sewing.py --check`. At each Taylor order $k$, the attaching state labels the row and the retained state labels the column. The cotangent powers are $(0,k-1)$. Lean checks the full curve vector and order, then proves that left multiplication by the inverse metric gives the recorded operator. In zero-based coordinates the nonzero entries at $2E$ are

| $k$ | Lowered table | Raised operator |
|---|---|---|
| 1 | All zero | All zero |
| 2 | $(2,2)=-1/2$ | $(2,2)=1/2$ |
| 3 | $(0,2)=1/4$, $(2,0)=-3/4$ | $(0,2)=xy/4$, $(1,2)=y/4$, $(2,0)=3/4$, $(3,2)=1/4$ |

Thus padding the generator operator by zero already fails at order two. At order three an ordinary check would miss the first two character terms. The [specialization proof](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoOrdinary.lean) covers all 48 entries before identifying the ordinary matrix with the recursion.

The three measured orders remain available as `calibration`. Use [`allCalibration`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAllTails.lean) beyond that table. Lean proves agreement through order three and [ordinary specialization](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAllOrdinary.lean) at every positive order on $E,F,2E$. At $2E$ there are [14 ordered two-point supports](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTailSupport.lean). The [vertex and edge calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTailWeights.lean) includes the central vertex carrying both markings. Its four-pointed rational factor contributes at power one. Omitting it changes the second attaching operator.

Let $C$ denote equivariant cup product by $c_1$, and $A_n,B_n$ the raised operators of order $n+1$ at $E,2E$. Lean verifies the [recurrences](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAllRecurrence.lean)

$$A_{n+1}=CA_n-A_nC,\qquad 2B_{n+1}=CB_n-B_nC+A_0A_n.$$

The interior product is ordered. [`TailEquations.unique`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTailUniqueness.lean) determines the complete sequence from $A_0,B_0$ under these equations. `TailEquations.reduce` compares a supplied family with the packet for arbitrary powers and any stable arity covered by the jet. It still needs the three primary **classes** at that arity. The [two-marking regression](../../AxiomaticGWTest/GKM/HirzebruchTwoWindow.lean) exercises this interface. It does not derive the primary classes from those matrices.

**Ordinary stable descendants.** For the X1 energy-two certificate, import `AxiomaticGW.GKM.Interoperability` and work in its generated namespace. For any bound `m` on the requested powers, supply the two-point hypothesis of [the ordinary comparison](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketOrdinary.lean) as follows.

~~~lean
PrimitivePacketOrdinary.ordinary_of_calibration X frameCertified certified hs hN Z psi IE
  HirzebruchTwoWindow.allCalibration m (fun k hk _ ↦ HirzebruchTwoWindow.allCalibration_specializes k hk)
  A F N₀ H hsource hboundary p hp P T U laws Hdiv hpair hline hE houtput K regular
  β hb d a v ha hd
~~~

Here `hs` and `hN` certify the stable arity and the dimension bound. The ordinary theory supplies the WDVV exchange, surface identification, line and exceptional seeds, divisor, string, dilaton and rational-tail laws. The premise `regular` compares complete equivariant ancestor integrals with the ordinary theory on basis tuples, for each of the four retained curves and total cotangent power at most the dimension. The conclusion concerns the ordinary limit of the whole descendant at regular states. The imported-family comparison above uses just the summands of the particular curve. Neither result constructs a virtual class from an integral.

#### Cubic precision at twice the exceptional class

The [cubic archive](../../environments/gkm-hirzebruch-two-cubic.json) extends the four ordered rows of the quadratic calibration. Its provenance pins the original bytes and scalar inputs. Reproduce it in the prepared research checkout without Sage.

~~~sh
lake --no-cache --no-ansi --wfail build AxiomaticGW.GKM.Interoperability
f=environments/gkm-hirzebruch-two-cubic.json
out=$(mktemp -d)
python3 -B -W error scripts/gkm_hirzebruch_two_cubic.py check "$f"
python3 -B scripts/gkm_hirzebruch_two_cubic.py replay "$f" \
  --calibration-sha256 c2766a9e157da07b29e2b71c0191b244ba591bd7cf1ff2750d07768efa5636a1 \
  --output "$out/HirzebruchCubic.lean" >"$out/receipt.json"
~~~

Write $M=P[E]P[0]^{-1}$ and $N=P[2E]P[0]^{-1}$ for the two nonconstant rows of the change of basis on the exceptional ray. The connection $(\delta P)P^{-1}$ has coefficients $M$ and $2N-M^2$. The [exact calculation](../../scripts/gkm_hirzebruch_two_cubic.py) solves the normalized equation for the cubic, then checks the moving-frame equation separately in each full curve class using the forward and inverse matrices. This includes the diagonal of the next commutator. The geometric applicability of that equation remains an input.

The [Lean replay](../../scripts/gkm_hirzebruch_two_cubic_binding.py) checks the submitted frame, the cubic metric equation and the quartic unit equation. It derives the four classical eigenvalues and identifies the curve-zero loop through order three with the Bernoulli series. The two normalized transport theorems check 192 entries of the matrix equation at orders zero to two and 16 diagonal entries at order three. [Uniqueness](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTransport.lean) follows by induction on curve energy and loop order for this fixed frame. The next diagonal equation determines the current diagonal without supplying a fourth loop coefficient. The initial data and the geometric identification of the frame remain essential. Its [three ordered splittings](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoCubic.lean) are $(0,2E),(E,E),(2E,0)$. The middle term occurs once.

The [flat-unit calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoTensor.lean) lifts uniqueness of the loop to the translation through order four. For a competing certified jet with the same frame and initial data, `unique_translation` and `unique_tensor` in the receipt give equality of the retained translation and the entire class-valued tensor through dimension three. At dimension four, [`marked_mod_top`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedPrecision.lean) compares the one-marked genus-two ancestor with any certified jet of order at least three solving the same normalized equations with the same classical coefficients. It proves equality modulo degree four. The class products are equal after multiplication by any positive cotangent power by `marked_mul_psi`. The [marked calculation below](#genus-two-rational-tails-at-twice-the-exceptional-class) accounts for the stable-map rational tails.

* In the $(1,3)$ entry of $[z^3]R(-z)^t g R(z)$ the splitting between the left loop times the metric and the right loop has a nonzero middle contribution. The two exterior terms alone fail the equation.
* In the quartic unit equation the two mixed terms cancel after summation. The [regression tests](../../scripts/test_gkm_hirzebruch_two_cubic.py) check the separate nonzero summands and reject perturbations that preserve the metric and unit but violate normalization.
* The next diagonal equation gives $2R_3[2E]_{ii}=\sum_{k\ne i}M_{ik}R_3[E]_{ki}$. In particular,
  $$
  R_3[2E]_{11}=\frac{x(x^2+24xy+288y^2)}{576y(x-y)^7}\ne 0.
  $$
* The genus-two separating pullback includes the contraction of the two exceptional elliptic tensors. This last assertion uses the stated geometric sewing laws. It does not identify the positive-degree genus-two virtual class.

#### Genus-two rational tails at twice the exceptional class

Take the full curve $2E=(2,0)$ on $F_1$. Write $V_b(a)$ for the one-marked genus-two virtual pushforward at curve $b$ with flat state $a$, and $C_m(b)$ for the raised two-point operator of order $m$ (original two-point power $m-1$). For $r>0$ the [ordered transfer](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTails.lean) uses
$$
T_k(a)=V_0(C_{k+1}(2E)a)+V_E(C_{k+1}(E)a).
$$
The assembled class is
$$
V_{2E}(a)\psi^r+\sum_{k=\max(0,r-5)}^{r-1} T_k(a)\psi^{r-1-k}.
$$

The [mixed cotangent proof](../../AxiomaticGW/GW/Descendants/BoundedOneMarking.lean) telescopes successive transfers of the marked power. The curve space has dimension four, leaving at most five orders per splitting. The equal-energy ruling $(0,1)$ does not occur. At $r=1$ and $a=E$, the first double operator vanishes and $T_0(E)=-V_E(E)$. This sign comes from raising the node with the exceptional self-intersection.

**Packet calculation.** In the offline cubic replay above, `marked_completion` compares the [assembled classes](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedPacket.lean) for the submitted cubic and a higher solution on the same frame with the same normalized equations and classical initial data. Use the higher solution for $T_{r-1}$, the only order without a remaining cotangent. For a solution of order at least four, `marked_descendant` proves that integrating this class gives the existing packet evaluator at the exact curve and insertion.

**GW calculation.** [The class reduction](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedReduction.lean) uses the tangent graph at zero and virtual localization for the four primitive basis states at $E$ through codimension three, with the same stable-curve hypotheses as the primitive comparison. It proves equality before integration with $T_{r-1}$ retained. The constant-map primary integral vanishes by the Hodge calculation. The ordinary primitive primary vanishes because the virtual dimension is three and every surface basis state has codimension at most two. With regular base change of the complete virtual classes, the integral of $T_{r-1}$ therefore specializes to zero. Only the ordinary integral may omit that term.

`HirzebruchTwoMarkedReduction.checked_of_wdvv` identifies both limits with the same labelled request under the ordinary WDVV, seed, divisor and rational-tail inputs. The reduced expression still contains $V_{2E}(a)$. The next comparison uses an independent fixed-locus calculation for that term.

#### Thirty marked fixed loci at twice the exceptional curve

The [version-one archive](../../environments/gkm-hirzebruch-two/marked.json) contains all primary one-marked genus-two supports at $2E=(2,0)$ in the basis $1,H,E,\mathrm{pt}$. Sage 10.9, admcycles 1.4 and `gkm_localization` at `a09c6625b280312721c5e0f2f915791781339aa5` provided the fixed loci and the four primary integrals. The [exporter](../../scripts/gkm_hirzebruch_marked_export.py) retains 1,092 local Hodge and smoothing terms over $\mathbb Q(x,y)$, including the unstable vertices. It checks their source integrals using the same eight [Hodge seeds](../../environments/gkm-hodge-reduction-exceptional-cubic.json) as the earlier exceptional calculation. All four total primary integrals vanish. The class calculation retains every graph.

**What is checked.** The offline Python validator reconstructs the full local expansions. The [Lean binding](../../scripts/gkm_hirzebruch_marked_binding.py) checks the support and multiplicities, the old marking, the four restrictions, and the constant monomial of every vertex with the moving edge factors. Lean derives the remaining class factors from the curve geometry. It does not import a list of 1,092 proved monomial identities. The cubic jet and the marked archive share the surface frame, the tangent characters and the full curve convention. The native integrals play no role in the comparison proof.

* [Support](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSupport.lean) gives existence and uniqueness up to the incidence convention. There are six double covers, twenty trees with two simple covers and four parallel pairs. Fourteen rows have total denominator two. The [double-cover formula](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedDoubleCover.lean) uses both the half-character and the deck order two.
* [Tree stabilization](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTrees.lean) multiplies each degree-$n$ flag class by the classical projector through degree $3-n$. For the two forgotten flags the coefficient of $w^{-n-2}$ is $\sum_{i+j=n}\kappa_i\kappa_j+(n+3)\kappa_n$. For one retained and one forgotten flag the coefficient of $w^{-n-1}$ is $\sum_{i+j=n}\psi^i\kappa_j+\psi^n$. The [section calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedKappa.lean) gives $18$ and $4$ at $n=0$ and $10\kappa_1$ and $\kappa_1+4\psi$ at $n=1$.
* [Elliptic components](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedElliptic.lean) use the flat unit and coincidence of evaluations on constant maps to deal with a third label. The [two elliptic chains](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedEllipticFlags.lean) have an empty leaf to forget. The [gluing formula](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedBoundary.lean) also retains both parallel-edge terms. The graph orders already account for branch exchanges.

**Class comparison.** Write $L(a)$ for the sum obtained by stabilizing the submitted graphs and $J(a)$ for the $2E$ coefficient of the cubic semisimple graph action. The [tautological expansion](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedExpansion.lean) proves that $L(a)$ differs from its explicit expression in classical strata, cotangent, κ and elliptic boundary classes only in degree four. Every positive cotangent test therefore gives exact class equality with that expansion. This result uses the stated constant-map, gluing, forgetful and realization laws. It requires no positive-degree loop comparison.

Independently, [the oriented sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSum.lean) and [the moving inverse metric times the moving restriction](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedScalar.lean) give
$$
\operatorname{pr}_0 L(a)=\operatorname{pr}_0 J(a)
  =\bigl(-a_0-3(x+y)a_2\bigr)\,1.
$$
The latter product uses $0+2E$, $E+E$ and $2E+0$. On $\overline{\mathcal M}_{2,1}$, [the comparison](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedComparison.lean) gives $L(a)\psi^r=J(a)\psi^r$ for $r\ge4$ before integration. Only $r=4$ can give a nonzero main term in this range. The tails still matter at higher powers.

**Divisor comparison.** Put
$$
b(a)=\frac{xy\bigl(4(x+y)a_0+(x^2+6xy+y^2)a_2\bigr)}{12(x-y)^4}.
$$
In the order $\psi,\kappa_1$, raw loop and raw separating push, the degree-one component of each expression has coefficients
$$
(10b(a),\ a_2-10b(a),\ b(a),\ 14b(a)).
$$
The [fixed sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedFanLinear.lean) uses both wall orientations, the section terms and the ordered boundary branches. The two trivalent rational centers already have two nodes. Their projection to degree one vanishes. The [packet computation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedJetProjection.lean) distributes $2E$ among the inverse metric, the loop or translation and the moving insertion column. The three permutations of $(E,E,0)$ contribute alongside those of $(2E,0,0)$. The loop weight includes the branch factor $1/2$. The marking distinguishes the two sides of the separating graph.

The [coefficient binding](../../scripts/gkm_hirzebruch_two_cubic_binding.py) checks the sixteen entries over $\mathbb Q(x,y)$ against the submitted jet. [The class theorem](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLinear.lean) extends the basis calculation by linearity. Equality holds before any integration or testing. No independence of divisor classes is needed. The additional input `Disjoint` says that mixed elliptic projectors with three markings vanish at curve zero. [Coincidence of constant evaluations](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedElliptic.lean) implies this condition. The κ, gluing and rational realization laws identify the classes used by the two expressions.

**Codimension two.** Write $Z_d$ for the realization of the $d$-th [boundary-square column](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalQuadraticFrame.lean), starting at zero. The [fixed sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedFanQuadratic.lean) and the [moving packet](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedJetQuadratic.lean) give the same expansion
$$
\operatorname{pr}_2 L(a)=\operatorname{pr}_2 J(a)=\sum_{d=0}^{16} w_d(a)Z_d .
$$
The [coefficient table](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedQuadraticWeights.lean) uses $s=x^2+y^2$, $v=xy$ and $b=(x+y)a_2$. For example, the numerator of $w_0$ on $\kappa_2$ is $(4032s+12672v)a_0+(2880s+9792v)b$ over the common denominator $1152(x-y)^4$. The other two flat coordinates give zero. This calculation needs no linear independence of the seventeen strata.

The [seven tree slots](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTreeQuadratic.lean) multiply the classical projector by the stabilized flag classes. The [six separating slots](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSepQuadraticWeights.lean) keep the two sides and the forgotten leaves distinct. In the [two loop slots](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLoopQuadraticWeights.lean), the [elliptic Hodge expansion](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLoopQuadratic.lean) uses all four rational tails. After closing the branches, twelve times the push of the Hodge divisor is
$$
Z_{10}-2Z_{11}-Z_{12}+2Z_{13}+Z_{14}+Z_{15}+\tfrac12 Z_{16}.
$$

The [ordered color sums](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedContraction.lean) use decorated graph orders. The packet keeps the matrix correction $R_2-R_1^2$, the moving insertion and the merged translation $T_3+T_2^2/2$. The offline binding checks four basis insertions in each of the seventeen columns. The [class comparison](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedQuadratic.lean) extends these checks to arbitrary flat insertions by linearity.

**Codimension three.** The [fixed sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedFanCubic.lean) now has a proved formula for its cubic component. If $Y_d$ denotes the realization of cubic column $d$, then
$$
\operatorname{pr}_3 L(a) = \sum_{d=0}^{48} c_d(a)Y_d .
$$
The [symmetric coefficients](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedCubicWeights.lean) have common denominator $207360xy(x-y)^6$. The numerator for the unit is $(x+y)$ times a symmetric quartic. The exceptional numerator is a symmetric sextic. No linear independence of the $Y_d$ is assumed.

* The [tree terms](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTreeCubic.lean) use [cotangent and κ insertion tables](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTreeCubicTable.lean). Both placements on the symmetric elliptic leaves contribute. Only decorations of excess dimension are discarded.
* The [six separating slots](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSepCubic.lean) and [two loop slots](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLoopCubicWeights.lean) first give the stabilized Hodge expressions. Their raw coefficients need two corrections to agree with the classical graph expansions used in the search. The [loop correction](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLoopCubicCorrection.lean) changes 26 coordinates at slot 13. Slot 14 agrees directly. The [separating correction](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSepCubicCorrection.lean) is a multiple of a common fourteen-entry vector in slots 7, 8, 9, 10 and 12.
* The two residual vectors are certified rational combinations of the forty-five archived PPZ rows. The existing cubic and boundary witnesses together cover every row. Under the same realization hypotheses, both vectors give zero classes. The [boundary sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedBoundaryCubicTotal.lean) and [tree sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedTreeCubicTotal.lean) then give the stated coefficients.

Independently, [packet projection](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedJetHigher.lean) eliminates thirteen formal decorations by local dimension. The [49 ordered contractions](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedCubicContraction.lean) keep the decorated symmetry orders, both flag powers, and up to three vertex colors. The [moving products](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedJetCubic.lean) use the signed adjoint leg. The translation on $\kappa_3$ is $T_4+T_2 T_3+T_2^3/3$, and on $\kappa_1\kappa_2$ it is $T_2 T_3+T_2^3/2$. Products are formed before extracting $2E$.

**Exceptional support.** The [comparison theorem](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedCubic.lean) uses 196 explicit scalar equalities between the jet products and $c_d(e_j)$ for $j=0,\ldots,3$. In the [submitted packet](../../scripts/gkm_hirzebruch_marked_replay.py), the wall colors are 1 and 3. These are fixed points. The two flat labels 1 and 3 happen to denote the pullback line and point. Their restrictions on the wall vanish. The metric, inverse metric, basis change, loop blocks and translation away from the wall have constant exceptional-ray coefficients, and the cross blocks vanish at $0,E,2E$.

The [support proof](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedCubicSupport.lean) applies this information before integration. A graph entirely off the wall has zero coefficient at $2E$. A connected graph meeting both parts has a vanishing edge. On the wall the insertion kills the remaining terms for the line and point. Thus all 98 coefficients for these two labels agree. For arbitrary insertions the [restricted sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedWallColors.lean) keeps just two colors per actual vertex. Repeated arguments at unused vertices do not introduce multiplicities.

**Unit and exceptional divisor.** For the unit and exceptional divisor, the [offline generator](../../scripts/gkm_hirzebruch_marked_factors.py) computes 64 series through $2E$. Lean checks 78 vertex, 48 signed-leg and 66 ordered-edge coefficients against the imported definitions. Each check uses full curve coordinates, including the $E+E$ term of the convolution. The module `HirzebruchColumns` combines these 192 scalar identities in the 98 sums over colored graphs. It extracts the full curve coefficient from the ordered product and divides once by the decorated symmetry order. The joint theorem `cubic_entries` therefore checks all 196 cubic coefficients of the submitted packet. Under the geometric inputs, `through_three` identifies the components of the two classes in codimensions zero through three for arbitrary flat inputs.

**Exact Sage diagnostic.** The optional [column comparison](../../scripts/gkm_hirzebruch_marked_columns.py) reads the pinned bytes and the ordered full-stable generators of admcycles. On the packet side it colors the whole graph, contracts ordered edges and extracts $q^{2E}$ after multiplying the moving factors. On the localization side it enumerates cuts of the decorated graph, distributes the global κ factors over the connected components and applies the submitted graph amplitudes. Both sides share the degree-zero calibration, graph automorphism counts, basis and tangent conventions. The diagnostic assumes the classical expansion of the elliptic twists, including on $\overline{\mathcal M}_{1,3}$. It does not check this identification geometrically.

All 284 entries agreed exactly over $\mathbb Q(x,y)$ without any relation reduction. Removing the primitive row from the packet calculation omits all $E+E$ products and changes 142 entries. Inserting another symmetry factor $1/2$ in slot 13 changes 62 entries. These are sensitivity checks. The Lean replay does not consume the diagnostic or its output.

~~~sh
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/gkm_hirzebruch_marked_columns.py
~~~

**Geometric inputs.** The generated `checked_of_wdvv` assumes that the virtual pushforward at $2E$ equals the fixed-locus expression of the submitted archive. At $E$ it uses the primitive localization through degree three. Regular base change, the stated stable-curve geometry, the ordinary WDVV, divisor, string, dilaton and rational-tail laws and the surface seeds give the labelled descendant at $r\ge4$. This reduction uses the submitted jet for the main term, the classical graph at zero and the primitive packet at $E$. Only the complete reduced integral is specialized. With the divisor hypotheses, `linear_checked_of_wdvv` applies at $r\ge3$. This follows because all terms of degree at least two vanish after multiplication by $\psi^3$ on a four-dimensional space. With the quadratic coefficients checked, `quadratic_checked_of_wdvv` reaches $r\ge2$ under the same geometric inputs. Multiplying by $\psi^2$ kills every term in degree three or higher. With the cubic comparison, `tested_cubic` identifies the two products for every $r>0$ because the untested degree-four component vanishes upon multiplication by $\psi$. The theorem `cubic_checked_of_wdvv` gives the ordinary labelled comparison for all four states at these powers. The final primary tail remains in the class calculation and is removed only after integration and specialization. No equality in codimension four is needed or established.

**A single submitted jet.** The [lower-row comparison](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedLower.lean) checks the moving norms, forward basis and loop orders one through three on the entire energy-one window. The certified inverse and flat-unit identities determine the inverse norms and translations through order four. The generated `lower_rows` proves those checks using a pinned reference reconstructed offline. The [class comparison](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoMarkedSubmitted.lean) `virtual_through_three` needs only the projections of the virtual localization formula through degree three. Its right-hand side is calculated from the submitted jet, while the geometric input uses the thirty fixed loci. The theorem `assembled_eq` keeps the actual geometric primary at the last tail order. All three graph tensors use the submitted jet. The attaching states come from the [separate two-point calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAllTails.lean) `HirzebruchTwoWindow.allCalibration`. The degree bound makes the truncated primary integral zero. The geometric primary is discarded only after ordinary specialization, using the separate dimension argument in the reduction. Thus `submitted_checked_of_wdvv` compares the full submitted integral with the labelled ordinary query for every positive power.

**Offline replay.** Run from a prepared checkout with the pinned Lean and mathlib dependencies. The replay creates both input modules in a fresh directory before it checks their joint theorem. The receipt covers 59 calibration declarations, 15 archive declarations, 192 factor identities, three graph-sum theorems, 52 primitive reference checks and 28 joint declarations. It records both input digests, the reference digest and the digest of each of the eight generated Lean modules. A failed proof or an unexpected axiom prevents publication. `degree_two`, `tested_quadratic` and `quadratic_checked_of_wdvv` certify the quadratic comparison alongside the earlier projections. The difference formulas remain available in both degrees.

~~~sh
lake --no-cache --no-ansi --wfail build AxiomaticGW.GKM.Interoperability AxiomaticGWTest.GKM.HirzebruchTwoWindow
out=$(mktemp -d)
python3 -BS -W error scripts/gkm_hirzebruch_marked_export.py --check
python3 -BS -W error scripts/gkm_hirzebruch_marked_replay.py \
  environments/gkm-hirzebruch-two-cubic.json environments/gkm-hirzebruch-two/marked.json \
  --calibration-sha256 c2766a9e157da07b29e2b71c0191b244ba591bd7cf1ff2750d07768efa5636a1 \
  --archive-sha256 27af1fd0bed2742fd5fbdb6a017b51101cecb7f871b9b29863be3f5fa302c634 \
  --output "$out/proofs" > "$out/receipt.json"
~~~

For a separate source refresh, run the exporter under the pinned Sage environment with `--producer /path/to/gkm_localization --check`. The path is the producer checkout containing the package. This step compares the bytes with the held archive.

### One elliptic marking at twice the exceptional curve

Use the [primary inventory](../../environments/gkm-hirzebruch-two/elliptic.json) and [energy-two calibration](../../environments/gkm-hirzebruch-two/X1.json) for the same X1 frame. The full curve is $(2,0)$. Substituting the ruling $(0,1)$ preserves energy and changes the problem.

**Result.** Let $a=(a_0,a_1,a_2,a_3)$ in the flat basis $(1,H,E_1,\mathrm{pt})$. Write the stabilized class as $A\mathbf1+B\psi$ on $\overline M_{1,1}$. The [packet](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAllComparison.lean) and the fixed-locus expression agree on both coefficients under the realization laws below. The equivariant integral is $B/24$. The last column takes rational coordinates $a_i$ and specializes the complete integral. Lean checks the ordinary evaluator on each basis vector.

| Original power | $A$ | $B$ | Ordinary integral |
| --- | --- | --- | --- |
| 0 | $0$ | $0$ | $0$ |
| 1 | $-a_2$ | $0$ | $0$ |
| 2 | $-a_0+(x+y)a_2/2$ | $-3a_2/2$ | $-a_2/16$ |
| 3 | $7(x+y)a_0/4+5xy\,a_2/2$ | $-7a_0/4+(x+y)a_2/4$ | $-7a_0/96$ |
| $n+4$ | Sum of both `highFundamental` terms | Sum of both `highCotangent` terms | $0$ |

For the [higher powers](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoHighFan.lean), use the arguments $(x-y,y,a_0+ya_2,a_0+xa_2,n)$ and then exchange $x$ and $y$. For example, the power-four unit integral is $17(x+y)/192$. Its limit is zero. The individual terms can have poles along $x=y$. Sum the orientations before taking the limit.

For example, insert $E_1$ with one cotangent. The primary times the ancestor cotangent vanishes. The order-one attaching operator at $2E$ is zero, but the splitting $(E,E)$ gives $-\mathbf{1}$. This coefficient is invisible to integration. Dropping the interior splitting would therefore pass a test of the totals.

**Offline replay.** Start in the project root with the pinned Lean dependencies available. Choose a new output directory. The [replay script](../../scripts/gkm_hirzebruch_elliptic_replay.py) checks the requested bytes and runs Lean locally. It requires neither Sage nor a producer checkout.

~~~sh
lake --no-cache --no-ansi --wfail build AxiomaticGW.GKM.Interoperability
python3 -B scripts/gkm_hirzebruch_elliptic_replay.py \
  environments/gkm-hirzebruch-two/X1.json environments/gkm-hirzebruch-two/elliptic.json \
  --calibration-sha256 ebd42cc91b3c0998f4bb7db661f1d38a09be8d00d57f74845ac4d17850b4526f \
  --archive-sha256 a9145a72e53bf28539b736541da6a9f916e06d7a1a8ffff3913efcb5157b7ba1 \
  --output /tmp/X1-elliptic-double
~~~

Read `receipt.json` for source hashes, theorem names, geometric inputs and checked dependencies. The proof has four modules.

1. `Hirzebruch.lean` checks the moving frame and the quadratic loop with its translation. It computes both [primary columns](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoElliptic.lean) on all four states. The convolution includes $(0,2E)$, $(E,E)$ and $(2E,0)$.
2. `Loci.lean` checks the 16 labelled incidences, the restrictions and all 90 ordered coefficients in the unit expansion. The [validator](../../scripts/gkm_hirzebruch_elliptic_validation.py) checks the individual native edge, vertex and source fields independently of the Lean calculations.
3. `OneDegrees.lean` checks [graph and deck multiplicities](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoOneSymmetry.lean), all 64 scalar entries and their four totals. The double covers have deck order two. The two centrally marked stars have interchangeable leaves. The two cycles have a parallel-edge symmetry.
4. `Elliptic.lean` proves uniqueness up to graph relabelling for every [connected support](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoSupport.lean) of this genus and degree. Use `graph_leading` for the first coefficient reconstructed from the [edge and vertex factors](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAmplitude.lean). `graph_terms` checks all [decorated coefficients](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoDecorations.lean) using the actual first Chern restriction, Euler class and cover degree. Use `term_degree` for each source monomial with its moving factor removed and `locus_degree` for each complete insertion-weighted row. The former multiplies the degree by 24. The latter gives the recorded scalar itself.

The archived power is zero. `raw_class` compares the packet with the [pushforward of all terms](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoOnePushforward.lean), while `submitted_primary` checks the integrated basis values. For every original power, `all_powers.raw_descendants` in the receipt points to the [source cotangent calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoOnePower.lean). It uses the old marked cotangent on stable components and the signed moving weight at an unstable tip. The `measured` section covers powers zero through three. Use `all_query` for the ordinary value at any power and basis column. Only complete sums are specialized.

**Geometric inputs.** The [flag reductions](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoFlags.lean) use `EllipticPairVolumes.Geometry`. The packet uses `PrimitiveNovikovWindow.EllipticRealization`. The normalized divisor equation used in the jet still needs geometric justification. For a supplied `FixedPointClassInput`, compare its genus-one primaries at $0,E,2E$ on the four restriction columns with the classical diagonal, the exceptional coefficient and the recorded localization class. Then choose one of the following comparisons.

- `all_import` tests the paired operators through the requested power at $E$ and $2E$.
- `recurrence_import` uses the two primary operators and the geometric anticanonical equations. The replay proves the equations on the packet. Establishing them on the supplied theory is a separate input.

**Stable maps.** Given the ordinary reconstruction hypotheses of [`one_marked_gw`](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketEllipticGW.lean), the last two conclusions of `all_query` identify the ordinary limit with the stable-map descendant. These include the surface and divisor identifications, WDVV and Getzler inputs, cotangent and gluing comparisons, line and exceptional seeds, and rational-tail law. In the generated namespace, with `ZE, ψE, UE, NE, JE, GE` the equivariant inputs and the other variables as in `one_marked_gw`, the proof is

~~~lean
have h := all_query ZE ψE UE NE JE GE n j
exact PrimitiveNovikovWindow.one_marked_gw (X := .hirzebruchOne)
  U P T laws H hpair Z F N J hWsource hboundary pW hpW hGsource GG
  hcycle pG hpG K hK hpsi hfund hrows hloop hzeroTerms honeTerms
  hline hEzero hH hE hWoutput hGoutput Tail ![2, 0] (by decide +kernel) j n h.2.1 h.2.2
~~~

**Recompute from the producer.** Use the checkout pinned by the state bundle. The following commands use temporary caches with online lookups disabled. For each positive power the [two-point check](../../scripts/check_gkm_hirzebruch_tails.py) tests the 14 rational placements and 16 fixed-basis entries. The [elliptic check](../../scripts/check_gkm_hirzebruch_first.py) compares all 64 contributions and four totals. These are independent scalar checks.

~~~sh
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/gkm_hirzebruch_elliptic_export.py \
  --producer "$GKM_CHECKOUT" --output environments/gkm-hirzebruch-two/elliptic.json --check
for n in 1 2 3 4 5 6 7; do
  conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/check_gkm_hirzebruch_tails.py \
    --producer "$GKM_CHECKOUT" --power "$n"
  conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/check_gkm_hirzebruch_first.py \
    --producer "$GKM_CHECKOUT" --archive environments/gkm-hirzebruch-two/elliptic.json --power "$n"
done
~~~

### Two elliptic markings at twice the exceptional curve

Use this case to test whether importing scalar localization results loses information about the CohFT. On the one-point blowup, set $E=E_1$ and take curve $(2,0)$ in the ordered $(E,F)$ coordinates. For flat states $a,b$ in the basis $(1,H,E_1,\mathrm{pt})$, the [packet comparison](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairComparison.lean) gives

$$
\Omega_{1,2,2E}(a,b)=a_{E_1}b_{E_1}\,1_{\overline M_{1,2}}.
$$

Here $\Omega$ denotes the coefficient of the calibrated packet under the geometric inputs below. Its integral is zero on all sixteen ordered basis pairs. Multiplication by the two cotangent classes detects the fundamental coefficient. The [two-tail calculation](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairRegression.lean) gives

$$
\left\langle\tau_1(E_1)\tau_1(E_1)\right\rangle_{1,2E}^{\mathrm{packet}}
=\frac{1}{24}+\frac{2}{24}+\frac{2}{24}+0=\frac{5}{24}.
$$

The four terms are the uncorrected ancestor, the corrections at each of the two labels, and the simultaneous correction. Dropping a label, its single-tail term or the fundamental coefficient changes the answer.

**Offline replay.** Run from the project root with its pinned Lean dependencies. Choose an unused output directory. The [replayer](../../scripts/gkm_hirzebruch_pair_replay.py) checks the archived inputs without Sage, network access or a local GKM checkout.

~~~sh
lake --no-cache --no-ansi --wfail build AxiomaticGW.GKM.Interoperability
python3 -B scripts/gkm_hirzebruch_pair_replay.py \
  environments/gkm-hirzebruch-two/X1.json \
  environments/gkm-hirzebruch-two/pair.json \
  --calibration-sha256 ebd42cc91b3c0998f4bb7db661f1d38a09be8d00d57f74845ac4d17850b4526f \
  --archive-sha256 7424d8e52ad116f93745eab14e2e82f56212551c69f40c4f995c6625ded73138 \
  --output /tmp/X1-elliptic-pair
~~~

The archive records primary powers $[0,0]$. The `all_powers` entries of `receipt.json` expose deductions at arbitrary ordered powers. The receipt includes digests for each generated file, explicit geometric inputs and the names of 81 audited declarations.

| Module | What to inspect |
| --- | --- |
| `Hirzebruch.lean` | Exact frame, quadratic loop, translation and [exceptional-ray contraction](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairContraction.lean). The coefficient at $2E$ retains the ordered $E+E$ splitting. |
| `PairLoci.lean` | The [40 labelled supports](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairSupport.lean), both insertion images, and all 288 [ordered terms](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairRaw.lean). There are 160 terms below top degree. |
| `PairDegrees.lean` | [Vertex and edge permutations with deck degrees](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairSymmetry.lean), the [scalar degree formula](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairNumbers.lean), all 640 per-locus matrix entries and their sums. The terms retain their order, including at both rational four-point slots. |
| `Pair.lean` | `graph_leading` and `graph_terms` recover the coefficients. `raw_class` compares the primary packet with the stabilized archive. `graph_tips` identifies the moving factors by row. `source_transfer`, `source_class`, `source_integrals` and `source_query` track both original powers through stabilization, the packet comparison, integration and ordinary specialization. `source_import` and `imported_query` treat a supplied CohFT. |

**How the comparison works.** [`graphConstant`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoAmplitude.lean) uses the exceptional wall of the fixed-point table, the outgoing tangent divided by the sheet number, the Euler class at each vertex, and the graph and deck orders. A double cover contributes deck order two. Two interchangeable leaves or parallel edges contribute graph order two. No extra half is applied to the ordered loop.

The `graph_terms` proof checks [all ordered coefficients](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoDecorations.lean) using the vertex images to count opposite flag powers. It checks that there is one list per vertex before combining the lists. The [termwise pushforward](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairPushforward.lean) retains the signed flag powers at the opposite rational center. It agrees with the [closed formulas](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairFan.lean) before integration. In the receipt, `term_degree` gives 24 times the integral of a single [source monomial](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairTermDegrees.lean) before the scalar coefficient. The 160 lower-degree terms have zero integral individually. Dropping them at the start would lose class information. `locus_degree` includes the moving coefficients and both restrictions and recovers the recorded entry itself.

**Original cotangents.** The [marked sum](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairPowerRows.lean) applies both powers to every archived monomial. At a rational end with exactly one flag and one mark, the [cotangent factor](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairTips.lean) is the negative of the outgoing tangent divided by the sheet number. For wall weight $w$ this gives $w/2$ on the double cover, $-w$ at the far end of the chain and $w$ at a marked leaf of the elliptic star. Stable markings retain their cotangents. Flag order follows the canonical archive. The native iterator can reverse equal-weight flags at a center.

For each marking, take the difference between increasing its source power and multiplying the stabilized class by its cotangent. At the [elliptic center](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairStarPower.lean), a collision with both forgotten flags contributes in addition to the two single-flag terms when the old power is zero or one. The [first differences on the axes](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairResidualSum.lean) attach a tail of class $2E$ or $E$. The mixed difference attaches one $E$ at each label. Iteration proves [`source_transfer`](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairSource.lean) before integration. In particular `raw_descendants` starts from the stabilized primary and `source_class` starts from the original marked monomials. They identify the same packet class.

The [class-level transfer](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairTransfer.lean) uses the two primary attaching operators and the anticanonical equations. [Ordinary specialization](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairResult.lean) needs only the six ordered powers of total degree at most two at each of [zero](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairZero.lean), [$E$](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairFirst.lean) and [$2E$](../../AxiomaticGW/GKM/Fixtures/HirzebruchTwoPairMoments.lean). This gives 288 ordinary ancestor comparisons across all basis pairs. The resulting theorem applies to any two original descendant powers. Pass the two conclusions of `all_query` to [`EllipticPairGW.specializes_invariant`](../../AxiomaticGW/GKM/Fixtures/EllipticPairGW.lean) under its ordinary reconstruction and seed hypotheses.

For the direct localization sum, use `source_query` instead of `all_query` in the generated namespace. The ordinary hypotheses and variable names below are those of `EllipticPairGW`. Here `GE, LE, ops, detect, HE, hLE` are the equivariant realization, volume and Hodge inputs.

~~~lean
  obtain ⟨_, hf, hc⟩ := source_query GE LE ops detect HE hLE a b j l
  exact EllipticPairGW.specializes_invariant U P T laws H hpair Z F N J hWsource hboundary
    pW hpW hGsource GG hcycle pG hpG K hK hpsi hfund hrows hloop hzeroTerms honeTerms
    hline hEzero hH hE hWoutput hGoutput Tail hf hc
~~~

**Check a specific claim.** Append the following options to the replay command with a fresh output directory. This example requests $\langle\tau_1(E_1)\tau_1(E_1)\rangle_{1,2E}=5/24$. Create `query.json` with the exact bytes shown so that its digest matches.

~~~sh
printf '%s' '{"target":"X1","class":[2,0],"genus":1,"schema_version":1,"insertions":[["E1",1],["E1",1]]}' > query.json
~~~

~~~sh
--query query.json --claim 5/24 \
  --query-sha256 82ad4aa923690f2d32d28f6a47d4c23d4310dfe2b2ac62a520391ef0e99101ce
~~~

`--query` and `--claim` go together. The optional digest pins the exact bytes and the order of the two labels. Use `--claim=-1/16` for a negative fraction. The `requested` field records the versioned query, its hash, the reduced rational value and three additional declarations. `ordinary` checks the literal query by kernel reduction. `source` and `imported` specialize the integrated marked class and the supplied CohFT reduction to that same rational number. The command writes its receipt only after Lean accepts all four stages. The top-level `powers` still describes the primary archive.

**Scope of the proof.** `source_transfer` uses the elliptic sewing and volume identities and a Hodge polynomial with $\lambda_1=\psi_1$ on $\overline M_{1,1}$. Comparing with the calibrated packet also uses top operations and detection by integration in degree two. For a separate `FixedPointClassInput`, `source_import` and `imported_query` require agreement on the primary restriction columns at $0,E,2E$, both primary attaching operators and the anticanonical equations. The Python validator checks the native fields and provenance. Virtual localization and applicability to the surface remain geometric inputs.

**Optional live cross-check.** Set `GKM_CHECKOUT` to the pinned producer checkout. The [exporter](../../scripts/gkm_hirzebruch_pair_export.py) uses admcycles for the stable vertex degrees. The [descendant check](../../scripts/check_gkm_hirzebruch_pair.py) compares each sum over all forty loci with the producer's integration routine and the expected rational function. The eight probes include distinct label orders and a nonconstant value $-(x+y)/6$ at the ordered powers $(2,1)$ on two exceptional states. Add `--all-loci` to compare the two unit insertions separately at each support for the 25 ordered pairs in $\{0,1,2,3,4\}^2$ and for $(7,5),(6,0),(0,6)$. These 1,120 checks use exact scalar integration. They supply no geometric class assumptions.

~~~sh
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/gkm_hirzebruch_pair_export.py \
  --producer "$GKM_CHECKOUT" --output environments/gkm-hirzebruch-two/pair.json --check
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/check_gkm_hirzebruch_pair.py \
  --producer "$GKM_CHECKOUT" --archive environments/gkm-hirzebruch-two/pair.json
~~~

### Exporting a specified positive-degree fixed locus before integration

A connected fixed locus with stable rational contracted vertices can be exported using the pinned `gkm_localization` checkout. The input identifies each contracted vertex by fixed point and ordered marking labels, each covering edge by endpoints and positive degree, and the requested full curve vector. The source curve may have positive genus from cycles in this graph. The archives use the same indexing on all three surfaces. [Two-wall chain with a double cover](../../environments/gkm-stable-rational-loci/chain-request.json) · [Genus-one parallel-edge locus](../../environments/gkm-stable-rational-loci/parallel-request.json) · [Double ruling cover with non-unit surface states](../../environments/gkm-stable-rational-loci/ruling-request.json)

```bash
conda run -n axiomatic-gw-sage python -B scripts/gkm_stable_locus_class.py \
  environments/gkm-stable-rational-loci/chain-request.json \
  --producer /Users/jma/Documents/gitlab/gkm_localisation \
  --output environments/gkm-stable-rational-loci/chain.json --check
```

The `--check` invocation regenerates the report and compares its parsed contents to the archive. The live regressions also check byte-for-byte reproducibility. The report contains the exact signed two-character coefficients of each retained cotangent monomial and its labelled incidence graph. Deck transformations and permutations of identical edges enter the stable-map automorphism denominator. For the archived chain the denominator two comes from its double cover; for the parallel edges it comes from their interchange. The exporter also checks the top-degree product integral against the producer. Through `stabilized_terms`, admcycles can push each labelled term onto the moduli of stable curves, including terms below the integration degree. The result describes the requested locus. A full virtual GW class additionally needs the other contributing loci and the geometric comparison with virtual localization and stabilization. [Producer adapter](../../scripts/gkm_stable_locus_class.py) · [Live regression](../../scripts/test_gkm_stable_locus_class.py)

To check an archived report and recover a Lean class, use an independently held request. This replay reads files from the checkout and runs Lean without loading Sage or contacting the producer.

```bash
python3 -B scripts/gkm_stable_locus_replay.py \
  environments/gkm-stable-rational-loci/parallel-request.json \
  environments/gkm-stable-rational-loci/parallel.json --lean-output /tmp/ParallelLocus.lean
lake env lean -DwarningAsError=true /tmp/ParallelLocus.lean
```

The certificate checks the stabilized labelled graph, full curve, vertex genera, external and internal cotangent powers, automorphism order and complete finite support of the psi expansions. It derives the moving-edge factors from the signed tangent and transverse normal of each covered toric wall. It checks the Euler powers at the vertices, the restrictions of the ordered surface states, each exact coefficient over `Frac(ℚ[x,y])`, and the top product integral. The declaration `rawClass` is the coefficient-weighted sum on graph isomorphism classes. `realize_rawClass` evaluates it in any supplied `StrataRealization`. For the double ruling cover the exceptional, hyperplane and point states have nontrivial restrictions. Moving the exceptional insertion to a fixed point where its restriction vanishes changes the locus class. [Certificate generator](../../scripts/gkm_stable_locus_replay.py) · [Labelled graph construction](../../scripts/gkm_stable_locus_strata.py) · [Three-surface replay record](../../environments/gkm-stable-locus-validation.json)

The semisimple action exposes its graph coefficients in this same module. For a retained curve `β` and ordered surface insertions `a`, use `frame.rawSurfaceClass c β hb g a`. Evaluation recovers the `surfaceClass` used by the existing GW interface. For equality in cohomology, a certificate may give exact character-field multiples of checked rational tautological relations whose sum is the difference between this expression and the sum of the specified localization classes. `surfaceClass_eq_localization_of_relations` then proves the equality in the chosen realization. The relation identity and geometric validity of its rows are inputs to this comparison. [Comparison with the semisimple action](../../AxiomaticGW/GKM/SurfacePacketLocalizationComparison.lean)

The inventory command starts from a query and enumerates all fixed loci returned by the pinned producer. It records marking restrictions that vanish, excess cotangent degree on stable rational components, supported classes and unsupported vertices. For the genus-zero strict-transform line on the two-point blowup with ordered states `E1,E1,E2,E2`, 15 of 16 native marking distributions vanish before integration. The surviving class is the boundary `12|34` with weight one. [Inventory workflow, scope and commands](GKMFixedLocusInventory.md) · [Strict-line inventory](../../environments/gkm-locus-inventory/strict-line/inventory.json)

For rational sources with bivalent vertices or marked and unmarked ends, use the [rational inventory workflow](GKMFixedLocusInventory.md#rational-loci-with-unstable-ends). It traces the original covers, pushes away auxiliary markings and checks single-cover support against the Lean wall table. Four primary triples compare the resulting classes with the moving semisimple action. The first energy window also has a [three-point descendant comparison](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketThreePoint.lean) with independently chosen powers zero or one and explicit rational-tail geometry.

For genus one with one original marking and a generator class, the [elliptic cover workflow](GKMFixedLocusInventory.md#one-marked-elliptic-covers) checks every Hodge and smoothing term, then compares the stabilized class with the semisimple construction at any cotangent power. Integration loses its fundamental coefficient, so the replay checks that trace separately. Use `--require-comparison` and read [`comparison_scope`](GKMFixedLocusInventory.md#reading-the-comparison-scope) to distinguish a full bounded packet from the primitive graph or the two raised tails on the X1 ruling. The ordinary limit applies to the complete integral. For the X1 ruling with the complete energy-two calibration use [the combined replay](#energy-two-on-the-one-point-blowup).

For two ordered markings on a genus-one generator, use the [pair workflow](GKMFixedLocusInventory.md#two-marked-elliptic-covers). It retains stable rational tails and both split placements, and pushes away the elliptic flag when the opposite end is empty. Replay separates the stabilized class, descendant–ancestor correction, integral, ordinary limit and conditional stable-map interpretation. For generic packets, `packet_inventory` takes a jet through at least order two and the indicated class comparisons. The [quadratic replay](#quadratic-calibration-and-two-ordered-elliptic-insertions) derives the needed integrated comparisons from the geometric operations in the first positive window. The native integral supplies an independent check of the total.

### Class-valued unit and sewing

To use a packet before integration, import [Interoperability](../../AxiomaticGW/GKM/Interoperability.lean) and apply `frame.flatTensor J β hb g Z`. Here `frame` and `J` certify the basis and jet, `hb` verifies the energy bound for the full effective class, and `Z` realizes the strata. Each input starts as a constant state in the submitted basis. The basis change can move with the curve class. [`flatTensor_ancestor`](../../AxiomaticGW/GKM/SurfaceFlatHandleTensor.lean) recovers the ancestor tensor by multiplication with the specified cotangent monomial and integration.

Use [`accepted.flatPairing`](../../AxiomaticGW/GKM/SurfaceFlatPairing.lean) for a checked state frame. Its Gram matrix and inverse are exactly the two imported tables. Given a [fixed-point class family](../../AxiomaticGW/GKM/CurveClassAdapter.lean), its transported pairing agrees with this pairing. When the surface metric is constant the [inverse is constant](../../AxiomaticGW/GKM/SurfaceFlatMetric.lean) in the finite quotient. Thus both [basis contractions](../../AxiomaticGW/GKM/SurfaceBasisContraction.lean) implement the node conventions of [`CurveClassCohFT`](../../AxiomaticGW/CohFT/CurveClass.lean).

For [unit and relabelling](../../AxiomaticGW/GKM/SurfaceFlatUnit.lean), `flatTensor_normalization_zero` and `flatTensor_normalization_nonzero` use the constant lifts of the accepted pairing and unit, and the normalized rational fundamental class. They give the exact three-point rules on arbitrary states. Relabelling requires compatible stratum realizations. Under the first-order unit realization laws, insertion of the flat unit is the forgetful pullback at order one. For a higher jet this result covers an enlarged moduli space of dimension at most one.

* A [handle](../../AxiomaticGW/GKM/SurfaceFlatHandle.lean) uses `selfContractTarget` at the original curve class. The geometric pullback agrees at order one for every stable elliptic arity under the handle realization laws. Higher orders give the untested equality for at most two old markings. For more markings the theorem requires a test within one degree of the top of the normalization.
* A [separating cut](../../AxiomaticGW/GKM/SurfaceFlatFourPoint.lean) uses `pairContractTarget` summed over all ordered effective splittings. The [convolution](../../AxiomaticGW/GKM/SurfaceFlatSeparating.lean) holds at every order for any two component graph sums. To identify it with geometric pullback on the four-point rational boundary, it suffices to realize the fundamental classes as one. The [dimension-two theorem](../../AxiomaticGW/GKM/SurfaceFlatSmallSplits.lean) handles every stable separating boundary of ambient dimension at most two for a certified jet of order at least one.

For any version-two surface calibration of loop order at least two, use `surfaceWindow G H K` to obtain the [six coefficientwise laws](../../AxiomaticGW/GKM/CurveClassWindow.lean). The [proof](../../AxiomaticGW/GKM/Fixtures/SurfacePacketWindow.lean) recovers the metric from the degree-zero restriction matrix and Euler factors. It restricts the jet to order two and proves equality with the submitted `frameCertified.flatTensor certified` through that dimension. The bound applies to the ambient moduli space, including the new marking for unit insertion. Every class in the submitted energy bound is retained. In particular the [cubic translation](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticContractionFactors.lean) uses the full curve convolution. The first positive window also retains `native_window` for comparison with the native construction.

* `G` supplies [compatible realizations for separating cuts](../../AxiomaticGW/GKM/SurfaceSmallSplitGeometry.lean). The same stratum maps are used throughout.
* `H` supplies [unit geometry](../../AxiomaticGW/GKM/Fixtures/PrimitiveUnitGeometry.lean). This includes first-order realization laws in genera zero and one, rational and elliptic intersection operations, and injectivity of integration on degree two of both top spaces. The two calculations may use separate integration and pushforward data on the same cohomology theory.
* `K` supplies the [handle realizations](../../AxiomaticGW/GKM/Fixtures/SurfaceQuadraticWindow.lean) for one and two old marks and the corresponding ordered normalizations.

Apply `(surfaceWindow G H K).unit_insert g S s b hb hd a` to insert the unit into an arbitrary family of states `a`. Before insertion the possible stable arities are $(0,3)$, $(0,4)$ and $(1,1)$. At dimension two the [difference from forgetful pullback](../../AxiomaticGW/GKM/SurfaceQuadraticUnit.lean) lies in degree two. A top integral therefore suffices under the detection hypotheses. The [rational proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveFivePointCancellation.lean) and [elliptic proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticUnitIntegral.lean) cancel the graph weights in the quotient before extracting the requested full curve coefficient.

For a separate intersection check, run `conda run -n axiomatic-gw-sage python -B scripts/check_gkm_quadratic_unit.py`. The [offline calculation](../../scripts/check_gkm_quadratic_unit.py) compares 127 raw volumes on the five-point rational space and 19 on the two-point elliptic space. They include 40 and four vanishing decorations respectively. Graph automorphism factors belong to the graph coefficients and are excluded from the raw volumes. The Lean proofs derive the volumes from the geometric hypotheses independently of this check. The calculation also checks the limitation of the cotangent tests on the two-point elliptic space. The rational tail pairs to zero with both old cotangents and has self-intersection $-1/24$.

`CurveClassWindow.restrict` specializes any [full curve-class CohFT](../../AxiomaticGW/CohFT/CurveClass.lean) to a window. The [agreement theorem](../../AxiomaticGW/GKM/CurveClassWindowCongr.lean) transfers the laws between tensors equal in that range. To use `CurveClassWindow.ofWindows`, supply a single family satisfying the laws at **every** energy and dimension bound. A finite certificate gives no extension by zero.

The [quadratic replay](#quadratic-calibration-and-two-ordered-elliptic-insertions) generates the following theorems in the imported packet namespace. Each concerns the submitted coefficients before integration. The label sets omit the two node flags, which are added as `none` on the components.

| Theorem | Scope | Required geometry |
| --- | --- | --- |
| `native_flat_tensor` | Equality with the [native tensor](../../AxiomaticGW/GKM/Fixtures/PrimitiveFlatSewing.lean) through dimension two | A realization preserving degree |
| `native_window` | All six laws in the first positive energy window through dimension two | `G`, `H` and `K` above |
| `native_unit_normalization` | Three-point tensor with the unit at any retained curve | Normalized three-point fundamental stratum |
| `native_unit_le_two` | [Forgetful pullback with the requested unit](../../AxiomaticGW/GKM/Fixtures/PrimitiveFlatUnit.lean) | `G` and `H` above |
| `native_separating` | Four rational marks split into two pairs | Normalized fundamental strata |
| `native_five_point` | Three old marks on a rational component and two on its tail | [Five-point operations](../../AxiomaticGW/GKM/GiventalFivePointGeometryData.lean) |
| `native_elliptic_tail` | No old marks on the elliptic component and two on its rational tail | [Elliptic operations](../../AxiomaticGW/GKM/GiventalEllipticTailGeometryData.lean) and the two-marked realization |
| `native_separating_le_two` | All stable separating splittings through dimension two in either order | [Compatible family of realizations](../../AxiomaticGW/GKM/SurfaceSmallSplitGeometry.lean) |
| `native_handle` | One or two old elliptic marks, with the same curve on the normalization | [Handle divisors](../../AxiomaticGW/GKM/SurfacePacketEllipticDivisors.lean) and ordered cut geometry |

To apply `native_separating_le_two b hb G s t hd`, supply the full curve `b`, proof `hb` of membership in the energy window, the realization data `G`, stability of both components `s` and `t`, and the ambient dimension bound `hd`. The [classification](../../AxiomaticGW/GKM/GiventalSmallSplits.lean) gives five ordered cases. The [proof](../../AxiomaticGW/GKM/SurfaceSmallSplits.lean) transports the three calculations by independent relabelling and exchange of factors. A [regression](../../AxiomaticGWTest/GKM/PrimitiveFlatSewing.lean) takes the rational component first with labels `Bool` and `Empty`.

On the [five-point curve](../../AxiomaticGW/GKM/GiventalFivePointGeometry.lean), six crossing divisors vanish, three nested divisors restrict with multiplicity one, and the chosen tail restricts to the negative node cotangent. On the [elliptic curve](../../AxiomaticGW/GKM/GiventalEllipticTailGeometry.lean) the loop keeps its original automorphism factor of one half in the graph coefficient. In both cases, the component dimensions kill all ambient terms of codimension above one after pullback.

Run `conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/check_gkm_rational_tail_pullback.py` for an independent [admcycles check](../../scripts/check_gkm_rational_tail_pullback.py). It compares all 17 rational and six elliptic terms through divisor degree before tautological reduction, with the old labels permuted. The self-intersections integrate to $-1$ and $-1/24$ respectively. The ordered elliptic loop integrates to $1$ before the graph coefficient supplies its factor of $1/2$.

The certificates are conditional on these geometric operations. The finite packet still needs higher coefficients, general unit and sewing proofs, and identification with the intended geometric theory to give a full curve-class CohFT.

For a packet certified through loop order at least one, `GiventalFourPointUnit.flat_unit` forgets the unit at label zero of $\overline{\mathcal M}_{0,4}$. It equates the complete four-point class in a retained curve class with the relabelled pullback of the three-point class. Supply fundamental strata realized as one. Use `GiventalFourPointUnit.divisors` to obtain the common realization of the eight divisors from marked cotangent classes, forgetful pushforward and base change, and the three labelled WDVV gluings. The enumerator proves there are exactly nine formal strata. The translated vertex cancels the cotangent term of the new unit, and each old cotangent term cancels the boundary on which its marking meets the unit. [Four-point geometry and flat unit](../../AxiomaticGW/GKM/GiventalFourPointUnit.lean) · [Nine-stratum enumeration](../../AxiomaticGW/GKM/GiventalFourPointFrame.lean) · [Coefficient cancellation](../../AxiomaticGW/GKM/GiventalFourPointCoefficients.lean)

For the ordered separating boundary of $\overline{\mathcal M}_{0,4}$ and the ordered irreducible boundary of $\overline{\mathcal M}_{1,1}$, the pullback lands on zero-dimensional moduli spaces. Gradedness kills every positive-codimension contribution there. With normalized fundamental strata, the separating result contracts two full three-point graph classes in the cohomological tensor product. The elliptic result contracts the two flags on one full three-point graph class. Both use the moving inverse metric once. Use `fourPoint_classes` and `onePointElliptic_classes` over the bounded Novikov ring, or `fourPoint` and `onePointElliptic` to extract a particular curve coefficient after multiplication. [Dimension-one sewing](../../AxiomaticGW/GKM/GiventalDimensionOneSewing.lean)

```lean
import AxiomaticGW.GKM.GiventalFourPointUnit
import AxiomaticGW.GKM.GiventalDimensionOneSewing

open AxiomaticGW.GKM
#check GiventalFourPointUnit.divisors
#check GiventalFourPointUnit.flat_unit
#check GiventalDimensionOneSewing.fourPoint_classes
#check GiventalDimensionOneSewing.onePointElliptic
```

For the native packets of all three surfaces, the following specialization accepts the original surface basis. Supply the listed geometric realization proofs and three surface states to get the entire forgetful pullback identity. The states may themselves carry curve coefficients. Use `surface_fourPoint_unit_relabel` to choose a different label for the unit. With a second unit, `surface_fourPoint_pairing` gives the coefficient of the original metric paired with the two remaining states. [Surface packet unit](../../AxiomaticGW/GKM/SurfacePacketUnit.lean)

```lean
import AxiomaticGW.GKM.Interoperability

open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients
variable (X : SurfaceTarget) (β : X.Curve)
    (hβ : β ∈ X.effective.bounded (PrimitiveNovikovWindow.bound X))
    (C : StableCurveCohomology Coefficient)

#check (PrimitiveNovikovWindow.frame X).surface_fourPoint_unit_of_geometry
  (C := C) (PrimitiveNovikovWindow.certified X) β hβ (Nat.le_refl 1)
```

At every supported Taylor order the translation is the coefficient of $z(1-R^{-1}\mathbf{1})$ in the bounded Novikov ring. For an old marking of positive cotangent power $p+1$, the forgetful pullback gives the upstairs cotangent term and the three-point collision tail with branch power $p$. Its calibration coefficient includes the full moving metric. [Translation](../../AxiomaticGW/GKM/GiventalUnitTranslation.lean) · [Cotangent pullback](../../AxiomaticGW/GKM/GiventalUnitBoundary.lean)

In arbitrary stable genus and arity, every formal codimension-one stratum is a $\kappa_1$ corolla, a marked $\psi$ corolla, an undecorated loop, or an undecorated separating node. The separating stratum is determined by the unordered pair of genera and labelled marking subsets. `GiventalDivisorStrata.graphClass_one` expresses the order-one graph sum using the fundamental stratum and the resulting divisor set. [Formal divisor classification](../../AxiomaticGW/GKM/GiventalDivisorStrata.lean)

For a distinguished common edge, the mixed cut-leg contraction equals the moving inverse-metric term plus the edge contribution multiplied by $-(\psi_++\psi_-)$. The identity holds through every supplied order, and the geometric specialization uses an order covering the normalization's dimension. The calculation retains the weight of the rest of the decorated graph before taking the chosen curve coefficient. Orbit sums use the stabilizer of the decorated edge or of its ordered flag. The edge stabilizer has twice the flag-stabilizer order exactly when an automorphism preserves the decorations and exchanges the branches. [Mixed excess identity](../../AxiomaticGW/GKM/GiventalNodeExcess.lean) · [Cutting a decorated graph](../../AxiomaticGW/GKM/GiventalGraphNode.lean) · [Orbit factors](../../AxiomaticGW/GKM/GiventalNodeOrbits.lean)

The edge may be specified by its number in the original imported graph. Use `GiventalGraphNode.nonseparating_at` if deleting it leaves a connected graph and `GiventalGraphNode.separating_at` otherwise. Both constructions recover the original markings, decorations and genus data on regluing. For a translated vertex with any list of forgotten powers, `GiventalTranslatedCorolla.handle` and `separating` move the actual iterated forgetful pushforward across the respective boundary pushforward. On a separating boundary each κ factor contributes on either component. [Nonseparating normalization](../../AxiomaticGW/Tautological/NonseparatingCut.lean) · [Separating factorization](../../AxiomaticGW/GKM/GiventalSeparatingCut.lean) · [Translated vertex restriction](../../AxiomaticGW/GKM/GiventalTranslatedCorolla.lean)

For a fixed oriented edge the automorphism order is exactly that of its connected normalization, or the product of the two component orders when the cut separates. The filtered orbit sums prove these multiplicities for any weight invariant under automorphisms, including graphs with repeated edges or with no original markings. [Connected cut](../../AxiomaticGW/GKM/GiventalCutStabilizer.lean) · [Separating cut](../../AxiomaticGW/GKM/GiventalSeparatingStabilizer.lean)

For an order-one jet the **whole flat-unit identity** now holds at every stable genus and arity, for each retained full curve coefficient in the submitted surface basis. Use `frameCertified.surface_first_order_unit` with the model's `FirstOrderUnitRealization`. This structure records the primitive gluing and forgetful laws, the images of the smooth generators and the compatibility of the bare one-edge strata. The sum over stable placements counts a symmetric unmarked bridge once. For any higher-order jet, `frameCertified.surface_unit_mul_divisor` gives the same comparison after a homogeneous test that leaves at most one degree on the space with the added marking. [Surface-unit API](../../AxiomaticGW/GKM/SurfacePacketDivisorUnit.lean) · [Realization hypotheses](../../AxiomaticGW/GKM/GiventalFirstOrderFlatUnit.lean)

### Unmarked genus-two sewing

For an order-three or higher version-two packet, `gkm_novikov_action.py replay` produces three additional theorems. The [tangent replay](#carry-a-native-tangent-jet-into-the-novikov-adapter) exports the same names. Run its four commands with `--order 3` throughout to test the zero curve. Use `X0`, `X1` or `X2` for the plane or the blowups at one or two points.

| Receipt key | Lean declaration | What the declaration checks |
| --- | --- | --- |
| `cubic_inputs` | `cubicInputs r` | The submitted $R_3$ and $T_4$ at the full curve class in row $r$ equal the independently held tables. |
| `surface_genus_two` | `surfaceGenusTwo β hb Z` | Restricting a longer jet to order three leaves the unmarked genus-two tensor unchanged at curve $β$. |
| `genus_two_sewing` | `surfaceGenusTwoSewing G H J` | Both ordered gluing laws hold for the submitted tensor in the accepted surface pairing. |

For the last theorem, reuse `G` and `H` from the dimension-two window. Supply [`J : PrimitiveNovikovWindow.GenusTwoGeometry G`](../../AxiomaticGW/GKM/Fixtures/SurfaceGenusTwoGeometry.lean) for the same realization. In the generated namespace the following expressions produce equalities of multilinear maps.

```lean
#check (surfaceGenusTwoSewing G H J).nonseparating β hb
#check (surfaceGenusTwoSewing G H J).separating β hb
```

The [handle proof](../../AxiomaticGW/GKM/GiventalGenusTwoHandleSewing.lean) contracts the two flags on $\overline M_{1,2}$ at fixed curve class. The [separating proof](../../AxiomaticGW/GKM/GiventalGenusTwoBridgeSewing.lean) contracts the two copies of $\overline M_{1,1}$ over every ordered effective splitting. Both multiply by the inverse metric before extracting the curve coefficient. The normalizations have dimension two, so [the boundary theorem](../../AxiomaticGW/GKM/Fixtures/SurfaceGenusTwoPacket.lean) already applies to jets of order at least two. Recovering the full ambient tensor requires one additional order. A change in its top degree is invisible to these pullbacks.

The [relation certificate](../../AxiomaticGW/GKM/GiventalGenusTwoRelations.lean) reduces eight raw codimension-two columns to $\kappa_2$ and $\kappa_1^2$. Their ordered handle integrals are $1/24$ and $3/24$. On the separating product the two restrictions are zero and $2\psi\otimes\psi$. The symmetry factors enter in the graph coefficients. Lean checks membership in the span of the seven archived admcycles rows. Their geometric vanishing, the Picard and Hodge identifications, pushforward compatibilities, realizations and pairing detection remain explicit inputs. The two boundary laws alone do not imply the full dimension-three window.

The pinned producer supplies signed tangent weights. At curve zero the adapter uses the Bernoulli loop determined by those weights. The [jet lift](../../AxiomaticGW/GKM/GiventalNovikovClassicalLift.lean) and [frame lift](../../AxiomaticGW/GKM/Fixtures/SurfaceClassicalFrame.lean) use the unique zero-curve splitting. For a positive energy bound, supply a separate calibration on **every** retained curve. An algebraically accepted packet still needs a geometric comparison with the stable-map theory before it can identify a GW invariant.

### The unmarked tangent class at curve zero

At order three or higher, the [tangent replay](#carry-a-native-tangent-jet-into-the-novikov-adapter) also returns `tangent_genusTwoHodge`. Its proof compares the submitted flat tensor at the **zero curve** with the Hodge theory of the same signed tangent weights, expressed in the supplied surface basis. The equality holds in cohomology on $\overline M_{2,0}$ before integration. In the generated namespace use `tangent_genusTwoHodge B a`, where `B` supplies [the geometric inputs](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoComparison.lean) and `a` is the empty family of insertions.

The [formal frame](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoColumns.lean) has 24 cubic columns. The first 17 follow the admcycles monomial order. The other seven have excess degree on one component. Their integrals vanish by the gluing laws, and top degree detection gives their vanishing as classes. The three smooth raw volumes are
$$
\int \kappa_3 = \frac{5}{5760},\qquad
\int \kappa_1\kappa_2 = \frac{24}{5760},\qquad
\int \kappa_1^3 = \frac{86}{5760}.
$$
Lean [derives these numbers](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoRelations.lean) from nodal integrals and rows 0, 2 and 5 of the monomial FZ matrix. Each graph receives its decorated symmetry divisor once, in its coefficient. Write $e_i$ for the tangent Euler class and $b_i,c_i$ for the linear and cubic coefficients of the Bernoulli logarithm. The contribution at $i$ is
$$
e_i\left(1+12 b_i\lambda_1+72 b_i^2\lambda_1^2+
(576 b_i^3+120 c_i)\lambda_1\lambda_2\right).
$$
The [Hodge calculation](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoHodge.lean) derives $\int\lambda_1\lambda_2=1/5760$ from the ordered boundaries. The class comparison requires the stated realization and gluing laws, geometric vanishing of the submitted relations, the Picard and Hodge identifications, $\lambda_1^2=2\lambda_2$, and detection by integration in degree three. The [graph integral](../../AxiomaticGW/GKM/Fixtures/UnmarkedGenusTwoCubic.lean) needs neither of the last two assumptions.

To reproduce the search locally after building Lean, run the following commands from the research checkout.

```sh
out=$(mktemp -d)
conda run --no-capture-output -n axiomatic-gw-sage python -B scripts/check_gkm_unmarked_genus_two.py --emit-lean "$out/Frame.lean"
lake env lean -DwarningAsError=true "$out/Frame.lean"
```

The first command after directory creation uses the pinned Sage and admcycles versions with online lookup disabled. The emitted Lean checks bind vertex and flag decorations, ordered endpoints, symmetry orders, masses and row coordinates to the formal frame. The numerical search checks all 34 rows on the integral vector. Their geometric vanishing remains an explicit hypothesis for the three selected rows. Once the tangent replay has been generated, Lean can check it without Sage, the producer or a network connection.

### The two-marked elliptic boundary

The ordered map $\xi:\overline{\mathcal M}_{0,4}\to\overline{\mathcal M}_{1,2}$ identifies the first two labels of the four-point source in Lean. The other two carry the submitted surface states. For a retained curve class $\beta$, the packet certificate identifies $\xi^*\Omega_{1,2,\beta}$ with the four-point graph class contracted against the moving inverse metric. The curve coefficient is taken after multiplying that metric by the four-point coefficient, so every ordered Novikov splitting contributes. Loop order one suffices because the source has dimension one. The model supplies the ordinary stable-curve cotangent, forgetful and gluing laws listed in `GiventalEllipticTwoGeometricSewing.Geometry`. [Full surface theorem](../../AxiomaticGW/GKM/GiventalEllipticTwoGeometricSewing.lean) · [Boundary precision](../../AxiomaticGW/GKM/GiventalBoundaryPrecision.lean)

| Elliptic stratum | Restriction to the four-point rational curve |
|---|---|
| Fundamental | $1$ |
| $\kappa_1$, either original $\psi$ | $\kappa_1$ |
| Rational tail carrying both original labels | $\kappa_1$ |
| Raw irreducible divisor | $0$ |

These six strata exhaust degrees zero and one. In the four-point contraction, the channel that keeps both branches together recovers the elliptic rational tail. Each of the other two channels cancels one new branch cotangent. [Geometric restrictions](../../AxiomaticGW/GKM/GiventalEllipticTwoGeometry.lean) · [Coefficient calculation](../../AxiomaticGW/GKM/GiventalEllipticTwoCoefficients.lean)

To reproduce the independent calculation, run `conda run -n axiomatic-gw-sage python -B scripts/check_gkm_elliptic_two_pullback.py`. Admcycles uses one-based original labels 1 and 2 and branch labels 3 and 4. Before imposing four-point relations the raw loop gives $-2\psi_3-2\psi_4+2\delta_{13|24}+2\delta_{14|23}$. Its codimension-one quotient coordinate is zero. On the elliptic target, its raw class is $24\lambda_1$, with graph automorphism order two. [Offline Sage calculation](../../scripts/check_gkm_elliptic_two_pullback.py)

For any nonempty finite set of old elliptic labels, the raw loop self-pullback has normal term $-2(\psi_++\psi_-)$ and one transverse term of coefficient two for each proper nonempty subset of the old labels. The $+$ branch goes on the side carrying that subset and the $-$ branch goes on the other side. Regluing gives a graph with two parallel edges. Both the enumeration and the coefficients are checked with the branch order fixed. [All-arity loop proof](../../AxiomaticGW/GKM/GiventalEllipticSelfPullback.lean)

A rational-tail divisor pulls back across a nonseparating boundary with multiplicity one. On a separating boundary the same transverse formula holds if the tail lies on one component and its complement there stays stable. Pullback across its own divisor gives $-(\psi_++\psi_-)$, in either component order, with the original graph coefficient. [Nonseparating restriction](../../AxiomaticGW/GKM/GiventalRationalTailRestriction.lean) · [Separating restriction](../../AxiomaticGW/GKM/GiventalSeparatingRationalTail.lean) · [Self-intersection](../../AxiomaticGW/GKM/GiventalRationalTailNormal.lean)

### Translations at a single stable vertex

To evaluate the translation at a vertex, keep the old marked cotangent powers and sum the iterated forgetful pushforwards with weight $1/m!$ for $m$ new markings. On a separating boundary each new marking goes to one of the two components. The sum counts repeated exponents with their multiplicity and gives weight $1/(i!j!)$ for $i+j=m$. Across a nonseparating boundary all the new markings stay on the connected normalization. Each resulting vertex only needs the number of forgotten markings and their individual exponents through its own dimension, with translation coefficients $T_{j+2}$ for $0\le j<\dim$. [Factorials](../../AxiomaticGW/GKM/GiventalTranslationFactorial.lean) · [Geometric dimension bounds and sewing](../../AxiomaticGW/GKM/GiventalTranslatedVertexPrecision.lean)

To relate that geometric vertex to a submitted packet, use `GiventalTranslatedVertexEvaluation.packet_coefficient` to extract a supported $\kappa$ monomial, and `packet_evaluation` to evaluate the same polynomial in curve cohomology. These retain the packet’s moving metric and the full inverse-metric genus power. The marked cotangent monomial is multiplied separately. [Packet evaluation](../../AxiomaticGW/GKM/GiventalTranslatedVertexEvaluation.lean)

The sewing identities hold against every class pushed from the normalization. The corresponding pullback equalities assume that the cup-product pairing on that normalization separates classes. General sewing still requires the geometric pullback of arbitrary decorated multi-vertex strata over their common refinements. The graph contractions and their orbit multiplicities are already available. Identifying the resulting classes with stabilized equivariant GW classes of a target is a separate geometric input. [Common refinements](../../AxiomaticGW/GKM/GiventalBoundaryType.lean) · [Comparison with target classes](../../AxiomaticGW/GKM/Interoperability.lean)

### Restricting a decorated rational tail from a packet

After replay, apply `surfaceRationalTailSelf` or `surfaceRationalTailHandle` to the curve-cohomology model, a retained curve class and its membership proof. Supply the primitive geometric operations and the realization of the marked strata, the labelled components, their cotangent powers, and the external states in the original surface basis. The theorem evaluates the selected summand in the restricted packet class. Its complementary term is the original sum with exactly that decorated stratum removed. A bridge carrying total cotangent power $d$ needs order at least $d+1$. The proof includes the powers at both attaching flags in this bound. [Surface packet API](../../AxiomaticGW/GKM/SurfacePacketBoundary.lean) · [Codimension calculation](../../AxiomaticGW/GKM/GiventalRationalTailDecorations.lean)

For a coincident boundary, multiply the original tensor of vertex classes by $-(\psi_++\psi_-)$. This also works for the full translated packet vertices with independently assigned fixed-point colours, moving metrics and genus weights. For a transverse nonseparating normalization, the rational tail retains its cotangents and the main vertex undergoes handle restriction. The two newly exposed flags have cotangent exponent zero. [Full translated self-intersection](../../AxiomaticGW/GKM/GiventalRationalTailTranslation.lean) · [Nonseparating pullback](../../AxiomaticGW/GKM/GiventalDecoratedRationalTail.lean)

The labels decide two further separating cases. If the tail meets both sides, and each side has positive genus or an old marking outside the tail, its decorated pushforward pulls back to zero. The main class is arbitrary, and the rational class can be any polynomial in its labelled cotangents and positive kappa classes. If an entire rational side lies inside the tail, the surviving divisor is on the opposite component. Its rational tail includes the new attaching flag and it has multiplicity one. Both component orders are supported. [Decorated crossing criterion](../../AxiomaticGW/GKM/GiventalRationalTailDecoratedCrossing.lean) · [Nested divisors](../../AxiomaticGW/GKM/GiventalRationalTailNested.lean)

Run `conda run -n axiomatic-gw-sage python -B scripts/check_gkm_rational_tail_pullback.py` to check these configurations independently in admcycles. The script uses different local positions for the two node labels. Decorated self-intersections integrate to $-1$ on $\overline{\mathcal M}_{0,6}$ and $-1/24$ on $\overline{\mathcal M}_{1,4}$ for the tested cotangent classes. [Offline replay](../../scripts/check_gkm_rational_tail_pullback.py)

### The general common-refinement sum

`GiventalRefinementEnumeration.onStratum` accepts an input stratum and a prescribed one-edge boundary with ordered flags. It sums the common refinements up to isomorphism. Each original cotangent power travels with its own labelled leg or half-edge; each positive $\kappa_i$ pulls back to the sum of $\kappa_i$ over the corresponding vertex fibre. A shared edge contributes $-(\psi_++\psi_-)$, and a transverse edge contributes one. The output is a rational combination of decorated graphs with the chosen flag marked. Its terms, before cutting the marked edge, have ambient codimension one higher than the input. Lean uses classical choices for graph representatives in this finite sum. Replay exports its coefficient theorem and evaluates the whole finite sum in a supplied realization of the normalization. Computing a numerical table of all marked graphs still requires a choice of executable representatives. [Quotient-level expansion](../../AxiomaticGW/GKM/GiventalRefinementEnumeration.lean) · [Decoration transfer](../../AxiomaticGW/GKM/GiventalRefinementDecoration.lean)

For a submitted calibration, `surface_formal_boundary_coefficient` gives the coefficient of a requested marked graph, at any retained curve class and every supported loop order. Apply the reported Lean theorem to the curve, its membership proof, the genus, marking type, original-basis states, ordered boundary and marked graph. Each summand uses the input automorphism divisor once. The formal expansion of a raw basis class restores its input automorphism order before multiplication by the packet’s normalized coefficient. Extracting the curve coefficient after multiplication retains the ordered Novikov splittings. [Packet normalization](../../AxiomaticGW/GKM/GiventalRefinementPacket.lean) · [Surface coefficient theorem](../../AxiomaticGW/GKM/SurfacePacketBoundary.lean)

To inspect this coefficient theorem for the existing primitive calibration on any of the three supported surfaces, load the public module and apply the frame to a retained curve class.

```lean
import AxiomaticGW.GKM.Interoperability

open AxiomaticGW AxiomaticGW.GKM

variable (X : SurfaceTarget) (β : X.Curve)
    (hβ : β ∈ X.effective.bounded (PrimitiveNovikovWindow.bound X))

#check (PrimitiveNovikovWindow.frame X).surface_formalBoundary_coefficient
  (PrimitiveNovikovWindow.certified X) β hβ
```

For general inputs with internal edges, including loops and edges joining vertices, the remaining geometric proof identifies the expansion after cutting and realizing its terms with pullback of the ambient class. Schmitt and van Zelm describe the fibre product of the gluing maps in Proposition 2.13, its excess-intersection formula in Proposition 2.16, and the decoration transfer in Corollary 2.24. The admcycles convention uses raw gluing pushforwards, so converting a graph weight between the two conventions requires tracking its automorphism factor. [Schmitt–van Zelm, §2](https://doi.org/10.1007/s00029-020-00603-4) · [Delecroix–Schmitt–van Zelm, §2](https://doi.org/10.2140/jsag.2021.11.89)

### Realizing an imported packet on a boundary

After `replay`, choose a retained curve class and the original surface-basis states. Use `surface_handle_realization` for a connected normalization and `surface_separating_realization` for two ordered components. Supply the strata realization on each component. The left component is the one incident to the specified first flag. On a handle that flag becomes `none` and its mate becomes `some none`. Each operation applies to the entire finite packet, with the original weights and curve class. Only inputs through the smaller of the packet order and the dimension of the normalization can contribute. [Packet realization](../../AxiomaticGW/GKM/SurfacePacketBoundaryRealization.lean) · [Connected cut](../../AxiomaticGW/GKM/GiventalRefinementHandleRealization.lean) · [Separating cut](../../AxiomaticGW/GKM/GiventalRefinementSeparatingRealization.lean)

To compare with actual geometric pullback, supply the ambient realization too. The reported `surface_handle_discrepancy` and `surface_separating_discrepancy` express the difference as a finite sum over precisely the retained input strata with nonzero surface weight through that dimension. This identifies the terms that need geometric evidence for a particular packet. The incidence search and the normalization alone do not prove that the difference vanishes. [Comparison formula](../../AxiomaticGW/GKM/SurfacePacketBoundaryComparison.lean)

For a smooth input choose the original cotangent exponents and the finitely supported positive kappa exponents. `surface_smooth_boundary_coefficient` gives its contribution to an individual marked output. The complete common-refinement sum for that input reduces to one transfer polynomial with multiplicity one. Both ordered lifts of a loop are counted before the graph symmetry divisor is applied. Each kappa factor can go to either side of a separating node. For example, the mixed term in the restriction of $\kappa_1^2$ to the ordered genus-one plus genus-one boundary of $\overline{\mathcal M}_2$ has coefficient two. An offline admcycles calculation gives its ordered boundary integral $1/288$. [Normalization proof](../../AxiomaticGW/GKM/GiventalCorollaMultiplicity.lean) · [Exact coefficient regression](../../AxiomaticGWTest/GKM/RefinementPacket.lean) · [Sage calculation](../../scripts/check_gkm_rational_tail_pullback.py)

Use `surface_smooth_handle` or `surface_smooth_separating` to restrict that smooth contribution inside the submitted packet. The output retains the restriction of the sum of the other supported graphs. The raw smooth stratum realizes as its cotangent and kappa product under the existing fundamental, old-marking and forgetful laws in the chosen genus. Comparing the class on an arbitrary normalization uses injectivity of its cup-product pairing. Equality tested against any class already follows from the gluing and proper-composition laws. A rational separating component or an elliptic handle admits a direct smooth-class comparison under the primitive tail and forgetful laws. [Arbitrary kappa realization](../../AxiomaticGW/Tautological/CorollaForgetfulUniqueness.lean) · [Geometric comparison](../../AxiomaticGW/GKM/GiventalCorollaGeometricExpansion.lean) · [Surface packet operations](../../AxiomaticGW/GKM/SurfacePacketSmoothPullback.lean)

For a model satisfying those realization laws at the ambient and normalization genera, the generic cut used in the full packet sends each smooth input to this same geometric class. On a separating boundary the two factors retain their own old labels and the specified order of the node. On a handle both released flags keep their cotangent powers. The public library theorems `surface_handle_nodal_discrepancy` and `surface_separating_nodal_discrepancy` therefore restrict the finite sum to input graphs that carry an internal edge. If the loop order or the normalization dimension is zero, `surface_handle_zero_order` and `surface_separating_zero_order` identify the entire realized cut packet with geometric pullback. These two identities use only the fundamental-class normalizations and apply at any retained curve class. [Handle identification](../../AxiomaticGW/GKM/GiventalCorollaHandleRealization.lean) · [Separating identification](../../AxiomaticGW/GKM/GiventalCorollaSeparatingRealization.lean) · [Complete comparison at order zero](../../AxiomaticGW/GKM/SurfacePacketNodalComparison.lean)

For a positive-order packet, `surface_boundary_uncrossed` omits ambient graphs whose marking or genus data rule out a common refinement. Four old markings suffice when two input vertices both meet both boundary sides. For a rational tail, positive genus can identify a complementary component even if it has no old markings. With the stated geometric gluing and forgetful laws, `surface_separating_erase_crossed` removes a crossed rational-tail input from the actual pullback discrepancy, with arbitrary old and node cotangents and positive κ products on both vertices. In the offline six-marked rational example the ambient decorated graph pairs to one against an old cotangent, and its restriction to the crossed boundary is zero. [Crossing and geometric proof](../../AxiomaticGW/GKM/GiventalCrossedRefinement.lean) · [Curve-class comparison](../../AxiomaticGW/GKM/SurfacePacketCrossedComparison.lean)

Use `surface_boundary_marked_self` to isolate an input on its own separating boundary. Specify the incidence isomorphism from the input to the ordered boundary. The formal contribution is the original graph and curve coefficient times the two decorations obtained by adding one power at either node flag, each with coefficient $-1$. Every original cotangent and κ exponent follows the isomorphism. The theorem accounts separately for all other bounded inputs. It applies if both components have markings or if one is the only positive-genus component and the other is marked. This includes every rational tail. [Self-boundary proof](../../AxiomaticGW/GKM/GiventalCoincidentSplit.lean) · [Packet formula](../../AxiomaticGW/GKM/SurfacePacketSeparatingEdges.lean)

When either component is rational, this signed expression also equals the geometric self-pullback, even when κ and cotangent powers occur on both components and their flags. `surface_separating_residual` gives the remaining discrepancy after removing smooth inputs, coincident rational boundaries and crossed rational tails together. Under the primitive gluing, forgetting and relabelling laws and a separating cup-product pairing on the normalization, `surface_separating_of_rational_cover` certifies the full packet on this boundary once each supported nodal input has a witness of one of the two rational cases. Coverage concerns the chosen curve coefficient through the smaller of the jet order and the normalization dimension. [Geometric self-intersection](../../AxiomaticGW/GKM/GiventalCoincidentRationalGeometry.lean) · [Finite coverage criterion](../../AxiomaticGW/GKM/SurfacePacketRationalComparison.lean)

Ordered handle branches give different tests on the normalization. For the elliptic handle in $\overline{\mathcal M}_{1,4}$, offline admcycles gives $\int_{\overline{\mathcal M}_{0,6}} (\xi^*\xi_*\psi_+)\,\psi_+=4$ and zero against an old cotangent. Lean proves the excess identity after re-gluing and a recursion for the two node powers. Proving the general handle restriction as a class on the normalization still requires the geometric identification of the two-edge contributions there. [Handle identities](../../AxiomaticGW/GKM/GiventalNodalHandlePullback.lean) · [Offline calculation](../../scripts/check_gkm_rational_tail_pullback.py)

The same operations are available without generating another packet. For instance, the following checks the specialization of the handle operation to the archived primitive calibration at any of the three supported targets.

```lean
import AxiomaticGW.GKM.Interoperability

open AxiomaticGW AxiomaticGW.GKM

variable (X : SurfaceTarget) (β : X.Curve)
  (hβ : β ∈ X.effective.bounded (PrimitiveNovikovWindow.bound X))
  (C : StableCurveCohomology EquivariantCoefficients.Coefficient)
  (S : Type) [Fintype S] (g : ℕ)

#check (PrimitiveNovikovWindow.frame X).surface_smooth_handle
  (C := C) (S := S) (g := g) (PrimitiveNovikovWindow.certified X) β hβ
#check (PrimitiveNovikovWindow.frame X).surface_handle_zero_order
  (C := C) (S := S) (g := g) (PrimitiveNovikovWindow.certified X) β hβ
#check (PrimitiveNovikovWindow.frame X).surface_separating_of_rational_cover
  (C := C) (S := S) (PrimitiveNovikovWindow.certified X) β hβ
```

### Cutting cycle graphs in an imported packet

For a stable curve of positive genus, `gkm_packet_handle_cycles.py` accepts a full curve class and an ordered list of surface states with cotangent powers at the original markings. These powers specify a class on the ambient moduli space, pulled back to the ordered handle. The graph jet can have any retained order. The claim concerns that finite jet. A genus-two or higher request can have no old markings.

For a standalone replay of the plane line, create a working directory and export the packet from the archived native calibration.

```bash
run_dir=$(mktemp -d)
python3 -B scripts/gkm_plane_primitive_calibration.py export "$run_dir/calibration.json"
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 1 --energy 3 \
  --calibration "$run_dir/calibration.json" --output "$run_dir/packet.json"
```

Save this request as `$run_dir/handle.json`.

```json
{"target":"X0","genus":2,"class":[1],"insertions":[["H",2]]}
```

```bash
python3 -B scripts/gkm_packet_handle_cycles.py "$run_dir/handle.json" \
  --packet "$run_dir/packet.json" --calibration "$run_dir/calibration.json" \
  --native --certificate "$run_dir/HandleCycles.lean"
lake env lean "$run_dir/HandleCycles.lean"
```

The certificate binds the target, curve, ordered state vectors and cotangent powers. With `--native`, Lean compares the entire submitted finite class with the pinned native jet at the same order, even when the stable dimension is larger. Independent calibrations use the same command with the native flag omitted. [Replay command](../../scripts/gkm_packet_handle_cycles.py) · [Finite-order comparison](../../AxiomaticGW/GKM/GiventalTestPrecision.lean)

Each graph with a nonseparating edge contributes to a single pushforward from the connected normalization. A target with several possible cuts is averaged over distinct source strata. Its original moving GKM coefficient, including its graph automorphism denominator, is taken once. The complementary sum consists of compact-type graphs. At genus one the entire cycle-sector pairing against the specified ambient test vanishes. At genus two the certificate replaces the cycle-sector contribution by one rational and two rational–elliptic component integrals. This uses the normalized three-point volume, forgetful identities, the one-marked Picard discriminant and Hodge restriction, and mixed separating/nonseparating Gysin base change. Higher genera return the reduction against the raw bare-handle self-restriction. All three formulas retain the compact-type contribution. [Packet theorems](../../AxiomaticGW/GKM/SurfacePacketCycleCut.lean) · [Genus-two component integrals](../../AxiomaticGW/GKM/GiventalGenusTwoHandlePicardAdjoint.lean)

At every stable elliptic arity, the individual bare loop divisor also has a class-level comparison. The formal ordered pullback gives coefficient −2 on each branch cotangent and +2 on each labelled transverse splitting of the rational normalization. Lean compares this sum with the geometric pullback using the gluing, forgetful and cotangent laws. A rational-tail divisor has one transverse cut, with coefficient one, placing both retained branches on the main component. Together with the smooth terms these calculations prove that the *entire first-order packet* has identical formal and geometric handle restrictions at every stable elliptic arity, before applying any test. This also covers a higher-order jet when the normalization has dimension at most one. [Formal multiplicities](../../AxiomaticGW/GKM/GiventalEllipticHandlePartitions.lean) · [Geometric comparison](../../AxiomaticGW/GKM/GiventalEllipticHandleComparison.lean) · [First-order packet equality](../../AxiomaticGW/GKM/SurfacePacketEllipticFirstOrder.lean)

For a genus-one request with loop order one, the same command emits an additional theorem named `inverse_metric_sewing`. It equates the handle pullback of the imported class with the full genus-zero graph sum at the same curve. The submitted forward basis change acts on every old state. At the two new flags the proof inserts the same unnormalized idempotent, weights it by the moving inverse norm and sums over colours. Multiplication takes place in the finite-energy Novikov ring before the requested curve coefficient is taken, so every effective splitting contributes. The required geometry consists of the fundamental-class, cotangent, forgetful and proper-gluing laws on the two moduli spaces. The proof checks the cancellation at each colour. [Class identity for an imported or native surface packet](../../AxiomaticGW/GKM/SurfacePacketEllipticHandleSewing.lean) · [Inverse-metric contraction](../../AxiomaticGW/GKM/GiventalEllipticHandleSewing.lean)

The `surface_basis_sewing` theorem expresses both new insertions as ordinary basis vectors in the submitted frame. With forward matrix $P$, inverse matrix $Q$, inverse idempotent norms $h_i$ and submitted metric $\eta$, Lean checks that $G=Q\,\mathrm{diag}(h_i)Q^{\mathsf T}$ satisfies $G\eta=\eta G=1$ throughout the energy window. For the first-order packet $\Omega$ it proves

$$
\xi_{\mathrm{irr}}^*\Omega_{1,S,\beta}(a)
=\sum_{j,k}\sum_{b+d=\beta}[q^b]G_{jk}\;
  \Omega_{0,S+2,d}(a,e_j,e_k).
$$

Here $b,d$ are effective curve vectors and the two new markings are ordered. The coefficient of $G$ may itself have positive curve degree. The same basis conversion holds on every decorated graph in any genus and jet order. For a jet of order at least one, the genus-one equality also holds after multiplication by a homogeneous test of degree at least $\dim\overline{\mathcal M}_{0,S+2}-1$. [Surface-basis sewing and the test bound](../../AxiomaticGW/GKM/SurfacePacketMetricContraction.lean) · [Two-sided inverse of the submitted metric](../../AxiomaticGW/GKM/GiventalSurfaceInverseMetric.lean)

The three archived native handle requests exercise distinct curve vectors, ordered surface states and both marked and unmarked normalizations. The record includes packet, calibration and certificate digests and the independent tautological checks. [Native acceptance record](../../environments/gkm-handle-cycle-validation.json)

To test the separate one-marked genus-two self-Gysin input computationally, run `conda run -n axiomatic-gw-sage python -B scripts/check_gkm_genus_two_handle.py`. The script compares the seven ordered correspondences with direct pullback after pushforward on all 52 raw generators of the three contributing input degrees on the elliptic normalization. It tests the Picard reduction with zero, one and two old markings in the tautological quotient. Asymmetric decorations detect branch swaps, and four projected products are compared before integration. The general cohomology model still takes this one-marked Gysin identity as geometric input for its arbitrary decorated class formula. [Offline comparison](../../scripts/check_gkm_genus_two_handle.py) · [Geometric operator](../../AxiomaticGW/GKM/Fixtures/LoopSquareGysin.lean)

### Testing an ordered node cotangent

For a genus-one handle, `node_psi` records the powers at the two new flags on the rational normalization, in the order `none`, `some none`. Select one positive power with `expand_branch`. The first old marking serves as the anchor. With four old marks each selected cotangent has seven labelled boundary terms. The proof retains the other powers, the full curve class, and every ordered surface state inside the test. The right-hand side is a sum of component integrals of the restricted packet class. It supplies a class-level reduction even when the numerical integral still needs additional geometry.

Save the following as `$run_dir/branch.json` and reuse the plane packet from the preceding example.

```json
{"target":"X0","genus":1,"class":[1],"insertions":[["H",0],["pt",0],["unit",0],["H",0]],"node_psi":[1,1],"expand_branch":"plus"}
```

```bash
python3 -B scripts/gkm_packet_handle_cycles.py "$run_dir/branch.json" \
  --packet "$run_dir/packet.json" --calibration "$run_dir/calibration.json" \
  --native --certificate "$run_dir/Branch.lean"
```

The terms of an old-marking monomial pass through either ordered cut. An old edge keeps the distinct powers at its own two flags. In genus one every rational tail with zero κ-degree, including those decorated on either attaching point, has the geometric pullback predicted by the common refinements. These terms disappear from the comparison error of the full surface packet. [Ordered branch calculation](../../AxiomaticGW/GKM/GiventalEllipticBranchMonomial.lean) · [Packet remainder](../../AxiomaticGW/GKM/SurfacePacketDecoratedTailRemainder.lean)

The loop with one original internal cotangent illustrates the distinction. The signed shared-edge contribution is \( -(\psi_++\psi_-)^2 \). Each transverse labelled split has one contribution at each of its attaching flags. With four old marks, admcycles gives 4 when the geometric pullback is paired with either new flag, and 0 when paired with a single old cotangent. With five old marks the corresponding squares give 10, 10, and 0. The same rational factorial tests can be replayed in Lean. [Independent admcycles calculation](../../scripts/check_gkm_elliptic_node_cotangent.py) · [Lean regression](../../AxiomaticGWTest/GKM/EllipticNodeCotangent.lean)

For a jet of order at least two, adding `"original_loop_psi":"minus"` or `"plus"` to a node request also isolates the single-powered original loop from the formal boundary packet. The subtraction removes its graph isomorphism class once. `original_loop_factor` checks the rational factorial factor in Lean, and `original_loop_packet` multiplies that factor by the submitted weight and retains the complete sum over the other graphs. `original_loop_psi` selects an attaching flag on the **input graph**. The ordered `node_psi` and `expand_branch` belong to the test on the **normalization**. Omit `expand_branch` to isolate the original loop without removing an exterior power. This also accepts tests with both exterior flag powers zero. The all-arity comparison with actual geometric self-intersection is proved against all ambient pullback tests. [Weighted term and complement](../../AxiomaticGW/GKM/SurfacePacketEllipticNodeTerm.lean) · [Geometric ambient comparison](../../AxiomaticGW/GKM/GiventalEllipticNodeAmbient.lean)

### Testing a genus-one handle one degree below the top

Use `gkm_packet_elliptic_handle.py` to ask for the integral of a submitted genus-one class pulled back to the ordered handle and multiplied by a cotangent monomial on its rational normalization. With (n) old markings the normalization is `Mbar(0,n+2)`, of dimension (n-1). The test uses (n-2) powers. An order-one jet suffices at every such arity because the test kills all terms above codimension one. The comparison theorem also applies when the imported calibration and another certified calibration have different energy or loop windows. [Precision theorem](../../AxiomaticGW/GKM/GiventalTestPrecision.lean)

The following three-mark request selects the plane line, in the basis order `unit, H, pt`, with a cotangent at the hyperplane marking. Array positions in `node_psi` are respectively the first and second newly cut flags. Old marking positions are zero-based. Run from the research worktree.

```sh
run_dir=$(mktemp -d)
python3 -B scripts/gkm_plane_primitive_calibration.py export "$run_dir/calibration.json"
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 1 --energy 3 \
  --calibration "$run_dir/calibration.json" --output "$run_dir/packet.json"
cat > "$run_dir/request.json" <<'JSON'
{"target":"X0","class":[1],"insertions":[["unit",0],["H",1],["pt",0]],"node_psi":[0,0]}
JSON
python3 -B scripts/gkm_packet_elliptic_handle.py "$run_dir/request.json" \
  --packet "$run_dir/packet.json" --calibration "$run_dir/calibration.json" \
  --native --expand-factors --certificate "$run_dir/Handle.lean"
```

`factorial_pairing` proves an equality in the exact equivariant coefficient field. Its right side is a finite sum indexed by κ₁, each old ψ, the irreducible divisor, and each rational tail carrying at least two old marks. Each term multiplies a full curve coefficient by a genus-zero factorial. The metric, linear loop, quadratic translation and marked-state series enter the Novikov product before coefficient extraction. The cut-loop integral is zero. The two handle flags stay on the complement of each rational tail. The assumptions specify the geometric realization of the raw strata, the universal-curve laws and unit volume on the three-pointed rational curve. [Indexed pairing formula](../../AxiomaticGW/GKM/SurfacePacketEllipticPairing.lean) · [Moving weights](../../AxiomaticGW/GKM/GiventalEllipticMovingWeights.lean) · [Realization inputs](../../AxiomaticGW/GKM/SurfacePacketEllipticDivisors.lean)

`--expand-factors` returns the integer intersection factor of **every** labelled divisor, including zero entries. Lean checks this table against the factorial expression on the entire finite index type. In the request above the κ₁ factor is 3, the three old ψ factors are 2, 1, 2, and the tail carrying old marks 0 and 2 has factor 1. `--native` additionally proves equality of the tested class with that of the primitive jet reconstructed from the pinned GKM archives. For external calibrations, omit `--native` and supply the independent calibration file used for the packet. The certificate evaluates a boundary observation of that calibration. Identifying a general imported theory with a stable-map CohFT still requires its geometric sewing and comparison data. [Replay command](../../scripts/gkm_packet_elliptic_handle.py) · [Offline admcycles cross-check](../../scripts/check_gkm_elliptic_two_pullback.py)

The three native regression requests and their standalone certificate digests are archived together. To reproduce a blowup case, export its calibration with `gkm_blowup_primitive_calibration.py export "$run_dir/calibration.json" --target X1` or `--target X2`, then use the same target and `--energy 1` when exporting the packet. The input archive records the JSON encoding used for the request hash. [Native handle replay record](../../environments/gkm-elliptic-handle-validation.json)

### Certifying a coefficient at a specified separating node

The following request uses the plane line class and six distinctly ordered old markings. Both components are rational and have three old markings. A zero in `sides` selects the first component. Each entry of `kappa` lists its component’s positive index and multiplicity pairs. The output selects the vector formed by adding one node cotangent on the first component. Save this request as `/tmp/self-boundary.json`.

```json
{"target":"X0","class":[1],"states":["unit","H","pt","unit","H","pt"],"genera":[0,0],"sides":[1,0,1,0,1,0],"leg_psi":[0,0,0,0,0,0],"flag_psi":[0,0],"kappa":[[],[]],"output":"left","coefficient":-1}
```

```bash
python3 -B scripts/gkm_plane_primitive_calibration.py export /tmp/line.json
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 1 --energy 3 \
  --calibration /tmp/line.json --output /tmp/line-packet.json
python3 -B scripts/gkm_packet_boundary.py /tmp/self-boundary.json \
  --packet /tmp/line-packet.json --calibration /tmp/line.json --certificate /tmp/SelfBoundary.lean
lake env lean --threads=1 -DwarningAsError=true /tmp/SelfBoundary.lean
```

Here `coefficient` is the signed multiplicity of **this input graph** at the requested output decoration. Its contribution to the selected packet is the multiplicity times the original surface-basis weight at the full curve class. The two checks distinguish a false multiplicity even when that weight vanishes. Use `"right"` for the second flag and `"unchanged"` to request the unshifted decoration. The ambient input must fit the packet’s truncation. Realization can annihilate a formal graph above the normalization dimension. [Request adapter](../../scripts/gkm_packet_boundary.py) · [Weighted coordinate](../../AxiomaticGW/GKM/SurfacePacketSeparatingEdges.lean)

### From a class to a GW descendant

To replay a particular labelled request against the native plane calibration above, save the following as `/tmp/gkm-request.json`. This genus-zero request has four ordered marks and stable-curve dimension one. Its highest descendant power also requires the genus-zero two-point operators through order two.

```json
{"target":"X0","genus":0,"class":[1],"insertions":[["H",1],["pt",0],["unit",0],["H",2]]}
```

```bash
python3 -B scripts/gkm_novikov_action.py export --target X0 --order 1 --energy 3 \
  --calibration /tmp/line.json --output /tmp/line-packet.json
python3 -B scripts/gkm_packet_descendant.py /tmp/gkm-request.json \
  --packet /tmp/line-packet.json --calibration /tmp/line.json \
  --native-plane --certificate /tmp/Request.lean
```

The certificate binds the target, full curve, and ordered marking data. With `--native-plane`, the command uses three successive Lean invocations to check the native plane evidence, the supplied calibration against that evidence, and the specified request against the checked calibration. It writes one Lean source containing all three pieces. The declaration `value` is the equivariant descendant expression in the chosen realization. The theorem `ordinary_comparison` states its specialization given the ancestor and two-point comparisons. This command produces a conditional formula; computing its rational value requires supplying those inputs. [Request adapter](../../scripts/gkm_packet_descendant.py)

### Replaying a native positive elliptic descendant

The two-point blowup packet above contains the strict transform of the line in full curve coordinates `[0,0,1]`. Save the following as `/tmp/elliptic-line.json` to select its single hyperplane insertion with one cotangent power.

```json
{"target":"X2","genus":1,"class":[0,0,1],"insertions":[["H",1]]}
```

```bash
python3 -B scripts/gkm_packet_descendant.py /tmp/elliptic-line.json \
  --packet /tmp/blowup-packet.json --calibration /tmp/blowup.json \
  --native --certificate /tmp/EllipticLine.lean
lake env lean --threads=1 -DwarningAsError=true /tmp/EllipticLine.lean
```

`native_elliptic_request` identifies the archive row by target, full curve and marked insertion. `native_elliptic_value` identifies the integrated equivariant packet with that row using the native two-point calibration. `native_elliptic_ordinary` then proves the exact ordinary specialization, $-1/12$ for this request. The one-point blowup uses target `X1`, curve `[1,0]` and insertion `[["E1",1]]` to give $1/12$. For the plane, the line class `[1]` has energy three and the request `[["H",1]]` gives zero. Each replay reads its own surface packet and calibration. [Validation record with exact hashes](../../environments/gkm-native-elliptic-packets-validation.json) · [Request binding](../../scripts/gkm_packet_descendant.py) · [Native calibration and reconstruction](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketElliptic.lean)

To apply the certificate in a cohomology model, provide the realizations of the fundamental, κ₁, marked ψ and raw irreducible boundary classes of the one-marked elliptic curve, the vanishings of the two original admcycles relation rows, and the three-point rational volume. `EllipticRealization.of_operations` builds these stratum identifications from the usual marking, forgetful and gluing compatibilities. The proof derives the coefficient $1/24$ from the relation witness and uses the loop stabilizer of order two. These inputs are common to the three targets. [Four elliptic strata](../../AxiomaticGW/GKM/Fixtures/EllipticPacketClassical.lean) · [Reproduce the relation search](AdmcyclesEnvironment.md#genus-one-cotangent-certificate-and-ancestor-equations)

The theorem `PrimitiveNovikovWindow.elliptic_descendant_one_gw` identifies the specialization with the ordinary genus-one stable-map invariant. Its hypotheses describe the surface theory, WDVV and Getzler relations, stable-map intersection laws and the original reconstruction seeds. This identification applies to every basis insertion in the five primitive curve classes of the three windows. [Geometric interpretation](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketEllipticGW.lean)

For other stable queries with at most one cotangent power per marking, `PrimitivePacketOrdinary.ordinary_descendant` inserts the native tail operators internally. The user supplies a dimension-sufficient packet at the first energy and comparisons of complete proper ancestor integrals in the toric basis. The ordinary WDVV reconstruction compares the raised attaching states for arbitrary regular insertions. At any finite energy or loop order, the separate top-degree formula `GiventalNovikovGraphAction.integrate_surfaceClass_top_psi` reduces a proper ancestor with $\sum k_i=3g-3+n$ to the moving topological correlator times the stable-curve cotangent integral. [Ordinary transfer](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketOrdinary.lean) · [Top-degree pairing](../../AxiomaticGW/GKM/GiventalTopPairing.lean)

`PacketDescendant.descendant` accepts a checked positive-degree packet, a stable request, its labelled powers and surface-basis insertions, and the genus-zero two-point operators. It integrates the graph classes against stable-curve cotangent powers and sums the positive rational tails. `PacketDescendant.ordinary_descendant` proves comparison with the ordinary GW invariant once the complete equivariant ancestors specialize and the two-point operators act compatibly on the related states. The theorem reads only curve classes up to the packet's energy bound and Taylor powers through the highest requested descendant power. The two-point operators for rational tails are separate from the Givental loop. [Finite request comparison](../../AxiomaticGW/GKM/PacketDescendant.lean)

For ordinary comparison in the flat surface basis, `ordinary_descendant_on_basis` reduces the hypotheses to a finite list. Check complete ancestor coefficients on basis tuples through total cotangent degree $3g-3+n$, and the retained positive two-point matrix entries through the highest requested descendant power. The tensor and operator proofs extend these checks to arbitrary regular linear combinations of basis insertions. [Finite basis comparison](../../AxiomaticGW/GKM/PacketBasisComparison.lean)

An independently constructed curve-indexed class theory can enter through `FixedPointClassInput`. Supply its unit and sewing proofs, fixed-point pairing, degree-zero three-point tensor, and a geometric identification of its classes on basis insertions. The adapter transports the theory to the surface basis. Given stable-map rational-tail comparison and genus-zero two-point operators, `CurveClassCohFT.descendant_eq_reduce` proves the descendant formula for arbitrary stable arity. Ordinary specialization propagates through the same reduction when the complete ancestor sums and the two-point actions have regular limits on the related states. This allows poles at individual fixed loci. [Class adapter](../../AxiomaticGW/GKM/CurveClassAdapter.lean) · [Stable-map transfer](../../AxiomaticGW/GW/Descendants/CurveClassImport.lean) · [Ordinary comparison](../../AxiomaticGW/GKM/DescendantSpecialization.lean)

The positive-degree single-wall constructor retains both stable endpoint classes before integration. With one stable endpoint, the unmarked tail is a forgetful pushforward and the marked tail uses the outgoing tangent character for its stable-map cotangent power. Identifying the general graph expression with a target's geometric GW CohFT still requires gluing and flat-unit compatibility for the reconstructed classes and geometric comparison with the source. Integrated producer queries alone cannot establish those identities. [Stable wall contribution](../../AxiomaticGW/GKM/Fixtures/SurfaceStableBridge.lean) · [Unstable tails](../../AxiomaticGW/GKM/Fixtures/SurfaceUnstableTail.lean)

The next sewing step concerns the realization of the strata. `StrataRealization` currently specifies a rational linear map preserving codimension for each genus and set of markings. It permits choosing these maps independently. A proof for the graph sum must relate them across a boundary pullback, including the normal-bundle factor at a node present on both sides, and across the forgetful map for the flat unit. The finite loop identities already provide the two-flag numerator at a node. [Realization interface](../../AxiomaticGW/Tautological/StrataRealization.lean) · [Node identity](../../AxiomaticGW/GKM/GiventalNovikovInverse.lean)

## Initial target and state audit

The October 3 audit established the initial target/query export, algebraic state transport, claim-bound replay of the classical state-space tables, full curve coordinates, invariant-edge conventions, and ordinary first-calibration matrices for all three surfaces. The following entries record the scope reached at their respective dates.

## Producer and reproducibility

The local producer is `/Users/jma/Documents/gitlab/gkm_localisation`, package `gkm_localization`. `environments/gkm-localization-source.json` pins revision `a09c6625b280312721c5e0f2f915791781339aa5` and SHA256 hashes of its five Python modules. The exporter checks these before importing the package, verifies the imported package location, disables online admcycles lookup, and isolates all caches. No producer code is vendored or modified. No redistribution license was found in the inspected checkout; reuse permission is not established.

The environment is the existing native macOS arm64 Sage **10.9**, admcycles **1.4** installation documented in `notes/references/AdmcyclesEnvironment.md`. Two fresh-cache runs, accepting the checkout root and the package path respectively, produced byte-identical `environments/gkm-inputs-osx-arm64.json`. Its SHA256 is `062a32a9919fa5ddf806c353f5bb56256ca5dca31d170c246b9bfa39c3b11376`, with 308,271 bytes. `environments/gkm-input-regeneration-osx-arm64.json` records the commands and confirms that producer source hashes remained unchanged. Sage emitted only the existing upstream `Algebras` deprecation warning.

From the repository root:

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/export_gkm_inputs.py \
  --producer /Users/jma/Documents/gitlab/gkm_localisation > /tmp/gkm-inputs.json
python3 scripts/check_gkm_inputs.py /tmp/gkm-inputs.json
python3 scripts/test_gkm_inputs.py /tmp/gkm-inputs.json
lake build AxiomaticGW.GKM.StateSpaceTransport AxiomaticGWTest.GKM.StateSpaceTransport
```

Only candidate generation requires Sage and the pinned producer. Candidate-input checking and proof export use Python's standard library. The frozen state-space and curve/edge certificates and their Lean replay require neither Python package. Stable-map localization-graph derivations, numerical queries, and actual CohFT inputs remain open.

The research interpretation now includes the checked external psi graph action in `Tautological/LegPsi.lean`. `LegPsiRealization.lean` transfers exact row witnesses to integrated stable-curve equations from original row vanishing and a primitive cotangent compatibility law, and identifies normalized fundamental evaluation with an existing class-valued CohFT ancestor. These theorems can consume a transported CohFT once supplied; they do not create its classes, establish geometric graph splitting, identify stable-map descendants, or resolve the equivariant grading and ordinary-comparison obligations below.

The nonseparating extension now constructs actual graph gluing with all node powers and proves its quotient and degree behavior. `CohFT/NonseparatingPushforward.lean` derives boundary contraction from optional primitive proper push-pull laws; `GW/NonseparatingBoundary.lean` retains the complete curve class and every source ancestor power. `NonseparatingRealization.lean` connects these equations to the rational graph operation and checked relation witnesses under raw graph-map composition. A supplied, transported GKM CohFT can use this consumer with the required geometric inputs. No GKM CohFT classes or reconstruction action have thereby been imported, and general graph splitting and stable-map comparisons remain open. Raw gluing coefficients are not divided by automorphism orders; gluing can create new symmetries and identify distinct source columns.

The separating extension adds the bilinear graph operation and product Gysin interpretation. `Linear/SeparatingContraction.lean` allows nonmultiplicative linear component integrals. `GW/SeparatingBoundary.lean` keeps all ordered full-class splits, including zero factors and distinct equal-energy exceptional classes. `SeparatingRealization.lean` derives normalized fundamental ancestor evaluation and transfers checked original row certificates from either component. These are further consumers for a supplied GKM CohFT/GW theory with the named geometric inputs; they do not provide its classes, localization derivation, or ordinary specialization.

The marked WDVV consumer now fixes the three four-point boundary graphs, their raw factors, original rows, and exact requested consequence. `RelabelRealization.lean` derives the corresponding state reindexing; `WDVV.exchange_gw_eq_zero` consumes accepted replay and proves the full-class convolution equation from boundary point-class equality, graph composition, and proper integration. It works over the existing generic rational coefficient algebra and preserves equal-energy exceptional classes. The ordinary GW grading/comparison requirements below still apply to a localized GKM theory. The [marked replay guide](AdmcyclesEnvironment.md#marked-four-point-wdvv-replay) records the 30 exchange cases; no CohFT classes or semisimple reconstruction action are imported by this addition.

To regenerate and replay the exact classical state certificates without Sage:

```bash
python3 scripts/export_gkm_certificate.py environments/gkm-inputs-osx-arm64.json \
  --output /tmp/gkm-state-certificate.lean
lake env lean /tmp/gkm-state-certificate.lean
lake build AxiomaticGW.GKM.Fixtures.SurfaceReplay AxiomaticGWTest.GKM.SurfaceReplay
python3 scripts/test_gkm_certificate.py
```

The default exporter includes X0, X1, and X2. `--target X0`, `--target X1`, or `--target X2` selects a smaller replay; the entire input still receives the independent preflight. Export reports `emitted_candidate_proof`; successful Lean compilation is required for certification. The checked default export is frozen in `AxiomaticGW/GKM/Fixtures/SurfaceReplay.lean` and imported by the root library.

To regenerate and replay full curve and invariant-edge conventions:

```bash
python3 scripts/export_gkm_curve_certificate.py environments/gkm-inputs-osx-arm64.json \
  --output /tmp/gkm-curve-certificate.lean
lake env lean /tmp/gkm-curve-certificate.lean
lake build AxiomaticGW.GKM.Fixtures.CurveReplay AxiomaticGWTest.GKM.CurveReplay
python3 scripts/test_gkm_curve_certificate.py
```

This exporter also supports per-target selection. It emits finite labels as constructors with kernel-checked range proofs. Invalid labels cannot silently wrap modulo the number of points. The default replay is frozen in `GKM/Fixtures/CurveReplay.lean` and imported by the root library.

## First calibration coefficient

At zero primary deformation, `GW/Descendants/TwoPointCalibration.lean` constructs the operator coefficient from
$\eta(x,S_{m+1,\beta}y)=\langle x,\tau_m(y)\rangle_{0,\beta}$.
The node occupies the first slot, the retained marking the second, and matrix rows are output coordinates. `Linear/TwoPointOperator.lean` proves sewing and conjugation under a change of state space. The constant coefficient is identity at class zero only; positive inverse-loop coefficients at class zero vanish. No auxiliary two-point metric is mistaken for a GW invariant.

The first coefficient uses primary two-point invariants. Existing WDVV reconstruction and finite seeds determine it, and dimension proves uniform vanishing above energy three. The independently held `Surfaces/Fixtures/FirstCalibration.lean` table checks every remaining class, retaining exceptional signs and all zero entries. Its ten nonzero matrices occur in the line, exceptional, ruling and strict-line classes. Primary relabelling proves first-order self-adjointness, without asserting full symplecticity.

The native explorer computes every positive full class with energy at most three using the pinned producer's `StableMapsGKM.integrate(0,2,...)`. It raises the node with the complete equivariant inverse metric before specializing the resulting regular expression at the ordinary origin. Two fresh-cache runs produce the same 393,350-byte report, `environments/gkm-first-calibration-comparison.json`: 1 plane class, 5 F₁ classes and 19 two-point-blowup classes, comprising **564 matrix entries**. Ten matrices and 27 entries are nonzero; fifteen complete zero matrices remain in the corpus. Only the existing upstream Sage deprecation warning appears.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/explore_gkm_first_calibration.py \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-first-calibration.json
python3 scripts/export_gkm_first_calibration.py environments/gkm-first-calibration-comparison.json \
  --output AxiomaticGW/GKM/Fixtures/FirstCalibrationReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.FirstCalibrationReplay AxiomaticGWTest.Surfaces.TwoPointCalibration
python3 scripts/test_gkm_first_calibration.py -v
```

To emit a candidate replay for a fresh report, pass `/tmp/gkm-first-calibration.json`, choose a temporary `--output` path, omit `--check`, then compile that file with `lake env lean`. Export success alone is not certification.

The standard-library exporter independently checks exact equivariant multiplication and regular specialization using sparse polynomials over `Fraction`. It emits the actual incoming ordinary entries, full curve vectors, basis labels, inverse-loop powers and retained psi powers. Lean checks their finite coverage, indexing and equality to the held surface table, then connects that table to primary reconstruction. Digests supply provenance only. The seven Python tests include two separately compiled false fixtures: a jointly zeroed correlator/operator/claim and a swap of equal-energy exceptional classes. Both pass arithmetic preflight and fail kernel replay.

These checks compare native localization with a WDVV reconstruction path while sharing target bases, curve conventions and geometric normalizations. Equivariant arithmetic and specialization of these new matrices are checked in Python, not newly proved in Lean. Lean certifies the ordinary matrix entries as consequences of the existing primary reconstruction; it does not certify the localization derivation. The higher-calibration extension below now removes the stable-descendant callback using a derived mixed comparison. Geometric realization of its primitive inputs, full symplecticity, nonzero primary deformation and actual CohFT-class/reconstruction-action import remain separate required gates. The [validation manifest](../../environments/two-point-calibration-validation.json) records this distinction and all exact commands.

## Higher calibration recursion

The derived [matrix recursion](../../AxiomaticGW/Surfaces/CalibrationRecursion.lean) now reconstructs every zero-primary-deformation calibration coefficient from the already checked first coefficient, the classical anticanonical cup operator and full effective-class splittings. Its soundness theorem consumes the original WDVV laws, finite line/exceptional seeds, and explicit virtual cotangent/diagonal/stabilization inputs. It does not assume a stable-descendant callback or a solved numerical recursion.

The [held request list](../../AxiomaticGW/Surfaces/Fixtures/HigherCalibration.lean) contains thirty higher-coefficient matrices: powers two and three at each of the ten nonzero first-coefficient classes; powers four, five and six for the plane line; power four for the plane conic; and powers two and three for each double exceptional class. This is a selected comparison suite, not complete energy-twelve descendant coverage. It contains 582 ordinary matrix entries. The retained marking has cotangent power one less than the inverse-loop power; the first marking remains the node with power zero.

Generate the exact native report in the pinned Sage environment, then export or check the offline Lean replay:

```bash
/opt/homebrew/Caskroom/miniforge/base/envs/axiomatic-gw-sage/bin/python scripts/gkm_calibration_recursion.py explore --producer /Users/jma/Documents/gitlab/gkm_localisation --output environments/gkm-higher-calibration-comparison.json
python3 scripts/gkm_calibration_recursion.py replay environments/gkm-higher-calibration-comparison.json --output AxiomaticGW/GKM/Fixtures/HigherCalibrationReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.HigherCalibrationReplay
python3 scripts/test_gkm_calibration_recursion.py -v
```

Omit `--check` to regenerate the saved Lean source. The explorer verifies the producer source pin before importing it, isolates caches and disables online admcycles lookup. Exact Python preflight checks equivariant inverse-metric multiplication and regular ordinary specialization. Lean independently checks each incoming ordinary entry against `reconstructedCalibrationMatrix` at its actual power, class and basis labels, plus power indexing, basis bijectivity and coverage of the separately held list. It never trusts the explorer's own expected values. The geometric localization theorem and CohFT classes are not certified by this finite comparison.

The [validation manifest](../../environments/mixed-descendant-comparison-validation.json) records the complete commands, mathematical input boundary, preservation checks and rejection tests. These regressions retain negative descendant coefficients, zero matrices, rational multiple-cover values and distinct equal-energy exceptional classes.

## Version-one candidate schema

The bundle has `schema_version=1`, `kind=gkm_localization.fixed_target_inputs`, and `proof_status=candidate_data`. Its `cohft` object explicitly records `classes`, `quantum_product`, `r_matrix`, and `translation` as null. The producer currently exposes numerical descendant integrals and finite GKM target data; these do not supply the missing class-valued theory or reconstruction action.

The coefficient domain is the fraction field of `QQ[x,y]`, where `x,y` are additive equivariant characters of codimension one. Curve classes are separate complete coordinate vectors, not a Laurent variable or a single energy. Encodings are:

| Object | Encoding and checked meaning |
| --- | --- |
| Rational | `[numerator, denominator]`, exact integers and strictly positive denominator |
| Polynomial | Sorted sparse `[exponent_vector, rational_coefficient]` terms, with two nonnegative exponents, no repetitions, and no sparse zero terms |
| Rational function | Numerator and nonzero denominator polynomials, plus a term witnessing a genuinely nonzero denominator coefficient |
| Tangent character | Two integer coefficients in the additive `x,y` basis |
| Fixed point | A sorted pair of fan-ray identifiers; the fixed fan is independently specified by the checker |
| Query | Genus, complete effective class, distinct integer insertion labels, basis indices, nonnegative psi powers, curve-stability flag, and exact candidate value |

No JSON expression is executed as code. Duplicate object keys, booleans masquerading as integers, floating coefficients, invalid denominator witnesses, and incompatible coefficient metadata are rejected. Hashes identify reproducibility data; mathematical checks do not follow from a hash.

The basis is ordered as `unit,H,E1,...,pt`. For fixed-point Euler factors `E_p`, the exported tables satisfy:

| Table | Rows, columns, and formula |
| --- | --- |
| `basis_to_fixedpoint` = B | Fixed points by basis states; restrictions of the chosen toric lifts |
| `fixedpoint_to_basis` = C | Basis states by fixed points; both `BC=1` and `CB=1` |
| `metric` | Basis by basis; `Bᵀ diag(E_p⁻¹) B` |
| `inverse_metric` | Basis by basis; `C diag(E_p) Cᵀ` |
| `products[i][j][k]` | Coefficient of basis state k in the product of i and j; restriction equals pointwise multiplication |
| `c1_coordinates` | Coordinates of the sum of tangent characters; equivariant unit terms are retained |

The hyperplane lifts are `D2` on X0/X1 and `D0+D3` on X2; exceptional lifts are `D3,D4`, and the point lift is `D0 D2`. Dual fan characters determine each toric divisor restriction. The checker verifies these lifts, rather than accepting an arbitrary algebra with the same ordinary limit.

## Full curve and edge conventions

| Target | Effective coordinates | Signed lattice coordinates | Energy |
| --- | --- | --- | --- |
| X0: P² | dH | dH | 3d |
| X1: F1 | aE+bF | bH+(a-b)E | a+2b |
| X2: two-point blowup | aE1+bE2+cL | cH+(a-c)E1+(b-c)E2 | a+b+c |

Here `F=H-E` and `L=H-E1-E2`. The exporter selects these complete coordinates explicitly; the producer's default independent wall coordinates are not used as a substitute. Divisor intersections and generator walls derive the lattice map and energy, and the checker compares both to the fixed surface contract.

Edges preserve their endpoints, common fan wall, oriented additive character, complete effective class, and normal-bundle branch identifiers and degree. The checker verifies the entire fan adjacency, the tangent-character multiset at each point, and `w(p,u)-w(q,v)=degree*w(p,q)` for the other incident branches. Edge classes must agree with every divisor intersection, as well as energy. Consequently, exchanging exceptional classes of equal energy is detected. Reversing an edge with the corresponding weight sign and branch exchange is accepted.

These finite checks do not prove the fans' identification with geometric surfaces, the effective-monoid bijections, or a stable-map localization formula. Covering degrees, localization-graph automorphisms, and stabilization maps are obligations of the future derivation schema, not fields supplied by this initial target export.

`GKM/CurveConventionCertificate.lean` now binds this portion of the export to independently held `Fixtures/CurveFrames.lean` requests. `Accepts` checks all fan rays, cone labels, unordered tangent pairs and their duality, the full lattice matrices and energy weights, generator walls, and all twelve invariant edges. It also proves that the same fan characters produce the held state's Euler factors and Chern sums. It checks wall bijections and complete fan adjacency, source/target tangent signs, full edge classes, normal branches, signed normal degrees, and character transitions. Twenty-six divisor intersections are proved as symbolic localization traces and compared to `SurfaceTarget.divisorIntersections`.

`transport_correct`, `transport_injective`, `transport_add`, and `energy_correct` hold for arbitrary effective classes, including exceptional components; they do not merely test energy-twelve samples. `edge_firstChern` connects the normal degree to the existing actual divisor pairing. `intersection_trace` uses the accepted state-space restrictions and Euler factors, and `intersections_specialize` proves regular ordinary values for the complete sums. Closed finite checks use ordinary kernel-checked `decide`, and field identities use symbolic arithmetic. The certificate supplies no stable-map localization formula.

## Connected graph support on the exceptional face

For the two-point blowup write the full effective class as \((a,b,c)\) in \((E_1,E_2,L)\), where \(L=H-E_1-E_2\). At \(c=0\), connected fixed-graph support exists **if and only if** \(a=0\) or \(b=0\). The accepted edge table has just two edges on this face. Edge index 2 joins fixed points 1 and 2 and carries \(E_1\). Edge index 4 joins fixed points 3 and 4 and carries \(E_2\). Each source edge contributes its positive covering degree times the full target edge class. A vanishing coordinate forces every source edge onto the same face, and connectivity keeps every vertex image on one side of the cut. The origin has a contracted-vertex support. Each positive axis has a single covered edge in either orientation. These existence statements concern decorated incidence before genus and marking constraints. [Pinned edge table](../../AxiomaticGW/GKM/Fixtures/CurveReplay.lean) · [General support lemma](../../AxiomaticGW/GKM/FixedGraphSupport.lean) · [Exact face classification](../../AxiomaticGW/GKM/Fixtures/BlowupTwoExceptionalGraphSupport.lean)

In particular \((1,1,0)\) has empty connected support at every genus and number of markings. Any finite sum of contributions indexed by such supports is zero in every additive coefficient group or monoid, including a class-valued sum before integration. Identification of an actual geometric CohFT class with a virtual-localization sum still requires the geometric localization and stabilization comparison. Adding \(L\) allows a connected three-edge path at \((1,1,1)\). [Class-sum theorem](../../AxiomaticGW/GKM/Fixtures/BlowupTwoExceptionalGraphSupport.lean) · [Covered-edge and connecting-path controls](../../AxiomaticGWTest/GKM/BlowupTwoExceptionalGraphSupport.lean)

The pinned `StableMapsGKM.fixed_loci` returns decorated fixed graphs before integration. For \((1,1,0)\), its nine enumerations at \(g,n\in\{0,1,2\}\) all return the empty set. The same check replays both pure exceptional endpoints and a connected graph through \(L\). The raw `StableMapGKM` constructor accepts the disconnected union of the two exceptional edges, so testing its `check()` in isolation would miss the connected-domain requirement. The enumerator grows connected graphs from a vertex or a tree. Its `localization_contribution` method returns a rational function after evaluating the vertex factors. [Pinned-source graph check](../../scripts/check_gkm_exceptional_graph_support.py)

```bash
lake build AxiomaticGWTest.GKM.BlowupTwoExceptionalGraphSupport
/opt/homebrew/Caskroom/miniforge/base/envs/axiomatic-gw-sage/bin/python -B \
  scripts/check_gkm_exceptional_graph_support.py --producer /Users/jma/Documents/gitlab/gkm_localisation
```

For a \(d\)-sheeted exceptional cover, write \(w\) for the primitive oriented tangent weight and \(t\) for the normal weight at that endpoint. The native normal obstruction is \(\prod_{j=1}^{d-1}(t+jw/d)\). The edge factor multiplies it by \((-1)^d/((d!)^2(w/d)^{2d})\). Reversing the edge sends \((w,t)\) to \((-w,t+w)\) and reverses the product indices. The resulting field element is identical. Every individual edge and every vertex tangent normalization in a connected exceptional support transports under the appropriate character substitution. On the unmarked single-cover graph the two unstable vertices and the order-\(d\) deck group give a total of \(-(w/d)^2/d\) times the edge factor. The pinned producer checks both orientations in degrees one through six on all three exceptional curves. [Multiple-cover proof](../../AxiomaticGW/GKM/Fixtures/ExceptionalCoverFactors.lean) · [Native check](../../scripts/check_gkm_exceptional_genus_two.py)

At a genus-two surface vertex, all incident flag powers are enumerated by their exact sum after subtracting the marked powers and both Hodge indices. The eight seeded Hodge recurrences then determine the complete source factor at arbitrary valence. It respects changes of characters and permutations of the two tangent directions. For the graph in class \(2E\) with two unramified rational leaves and a genus-two center, Lean identifies the full curve coordinates and the two-element symmetry group. At \((x,y)=(2,5)\) on the first exceptional axis, putting \(\tau_3(E)\) on the center gives the vertex value \(-199/466560\) and signed graph value \(-199/116640\). Putting \(\tau_1(E),\tau_2(E)\) on the center gives \(1/2916\) and \(2/729\). These individual contributions retain their exact rational functions before choosing torus weights. Geometric interpretation requires the Hodge input and virtual localization. [Vertex formula](../../AxiomaticGW/GKM/GenusTwoLocalizationVertex.lean) · [Transport on the exceptional axes](../../AxiomaticGW/GKM/Fixtures/ExceptionalGenusTwoVertexTransport.lean) · [Bivalent fixed locus](../../AxiomaticGW/GKM/Fixtures/ExceptionalDoubleCoverChain.lean)

For an arbitrary number of flags, the source curve now has a class in rational stable-curve cohomology tensored with the character field. At tangent weight $u$ its rank-two Hodge factor is $u-\lambda_1+\lambda_2/u$. The flag series at nonzero weight $w$ is a genuine inverse of $w-\psi$ because the next cotangent power beyond the dimension vanishes. Multiplication and integration of these factors give exactly the finite Hodge sum, including the sign and the order of the markings. The calculation requires stable-curve cohomology and the two Hodge classes as geometric inputs. Assembling the global fixed-locus pushforward still requires the virtual localization comparison. [Class-level proof](../../AxiomaticGW/GKM/GenusTwoLocalizationIntegrand.lean) · [Integrated bivalent example](../../AxiomaticGWTest/GKM/GenusTwoLocalizationIntegrand.lean) · [Liu–Sheshmani localization formula](https://arxiv.org/abs/1407.1370)

The forgetful pushforward derives the string and dilaton equations for integrals of a pulled-back Hodge class times any cotangent monomial. The string sum counts repeated markings separately. With the three-point volume normalized to one and $\kappa_0=2$ on the unmarked genus-two curve, dilaton gives $2+n$ with $n$ surviving markings. Hodge naturality also forces every Hodge monomial of codimension greater than three to vanish on each marked space. A one-marked identification $\lambda_1^2=2\lambda_2$ therefore determines the square at every arity and eliminates one of the eight numerical seed comparisons. The bivalent source $-199/466560$ follows from the factored class and the remaining seven seed evaluations. Identifying the actual Hodge classes with the decoded admcycles classes still requires geometric input. [Forgetful integral identities](../../AxiomaticGW/Tautological/ForgetfulIntegrals.lean) · [Class identities](../../AxiomaticGW/GKM/GenusTwoHodgeProducts.lean) · [Seven-seed integration theorem](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgeSeedGeometry.lean)

The point-target DVV relation gives three of those seven numbers. The finite expansions of $\langle\tau_4\rangle_2$, $\langle\tau_2\tau_3\rangle_2$ and $\langle\tau_2^3\rangle_2$ collect to constant polynomials $1/1152$, $29/5760$ and $7/240$. Every term retains the genus and the powers at its own marks, and each separating term retains its labeled subset. The geometric inputs for these deductions are DVV, the three-point volume one and $\langle\tau_1\rangle_1=1/24$. The four remaining integrands are $\lambda_1\psi^3$, $\lambda_1\psi_1^2\psi_2^2$, $\lambda_2\psi^2$ and the unmarked $\lambda_1\lambda_2$. At opposite nonzero tangent characters the rank-two Euler factors multiply to $-u^2$ before integration under the same one-marked square identification. [Point-target calculation](../../AxiomaticGW/PointTarget/DVVCalculation.lean) · [Four-input vertex theorem](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgeDVV.lean) · [Opposite tangent factors](../../AxiomaticGW/GKM/GenusTwoHodgeProducts.lean)

A second route derives all eight genus-two numbers from class identities. The genus-two Picard row gives $10\lambda_1=\tfrac12\xi_{\rm irr,*}1+2\xi_{1,*}1$. The two graph integrals against $\psi^3$ are $1/24$ and zero. After adding a marking, the corresponding integrals against $\psi_1^2\psi_2^2$ are $1/6$ and $1/576$. The Hodge restriction on the nonseparating normalization has a trivial quotient. On the separating normalization its two elliptic lines give a sum for the first Chern class and a product for the second. Identifying each elliptic line with $1/24$ of the labeled rational self-gluing, together with the one-marked rank-two square, gives $\int\lambda_2\psi^2=7/5760$ and $\int\lambda_1\lambda_2=1/5760$. The original genus-one cotangent relation fixes the elliptic normalization from the three-point volume. The realization of these identities in the chosen curve model and virtual localization for the target remain geometric inputs. [Picard computation](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgePicardMoments.lean) · [Boundary restrictions](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgeNormalization.lean) · [Geometric vertex](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgeGeometricVertex.lean)

On the doubled strict line, the original GKM producer independently gives $-107/38720$ at $(x,y)=(11,3)$ for the bivalent graph with a central $\tau_3(E_2)$ insertion. Lean checks its signed field expression and the factor of two from interchanging the leaves. For the doubled exceptional curves, the native transport checker compares the individual factors, incidence and all graph symmetries across 318 fixed loci on three curves. [Strict-line graph](../../AxiomaticGW/GKM/Fixtures/StrictLineDoubleCoverChain.lean) · [Native transport checker](../../scripts/check_gkm_double_exceptional_transport.py)

The second Chern packet has a direct codimension-two certificate. Eleven of the fourteen original PPZ rows prove \(960\lambda_2=\xi_{\mathrm{dbl},*}1+4(\xi_{\mathrm{marked},*}1+\xi_{\mathrm{unmarked},*}1)\) in the seventeen-column presentation. The first term is the labeled double loop. The two mixed graphs put a self-gluing on opposite sides of the separating node. Multiplying the Picard relation by \(\lambda_1\) and restricting to the boundary gives twice the same \(\lambda_2\). Thus the source identification of the two Chern packets, the PPZ rows and the Hodge restrictions suffice for the one-marked square. The formula for the primitive cubic exceptional descendant uses this proof and integrates all six signed loci. Its equivariant value is \((x+y)/240\) on either first exceptional axis and \((y-2x)/240\) on the second axis of the two-point blowup. Each specializes to zero. [Second Chern certificate](../../AxiomaticGW/GKM/Fixtures/GenusTwoHodgeNormalizedPacket.lean) · [Six integrated loci](../../AxiomaticGW/GKM/Fixtures/ExceptionalCubicGeometricLoci.lean) · [Replayable query](../../environments/gkm-research-bl2-exceptional-cubic.lean)

### Surface covers and source vertices

For a cover of degree $d$, write $u=w/d$ for the outgoing tangent, $n$ for the transverse character, and $k=da$ for the pullback of the normal degree $a$. If $k\ge0$, the normal contribution is the reciprocal of $\prod_{j=0}^{k}(n-ju)$. If $k<0$, it is $\prod_{j=1}^{-k-1}(n+ju)$. Reversing the cover sends $(u,n)$ to $(-u,n-ku)$ and preserves the entire edge factor, including the tangent deformation. The two integral characters are independent on each of the twelve invariant curves of the fixed fans. This gives nonzero denominators over the original field for every covering degree. Sage independently evaluated every wall at one, two and three sheets. [Orientation and edge weights](../../AxiomaticGW/GKM/SurfaceLocalizationEdge.lean) · [Denominator proof](../../AxiomaticGW/GKM/SurfaceEdgeNonvanishing.lean) · [All three fans](../../AxiomaticGW/GKM/Fixtures/SurfaceEdgeReplay.lean)

At a stable rational vertex let \(D=n-3\), where \(n\) counts both marks and flags. Write \(d_i\) for the marked powers, \(r=D-\sum_i d_i\), \(u,v\) for the two tangent characters and \(w_s\) for the incident flag characters after division by each covering degree. When \(r\ge 0\) the complete source factor is

\[
  \frac{D!}{uv\,r!\prod_i d_i!}
  \left(\prod_s w_s^{-1}\right)
  \left(\sum_s w_s^{-1}\right)^r .
\]

Excess marked degree gives zero. The proof integrates the ordered marked and flag powers with the genus-zero string equation and three-point volume, then sums the flag profiles with the multinomial theorem. It also covers degree-zero contracted vertices with no flags. At \(u=2,v=3\), markings \((0,1)\) and flags \((2,3/2,1)\) give \(13/54\). [Vertex integral and closed formula](../../AxiomaticGW/GKM/RationalLocalizationVertex.lean) · [Mixed-cover and empty-flag tests](../../AxiomaticGWTest/GKM/RationalLocalizationVertex.lean)

At a stable elliptic vertex the two Hodge indices give four ordered pairs. The rational cotangent recursion handles \((0,0)\). One positive index gives \((n-1)!/(24\prod_i d_i!)\) in top degree from the raw nonseparating boundary. The two-positive-index term vanishes by the square of the elliptic Hodge class. For an unmarked end with one flag \(w\), summing all terms gives \(1/(24w^2)-(1/u+1/v)/(24w)\). This reduces to \(-1/(24uv)\) for an unramified flag \(w=u\). A cubic descendant on the opposite one-flag elliptic vertex exceeds its dimension and kills both elliptic splits of the primitive exceptional graph. [All marked powers](../../AxiomaticGW/GKM/EllipticHodgeEvaluation.lean) · [Signed flag expansion](../../AxiomaticGW/GKM/EllipticLocalizationVertex.lean) · [Exceptional endpoints](../../AxiomaticGW/GKM/Fixtures/ExceptionalEllipticVertex.lean)

The common genus-zero through genus-two evaluator takes its marking powers and oriented flag characters directly from the imported graph support. Distinct incident covers retain their own half-edge labels. The evaluator rejects vanishing denominators, including a balanced unstable node. On the doubled strict line it reconstructs all three vertices, both edges, the marked insertion and the order-two automorphism factor, giving the complete signed contribution of that locus. [Graph evaluator](../../AxiomaticGW/GKM/SurfaceLocalizationVertex.lean) · [Doubled strict-line replay](../../AxiomaticGW/GKM/Fixtures/StrictLineGraphVertices.lean)

The pinned producer exposes these factors on actual decorated stable maps. The following check compares the 36 multiple-cover edge values and five rational and three elliptic vertices on each target fan. It exercises unequal characters, multiple covers and excess marked degree, and checks the full curve coordinate of each graph. [Native comparison](../../scripts/check_gkm_stable_vertices.py)

```bash
sage -python scripts/check_gkm_stable_vertices.py --producer /path/to/gkm_localisation
lake build AxiomaticGWTest.GKM.SurfaceLocalizationEdge AxiomaticGWTest.GKM.RationalLocalizationVertex AxiomaticGWTest.GKM.EllipticHodgeEvaluation
```

## Checked mathematics and validation boundaries

`AxiomaticGW/GKM/FixedPointAlgebra.lean` constructs the actual commutative Frobenius algebra on fixed-point functions. Its trace is `sum_p a(p)/E_p`; nonzero Euler factors prove perfectness. Its inverse metric is derived from the same factors, and contraction recovers a state. No independent metric inverse or semisimplicity assertion is inserted as an assumption.

`AxiomaticGW/Linear/PairingTransport.lean` proves transport of a perfect metric and its canonical copairing along a linear equivalence. It proves invariance of two-slot, nonseparating, and separating contractions with arbitrary output modules. `AxiomaticGW/CohFT/Transport.lean` uses these results to construct `CohFT.comap`, proving the relabelling, flat-unit, normalization, and both gluing laws. Returning through the inverse equivalence preserves every cohomology-valued class.

`AxiomaticGW/GKM/StateSpaceTransport.lean` turns **Lean-proved** two-sided inverse restriction matrices into that equivalence. It proves the transported metric formula and both inverse-metric products. It transports multiplication as a bilinear map, with associativity, commutativity, unit, and Frobenius invariance. The coefficient vectors' existing pointwise multiplication is not installed as their surface product. A mixed-basis regression with distinct Euler factors exercises this distinction, a nonzero off-diagonal metric, and the existing full constant-target CohFT model.

`GKM/EquivariantCoefficients.lean` uses the genuine fraction field of `MvPolynomial (Fin 2) ℚ`. `Specializes` requires a representative with denominator nonzero at the ordinary origin. `Specializes.unique` proves independence of that representative, and `not_specializes_inverse` excludes a nonzero polynomial's reciprocal when the polynomial vanishes at zero. There is no evaluation homomorphism from the whole fraction field to ℚ.

`GKM/StateSpaceCertificate.lean` defines `Accepts request tables`, indexed by the independently held restrictions, Euler factors, tangent sums, unit label, and ordinary surface tables. Acceptance proves both basis inverses, Euler nonvanishing, weighted metric and inverse-metric formulas, every product coefficient, the unit, the first Chern coordinates, and regular ordinary comparisons. Its `metric_correct`, `product_correct`, and `unit_correct` theorems identify the actual transported algebra. `Fixtures/SurfaceFrames.lean` computes the requested ordinary data from the existing rational surface algebra. `Fixtures/SurfaceReplay.lean` separately proves every serialized denominator nonzero and proves acceptance for all three exported state tables: **216 product coefficients**, **50 metric entries**, and **50 inverse-metric entries**, with no Sage dependency or unchecked native decision.

The Python checker independently implements sparse polynomial arithmetic over `Fraction` and verifies rational-function identities by cross multiplication, without Sage's polynomial or matrix routines. This remains supplemental evidence for the complete bundle. The state-space exporter emits actual symbolic proofs against the fixed Lean requests; it does not treat preflight success as a proof. Nonzero polynomial evaluations are used only to certify denominator nonvanishing. If the initial point is a root, the exporter searches a degree-bounded exact grid for a nonvanishing witness, whose value is then checked by Lean. No symbolic equality is proved by sampling.

Ordinary metric and product comparisons apply to the complete expressions. Individual Euler reciprocals are allowed to have poles and are not specialized independently. Algebraic regularity and agreement with the ordinary surface model are now proved for the state tables; geometric identification of that model remains an input.

The localized algebra is not an ordinary graded GW state space over this field. For the plane, the certified pairing of `H` and `pt` is `-y`, which is nonzero, although their ordinary codimensions sum to three rather than the surface dimension two. The existing `GradedStateSpace.pairing_vanishes` cannot hold with those assignments over an ungraded coefficient field. Bare `CohFT` transport remains valid. Applying the ordinary GW dimension laws requires checked specialization of the full theory or an explicit treatment of equivariant coefficient degrees; no grading law is weakened to force a direct import.

The three classical state tables now have checked character degrees over the fraction field. For basis codimensions \(d_i\), the metric entries have degree \(d_i+d_j-2\), the inverse metric entries have degree \(2-d_i-d_j\), and each product coefficient has degree \(d_i+d_j-d_k\). Cramer's rule derives the degree of each inverse restriction entry from the forward table. A homogeneous function regular at the origin vanishes identically in negative degree and is constant in degree zero. These results concern the exchanged classical state algebra. The full equivariant CohFT still needs its geometric class and grading identifications. [Homogeneous fractions](../../AxiomaticGW/GKM/CharacterDegree.lean) · [State table proofs](../../AxiomaticGW/GKM/Fixtures/SurfaceCharacterDegrees.lean)

The nine initial query comparisons are, on every target, `<H>_(1,0)=-1/8` and `<tau_1(H)>_(2,0)=-1/960`, plus the plane line through two points, F1 fiber through one point, and an unmarked exceptional class on X2, each with value one. The constant seeds and exceptional value are independently specified from the existing Wennink input ledger; the producer's F1 benchmark specifies the fiber case. GKM Hodge calculations share admcycles dependencies, so this is not independent verification of those mathematical components. These are initial interoperability regressions, not the full fixed query manifest or positive-degree genus-two reconstruction.

`environments/gkm-input-checks.json` records the three-target checks. `environments/gkm-input-regressions.json` records **34 passing command-line cases**, including equivalent rational representatives and reversed edges, and rejection of altered geometry, tables, normal bundles, same-energy curve classes, requested queries, and claimed values. Mutations receive a fresh digest before checking.

`scripts/test_gkm_certificate.py` passes **eighteen state-certificate cases**: the default three-surface replay, two equivalent representatives, four controlled export rejections, and eleven kernel type rejections when an existing certificate is rebound to altered tables or requests. One equivalent representative is regular at zero but vanishes at the initial nonvanishing sample. The exporter also transports its nonvanishing proof through the ring identity used when denominator clearing changes its polynomial form. `environments/gkm-state-certificate-regressions.json` records the cases, proof hashes, sizes, timings, and the final independent recheck of that conversion. `environments/gkm-state-certificate-axioms.json` records eighteen key declarations, all using only standard Lean axioms.

`AxiomaticGWTest/GKM/SurfaceReplay.lean` consumes the certificates through the actual perfect pairing and bilinear product, testing the complete metric, exceptional self-intersection sign, distinct exceptional classes, the nonzero equivariant `H`/`pt` pairing, and an individual Euler pole. Full build, test, and lint passed; only the pre-existing private-module warning in `AxiomaticGWTest/Basic.lean` remains.

The curve exporter suite passes **24 cases**: four kernel replays for the baseline, reversed edges, reordered edge lists, and exchanged tangent-branch order; fourteen controlled export rejections; and six kernel claim-binding rejections. `AxiomaticGWTest/GKM/CurveReplay.lean` also proves non-acceptance of five concrete corruptions, rather than only testing failed proof reuse, including a state Euler request inconsistent with the fan. The two exceptional classes used in its corruption example have equal energy but distinct transported lattice vectors. `environments/gkm-curve-certificate-regressions.json` pins the exact sources and proof hashes; `environments/gkm-curve-certificate-axioms.json` records eleven new declarations using only standard Lean axioms. The default proof is 17,848 bytes and took about twenty-two seconds for standalone replay in this run. These are target-data replay timings, not GW reconstruction timings.

## Three-marked genus-zero descendant replay

The [proved evaluator](../../AxiomaticGW/Surfaces/ThreePointDescendants.lean) reconstructs arbitrary three-point descendants from the finite genus-zero seeds under the named geometric comparison inputs. The [held suite](../../AxiomaticGW/Surfaces/Fixtures/ThreePointDescendants.lean) contains 27 cases across the three surfaces. Native exploration calls the producer's three-point integration directly, without a copy of the Lean descendant recurrence. It retains exact equivariant fractions and complete ordered insertion requests. Ordinary specialization is checked by exact Python arithmetic; the [Lean replay](../../AxiomaticGW/GKM/Fixtures/ThreePointDescendantReplay.lean) checks each incoming value against the proved evaluator at that value's actual full class, powers and labels.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/gkm_three_point_descendants.py explore \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-threepoint.json
python3 scripts/gkm_three_point_descendants.py replay environments/gkm-three-point-descendants.json \
  --output AxiomaticGW/GKM/Fixtures/ThreePointDescendantReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.ThreePointDescendantReplay
python3 scripts/test_gkm_three_point_descendants.py
```

Two fresh-cache native runs are byte-identical. The seven offline tests include a fresh positive kernel control and three coherent false claims, each with a separate kernel counterexample: zeroing a nonzero value, exchanging insertion requests, and exchanging equal-energy exceptional classes. Exact fraction coherence alone passes preflight in these corruptions and does not constitute acceptance. The [validation manifest](../../environments/mixed-ancestor-reduction-validation.json) records proof assumptions, timings, source pins and remaining obligations. These cases do not certify the producer's localization derivation or import a semisimple CohFT, and they do not replace the fixed genus-two application suites.

## Genus-zero descendant replay at all arities

The [full evaluator](../../AxiomaticGW/Surfaces/GenusZeroFullDescendants.lean) now reconstructs every genus-zero query on the original geometric domain from the finite seeds and explicit geometric inputs. Its stable sector uses the proved psi-boundary ancestor recursion; positive-degree unstable arities use the earlier terminating anticanonical adapter with a constructed state callback. The [additional held suite](../../AxiomaticGW/Surfaces/Fixtures/GenusZeroDescendants.lean) has 34 requests: 12 on P², 10 on F₁ and 12 on Bl₂P², at arities 0, 1, 2, 4, 5 and 6. It includes degree-zero psi multinomials, repeated states, negative and fractional values, distinct exceptional classes with equal energy, and empty positive-degree requests.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/gkm_genus_zero_descendants.py explore \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-genus-zero.json
python3 scripts/gkm_genus_zero_descendants.py replay environments/gkm-genus-zero-descendants.json \
  --output AxiomaticGW/GKM/Fixtures/GenusZeroDescendantReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.GenusZeroDescendantReplay
python3 -m unittest discover -s scripts -p 'test_gkm_*descendants.py' -v
```

The common explorer keeps the old three-point interface and adds explicitly parameterized request families; each call uses the actual request's marking count. Native GKM never calls the Lean recursion. Both paths share the fixed target state/class conventions and underlying geometric normalizations. Exact Python preflight checks the retained equivariant fractions and their regular ordinary specialization. The [Lean replay](../../AxiomaticGW/GKM/Fixtures/GenusZeroDescendantReplay.lean) separately checks every ordinary claim and full request against the proved evaluator. Numerical agreement does not certify localization geometry or import CohFT classes.

The [validation manifest](../../environments/genus-zero-descendant-validation.json) records the fresh-cache comparison, all-arity kernel checks and four coherent false-claim tests: replacing a nonzero value by zero, exchanging distinct psi monomials, exchanging unstable insertion requests and exchanging equal-energy exceptional classes. Each corruption passes rational-function coherence and has a separate kernel counterexample. The original three-point tests are also retained. This extends the shared regression corpus; it does not reduce the fixed genus-two or semisimple compatibility gates.

## Genus-one descendant replay at all arities

The [elliptic evaluator](../../AxiomaticGW/Surfaces/GenusOneDescendants.lean) constructs all descendants from the original WDVV/Getzler/psi relations, finite seeds and explicit geometry. The [held suite](../../AxiomaticGW/Surfaces/Fixtures/GenusOneDescendants.lean) contains 41 requests: 14 plane, 12 one-blowup and 15 two-blowup cases, at arities 0, 1, 2, 3 and 4. All 34 nonzero values are fractional, including fourteen negative answers. The seven zeros remain in the coverage requirement.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/gkm_genus_one_descendants.py explore \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-genus-one.json
python3 scripts/gkm_genus_one_descendants.py replay environments/gkm-genus-one-descendants.json \
  --output AxiomaticGW/GKM/Fixtures/GenusOneDescendantReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.GenusOneDescendantReplay
python3 -m unittest discover -s scripts -p 'test_gkm_*descendants.py' -v
```

The common transport now accepts an explicit genus, preserving genus zero as its existing default. Both runs use the pinned producer, fresh ephemeral caches and disabled online lookup. The reports agree byte for byte. Exact equivariant fraction and ordinary specialization checks remain Python preflight; the incoming ordinary numbers are then separately certified by Lean against their full query. No localization recursion is copied into the exporter.

For a concrete offline research query, import `AxiomaticGW.Surfaces.GenusOneDescendants` and replay the conic descendant:

```lean
open AxiomaticGW
example : SurfaceGenusOne.queryValue? (X := .plane)
    ⟨1, ![2], [⟨.point, 5⟩]⟩ = some (1/32) := by decide +kernel
```

`SurfaceGenusOne.queryValue?_eq_checkedEval` identifies that number with the actual invariant under the documented finite seeds and geometric inputs. The [consumer regression](../../AxiomaticGWTest/Surfaces/GenusOneDescendants.lean) supplies the actual exported WDVV, Getzler and elliptic psi presentations to this theorem. The [validation manifest](../../environments/genus-one-descendant-validation.json) records kernel rejection of six coherent corruptions: a false zero, doubled raw-loop factor, substitution of an ancestor for a descendant, exceptional sign reversal, exchanged marking multiplicities and exchanged equal-energy classes. Every rejection has a fresh positive control and a separately proved counterexample.

The two numerical implementations share geometric normalizations and intersection-theoretic foundations, including the producer's admcycles inputs. Agreement is therefore a useful comparison with an independently implemented computation, not independent verification of all mathematics. Full semisimple CohFT import and every fixed genus-two gate remain mandatory.

## Genus-two degree-zero descendant certificates

The [one-point ancestor evaluator](../../AxiomaticGW/Surfaces/GenusTwoOnePointAncestors.lean) derives the three constants $7/640$, $7/720$ and $49/5760$ for the insertion $\bar\psi_1^2\,1$ at class zero, in target order X0, X1, X2. They are outputs of the decorated boundary contraction, not new seeds. The [native report](../../environments/gkm-genus-two-degree-zero.json) records the same values from `StableMapsGKM.integrate(2,1,...)`, together with exact equivariant expressions and unchanged producer pins. Two fresh runs with online lookup disabled produced identical bytes.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/gkm_genus_two_degree_zero.py explore \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-genus-two-zero.json
python3 scripts/gkm_genus_two_degree_zero.py check environments/gkm-genus-two-degree-zero.json
python3 -B scripts/gkm_genus_two_degree_zero.py replay environments/gkm-genus-two-degree-zero.json \
  --output AxiomaticGW/GKM/Fixtures/GenusTwoDegreeZeroReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.GenusTwoDegreeZeroReplay
lake build AxiomaticGWTest.Surfaces.GenusTwoDegreeZeroDescendants
python3 -B scripts/test_gkm_genus_two_degree_zero.py -v
```

The [degree-zero comparison](../../AxiomaticGW/GW/Descendants/DegreeZeroComparison.lean) now proves that every mixed invariant in class zero equals its ancestor with the two cotangent powers added at each marking. The proof uses the primitive rational-tail geometry, emptiness of positive tail splittings of zero and induction on the total stable-map power. It applies to every finite stable marking set. No calibration values or final comparison identity are assumed.

The [query consumer](../../AxiomaticGW/Surfaces/GenusTwoDegreeZeroDescendants.lean) composes that theorem with the existing one-point algorithm. Its final `degreeZeroOnePointQueryValue?_sound` concludes the actual `SurfaceQuery.checkedEval` equality from the original low-genus seeds, four relation presentations and named geometric inputs. It covers degree-zero genus-two one-point powers at least two; unsupported sectors return `none`. The [replay](../../AxiomaticGW/GKM/Fixtures/GenusTwoDegreeZeroReplay.lean) now kernel-checks all three complete incoming requests and ordinary values. Thus each target has a certified nonzero shared descendant case, with the geometric hypotheses retained and no genus-two value added as a seed.

The Python `check` command remains a numerical diagnostic. `replay` emits the actual proof obligations; `replay --cached` reuses the accepted fixture only after Lean checks both the full incoming requests and values. The five regression methods include a positive binding control, eight malformed request/provenance changes, a duplicate JSON key, coherent false zeros and eight actual kernel rejections: three false values and altered genus, class, power, state or arity. Both computations share target conventions and intersection-theoretic foundations, including admcycles/Hodge inputs. These certificates prove the ordinary descendant claims under the stated inputs; symbolic localization derivations, ordinary-specialization geometry, actual CohFT classes and the full interoperability gate remain open. See the [descendant validation record](../../environments/genus-two-degree-zero-descendant-validation.json) and the [earlier ancestor audit](../../environments/genus-two-one-point-ancestor-validation.json).

## Full BP equation and the class-valued bridge

The [BP GW consumer](../../AxiomaticGW/Tautological/BelorousskiPandharipandeGW.lean) is formulated over an arbitrary commutative rational algebra and the existing full effective curve monoid. It uses an actual class-valued GW theory, primitive realization and cotangent/gluing laws, and original 3-spin row validity. Its exact twenty-diagram equation preserves all curve splittings and six marking assignments. The [Sage exchange](../../environments/belorousski-pandharipande.json) supplies relation-search data; its [Lean replay](../../AxiomaticGW/Tautological/Fixtures/BelorousskiPandharipandeReplay.lean) checks the incoming graphs, coefficients, normalization and operation provenance against the held published equation.

This interface is available to the required semisimple CohFT bridge, but this step does not import or identify a GKM CohFT class. Full coefficient grading, denominator nonvanishing, reconstruction-action hypotheses where used, descendant–ancestor comparison and ordinary specialization remain required. There are no new GKM numerical claims in this BP step; the producer checkout is unchanged. See the [validation record](../../environments/belorousski-pandharipande-validation.json).

## Genus-two plane line comparison

The [native report](../../environments/gkm-plane-genus-two-line.json) records the pinned producer's exact evaluations of $\langle\mathrm{pt}^4\rangle_{2,1}$, $\langle\tau_1(H)\mathrm{pt}^3\rangle_{2,1}$ and $\langle\tau_1(\mathrm{pt})\mathrm{pt}^2\rangle_{2,1}$. All three are zero. The run uses a fresh temporary cache and disables online lookup. Full ordered requests, exact equivariant fractions, producer digests and environment versions are retained.

The [generated replay](../../AxiomaticGW/GKM/Fixtures/PlaneGenusTwoLineReplay.lean) binds each ordinary value to the complete canonical plane query and the finite BP reconstruction table. The native comparison, kernel replay and corruption tests pass. With the full request held fixed, Lean rejects a false ordinary value even when its equivariant fraction has been changed consistently; eight further request/provenance corruptions are rejected before replay. Python checks exact equivariant specialization separately. This is not a proof of the producer's localization derivation or an import of CohFT classes. The two implementations share geometric normalizations and intersection-theoretic foundations.

```bash
conda run --no-capture-output -n axiomatic-gw-sage python scripts/gkm_plane_genus_two.py explore \
  --producer /Users/jma/Documents/gitlab/gkm_localisation --output /tmp/gkm-plane-genus-two.json
python3 -B scripts/gkm_plane_genus_two.py replay environments/gkm-plane-genus-two-line.json \
  --output AxiomaticGW/GKM/Fixtures/PlaneGenusTwoLineReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.PlaneGenusTwoLineReplay
python3 -B scripts/test_gkm_plane_genus_two.py
```

These three zeros cover only the line requests. They do not satisfy the required nonzero genus-two shared descendant on each of X0--X2, the full fixed benchmark suite or the class-valued semisimple bridge.

## Certified plane few-marking suite

The fixed plane bound gives 48 ordered genus-two descendant requests: three with one marking and 45 with two. The [held manifest](../../environments/genus-two-plane-few-markings-requests.json) is determined only by the benchmark bounds and signed virtual dimension. [Lean coverage](../../AxiomaticGW/Surfaces/Fixtures/GenusTwoPlaneFewMarkingRequests.lean) proves its equality with the complete mathematical domain and rejects duplicate requests through injectivity.

The pinned native producer computed [all 48 candidates](../../environments/gkm-plane-genus-two-few-markings.json), with exact equivariant fractions and ordinary values. Preflight checks the full requests, provenance and specialization; eleven request/provenance/coefficient corruptions are rejected. The separate Lean executable `lake exe planeGenusTwoFewMarkings` evaluates the original descendant algorithm using its accepted degree-one canonical table. Its [complete native run](../../environments/genus-two-plane-few-markings-native.json) finished successfully, and all 48 exact requests and values match the GKM report. Nine additional corruptions of the Lean report are rejected. Complete numerical agreement is now complemented by successful 48-query kernel replay; these remain distinct forms of evidence.

`python3 scripts/gkm_plane_few_markings.py frame` generates the held request source; `replay` generates the numerical proof source; `compare` requires full, duplicate-free exact agreement with the separate Lean report. Candidate generation still does not import CohFT classes or certify the producer's localization derivation. Shared admcycles and intersection-theoretic dependencies remain explicit.

The optional split export keeps the expensive numerical proofs separate from final table acceptance:

```bash
python3 -B scripts/gkm_plane_few_markings.py replay \
  environments/gkm-plane-genus-two-few-markings.json \
  --output AxiomaticGW/GKM/Fixtures/PlaneGenusTwoFewMarkingsReplay.lean \
  --split-computation --check
lake build AxiomaticGW.GKM.Fixtures.PlaneGenusTwoFewMarkingsReplay
```

The data module preserves the complete incoming requests and values. Four arithmetic sectors cover indices 0--2, 3--20, 21--35 and 36--47, respectively. They compute against an explicit canonical candidate table, without assuming its acceptance. The final assembly proves that this table is exactly `GenusTwoPlaneLine.values` and uses the existing canonical-table acceptance theorem to recover the original descendant algorithm. Thus an arithmetic sector alone is not a certified geometric answer, and an unfinished sector cannot be replaced by additional seed values. The original direct exporter and the `bind` interface remain available. All four sectors and final 48-query acceptance now pass. The one-marked sector checks `1/128`, `-1/960` and `-1/240`. The two-marked sectors reuse 291 certified component values, all 39 original ancestor equations and the complete mixed expansions, retaining the same public statements and canonical data.

The [one-point consumer](../../AxiomaticGWTest/GKM/PlaneGenusTwoOnePoint.lean) now composes the three checked arithmetic values with the accepted canonical table. It proves the original `planeQueryValue?` answers for the full requests `tau_5(1)`, `tau_4(H)` and `tau_3(pt)` in plane degree one. Its build passes. Their geometric interpretation uses the existing `planeQueryValue?_eq_checkedEval` and its unchanged named inputs and three seeds. These are certified nonzero ordinary descendants on X0. The degree-zero replay above also certifies a shared nonzero descendant on X1 and X2. Their positive-degree genus-two reconstruction, complete numerical suites and actual CohFT bridge remain required.

The `bind` command generates a shorter incoming-claim proof using the complete checked 48-value fixture. It checks both the full query and exact value before reusing that fixture's theorem. This path now passes for all 48 claims and rejects a coherently forged ordinary value. A separate kernel proof verifies that the forged value differs from the held value, independently of the rejection diagnostic. All six exchange test methods pass. See the [component replay validation](../../environments/genus-two-plane-component-replay-validation.json) and [public lookup](../../AxiomaticGW/Surfaces/PlaneGenusTwoFewMarkingBenchmarks.lean). This certifies ordinary descendant claims under the original inputs, without asserting geometric validity of the producer's localization calculation or importing CohFT classes.

The [full three-target request manifest](../../environments/genus-two-few-markings-requests.json) freezes 5,199 requests before blowup values are computed: 48 for X0, 656 for X1 and 4,495 for X2. `python3 scripts/genus_two_few_marking_requests.py --output environments/genus-two-few-markings-requests.json --check` checks deterministic regeneration. Its X0 subset is identical to the existing plane manifest. The [general Lean domain](../../AxiomaticGW/Surfaces/GenusTwoFewMarkings.lean) proves coverage against the original benchmark predicate on every target. Python manifest checks additionally retain complete curve coordinates and verify the classwise marking counts. This request inventory does not certify numerical answers or imported CohFT classes.

## Raw Hodge candidate expressions and exact regrouping

The [frozen raw packet](../../environments/admcycles-hodge-strata-candidates.json) contains nine ordered lambda-index products on the full stable genus-two, one-marked locus, extracted from pinned Sage 10.9/admcycles 1.4 raw decorated strata. All 553 nonzero source occurrences and 45 explicit degree components remain, including zeros. The [decoder](../../AxiomaticGW/GKM/Fixtures/AdmcyclesHodgeStrataCandidates.lean) checks 61 incidence presentations and 373 decorated encodings, using exact rational coefficients, all kappa powers at indices 1 through 4, leg and node psi, ordered branches and the marking map from source label 1 to `Fin 1` index 0. No extra automorphism divisor or tautological relation quotient is introduced.

The two mixed source products have 122 and 108 terms. The [fixed isomorphism witness](../../environments/admcycles-hodge-strata-isomorphism-witness.json) retains every occurrence. Its [Lean replay](../../AxiomaticGW/GKM/Fixtures/AdmcyclesHodgeStrataIsomorphisms.lean) checks 111 decorated-graph identifications, regroups both actual coordinate vectors into 44 columns, and proves `raw12Degree3 = raw21Degree3` in the free strata module. The equality is consequently preserved by any given rational linear realization. This proves consistency of these two fixed expressions; it does not identify them with Hodge classes or construct a general geometric product.

The two offline proof exporters verify their helper source pins before execution. A fresh pinned Sage run of the portable raw exporter passes in 4.747 seconds. Its complete packet agrees with the frozen original except for the recorded exporter digest; all 553 occurrences and 45 components are unchanged. The two upstream `Algebras` deprecation warnings are retained in the record, and the frozen provenance is preserved. Pure offline tests reproduce both sets of Lean sources byte-for-byte and reject corrupted coefficients, graph decorations, permutations, branch maps, occurrence lists and source bindings:

```bash
python3 scripts/test_admcycles_hodge_certificate.py
python3 scripts/test_admcycles_hodge_isomorphisms.py
lake build AxiomaticGW.GKM.Fixtures.AdmcyclesHodgeStrataCandidates AxiomaticGWTest.GKM.AdmcyclesHodgeStrataCandidates
lake build AxiomaticGW.GKM.Fixtures.AdmcyclesHodgeStrataIsomorphisms AxiomaticGWTest.GKM.AdmcyclesHodgeStrataIsomorphisms
```

The 28 Python tests and targeted public builds pass; all 651 audited declarations use only standard Lean axioms. The [validation record](../../environments/admcycles-hodge-strata-validation.json) preserves exact commands, source pins, the two recovered build-wrapper failures, and the absence of saved original Python console logs. Full-project build/test/lint remains pending at this checkpoint. No geometric hypotheses, numerical seeds, global simp rules or instances were added. Hodge-bundle/GRR identification, product and constant-map virtual Euler compatibility, equivariant grading and ordinary comparison, and an actual semisimple GKM CohFT remain required. These representatives do not yet supply geometric GKM class inputs.

## Scalar normalization of the complete candidate assembly

The [assembly](../../AxiomaticGW/GKM/AdmcyclesHodgeStrataNormalization.lean) retains every one of the 45 decoded raw components before realization and projection. Existing graded linearity implies that positive-degree components have zero connected degree-zero projection. The source `(0,0)` component is checked against the existing fundamental stratum; its realization is explicitly required to equal one (`hfund`). The scalar of the complete assembly is then `∑ p, coeff p 0 0`.

The theorem `scalar_assembly_eq_tft` derives agreement with the canonical genus-two, one-marked unit correlator under `h00`, the equality of each supplied `(0,0)` coefficient and Euler weight. Its [generic targeted build and 18-result audit](../../environments/admcycles-hodge-normalization-validation.json) pass. The subsequent [complete coefficient replay](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroFullCoefficientReplay.lean) accepts all 108 actual numerator/denominator pairs from the [compact packet](../../environments/gkm-degree-zero-hodge-strata-factored-candidate.json), retaining the 540 component references. It uses the existing exact two-variable fraction field and proves every denominator nonzero. The [twelve-entry replay](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroCoefficientReplay.lean) binds full zero curve classes, fixed-point indices and cones, both ordered tangent characters, unit restrictions and actual `(0,0)` coefficients to the existing accepted target fixtures. Its Euler-unit identities discharge `h00` for all three concrete targets; `D`, `A` and the explicit `hfund` remain.

The four integrated targets build, all 18 Python tests pass, and all 57 audited declarations use only standard Lean axioms. The [durable coefficient record](../../environments/gkm-hodge-coefficients-validation.json) embeds commands, logs, source pins, source-binding review and the repaired development runs. The portable exporters check helper pins before execution; historical producer paths remain inert packet provenance. Tests preserve every coefficient, reject malformed pair/component/source metadata, and confirm byte-identical replay. They expressly retain positive coefficient changes before projection: the scalar theorem does not certify their geometric meaning or identify the full class.

```bash
python3 scripts/test_gkm_hodge_c00.py
python3 scripts/test_gkm_hodge_coefficients.py
lake build AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroCoefficientReplay AxiomaticGWTest.GKM.HodgeDegreeZeroCoefficientReplay AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroFullCoefficientReplay AxiomaticGWTest.GKM.HodgeDegreeZeroFullCoefficientReplay
```

The [ordered coefficient formula](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroCoefficientFormula.lean) now proves every actual coefficient identity

\[
c_{p,a,b}=\frac{(-1)^{a+b}w_{p,0}^{2-a}w_{p,1}^{2-b}}{w_{p,0}w_{p,1}},\qquad a,b\in\{0,1,2\}.
\]

The indices retain the producer's branch order: `a` belongs to tangent 0 and `b` to tangent 1. The denominator is nonzero because its already checked Euler weight is a unit. With formal symbols $L_1,L_2$ and $L_0=1$, the complete nine-term polynomial is exactly

\[
\sum_{a,b}c_{p,a,b}L_aL_b=
\frac{(w_{p,0}^2-w_{p,0}L_1+L_2)(w_{p,1}^2-w_{p,1}L_1+L_2)}{w_{p,0}w_{p,1}}.
\]

All 108 ordered identities are checked before collecting formal monomials. Nine offline tests and the 16-result integrated axiom audit pass; the [formula validation record](../../environments/gkm-hodge-coefficient-formula-validation.json) retains source conventions, exact commands/logs, helper pins, the repaired finite-index proof failure, and the consumer formatting warnings. Run `python3 scripts/test_gkm_hodge_coefficient_formula.py` to repeat the portable source/order checks. This formal polynomial equality does not identify the raw strata products with Hodge-bundle Chern classes or a GW class.

The [complete-sum regularity replay](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroRegularity.lean) now proves cancellation of every pole in the complete formal polynomial sum. All 108 ordered coefficients enter the sum, and the six collected monomial coefficients are checked separately for each target. Put $Q=x^2-xy+y^2$. The explicit lifts over $\mathbb Q[x,y]$ and their zero-character images are:

| Target | Regular polynomial lift | Ordinary formal polynomial |
| --- | --- | --- |
| P² | $Q+3L_1^2+3L_2$ | $3L_1^2+3L_2$ |
| F₁ | $4L_1^2$ | $4L_1^2$ |
| Bl₂P² | $-Q+5L_1^2-3L_2$ | $5L_1^2-3L_2$ |

For each row, `map_embed_regularLift` identifies the lift's coefficientwise image in the existing fraction field with `completePolynomial`, the sum of all actual fixed-point polynomials. `map_atZero_regularLift` specializes only the lift's polynomial torus-character coefficients. There is no map from the full fraction field to the rationals, and no individual pole is specialized. The formal variables $L_1,L_2$ remain independent; no geometric Hodge or Mumford relation is assumed.

The [regularity validation record](../../environments/gkm-hodge-regularity-validation.json) contains the warning-free actual two-target build, eight portable checks, all 28 standard-only axiom results and both failed development probes. Run `python3 scripts/test_gkm_hodge_regularity.py` and `lake build AxiomaticGW.GKM.Fixtures.HodgeDegreeZeroRegularity AxiomaticGWTest.GKM.HodgeDegreeZeroRegularity` to repeat the source-preservation and compilation checks.

The [raw assembly bridge](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroRawAssembly.lean) now transports these complete coefficient sums through the actual 45-component class. Write U = `A.map raw00Degree0`, V = `A.map raw11Degree2` and W = `A.map raw02Degree2`. The complete candidates are Q·U + 3V + 3W for P², 4V for F₁ and −Q·U + 5V − 3W for Bl₂P². These are equalities of the full assembled class, proved by module linearity, explicit empty-component reduction and the accepted raw mixed-pair graph isomorphisms. Only the existing realization `A` is required; `D`, `hfund` and multiplication compatibility are not premises. In particular, V is not replaced by a square of a single-factor image.

The [raw assembly validation record](../../environments/gkm-hodge-raw-assembly-validation.json) retains the warning-free actual build, ten standard-only public audits, exact source/data pins and proof-development history. The subsequent [repository checkpoint](../../environments/genus-two-blowup-reconstruction-validation.json) includes its public umbrella export in the successful 3,018-job default build; lint remains open. The raw assembly still carries stable-curve codimension over the coefficient field. Total equivariant grading, geometric ordinary comparison, identification of raw products with geometric Hodge classes, Hodge/GRR, virtual Euler/stabilization and an actual semisimple CohFT remain required.

## Exact raw degree-two reduction and the geometric input boundary

The [degree-two raw certificate](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeTwoRawRelation.lean) retains all 28 `(1,1)` and 16 `(0,2)` occurrences. Its checked graph bijections and rational regrouping establish `raw11Degree2 = (2 : ℚ) • raw02Degree2` in the free strata module. Combined with the complete raw assembly bridge, this gives Q·A(raw₀₀) + 9·A(raw₀₂), 8·A(raw₀₂), and −Q·A(raw₀₀) + 7·A(raw₀₂) for P², F₁ and Bl₂P². All 46 actual public audits and eleven portable tests pass; exact source pins, complete logs, the original consumer failure and the then-pending umbrella export are in the [validation record](../../environments/gkm-hodge-degree-two-validation.json). The subsequent default build includes that export; the current lint gate remains open. No geometric Mumford relation or multiplicative realization premise is used.

The [existing realization](../../AxiomaticGW/Tautological/StrataRealization.lean) has only a rational linear map and `map_basis_degree`. It does not imply that the fundamental class maps to one, preserve products, or interpret κ decorations. [PsiClasses.kappa](../../AxiomaticGW/CohFT/Tautological.lean) already defines κ as the pushforward of an extra ψ power. [map_mulLegPsi](../../AxiomaticGW/Tautological/LegPsiRealization.lean), [map_stratum_eq_classValue](../../AxiomaticGW/Tautological/GluingForgetful.lean) and [map_decoratedStratum_eq_classValue](../../AxiomaticGW/Tautological/DecoratedGluingRealization.lean) derive ψ/gluing interpretation under their named compatibility laws, but the decorated gluing syntax includes no κ constructor. [CertifiedStrataProduct](../../AxiomaticGW/Tautological/StrataAlgebra.lean) remains an algebraic contract, not an implemented geometric excess-intersection product.

The [degree-one realization](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeOneRealization.lean) now proves the image of the actual five-term expression: −ψ/12 + κ₁/12 plus three ordered raw boundary terms of coefficient 1/24. It checks all five graph bindings and uses the [positive κ generator law](../../AxiomaticGW/Tautological/KappaRealization.lean), independently stated before psi identification, together with the existing primitive psi/gluing laws. The [targeted record](../../environments/gkm-hodge-degree-one-realization-validation.json) includes fourteen standard-only public audits and tests distinguishing the forgotten marking and the kappa decoration. This proves the conditional interpretation; actual geometric satisfaction of the κ/forgetful law and the boundary common-refinement/excess rules for the finite square remain required. Assuming the requested raw product equality would not establish those rules. Identifying the resulting class with Hodge Chern classes further requires the GRR statement and the Chern-character identities in [Mumford, §5](https://www.dam.brown.edu/people/mumford/alg_geom/papers/1983b--EnumGeomModuli-NC.pdf), with the pointed log-κ and raw ordered-node normalizations checked. The present finite raw equality itself proves none of those geometric inputs.

The [node-normal operation](../../AxiomaticGW/Tautological/NonseparatingNodeNormal.lean) now constructs the raw pushforward of the negative sum of the two distinguished source psi decorations, with codimension shift two. The [packet binding](../../AxiomaticGW/GKM/Fixtures/HodgeNodeNormal.lean) preserves actual positions 3 and 4, graphs `rawGraph23` and `rawGraph9`, and both coefficients −1/288. Existing psi/gluing laws and explicit corolla normalization give its conditional realized formula. The [actual record](../../environments/gkm-hodge-node-normal-validation.json) contains three warning-free builds, seventeen standard-only audits and the 53-source lexical import closure. This is the constructed normal expression, not the full boundary square: the pull-push formula must still account for all common refinements, edge identifications and multiplicities before it can justify the requested product or a Hodge interpretation.

The [finite common-refinement classification](../../AxiomaticGW/GKM/Fixtures/LoopSquareRefinements.lean) now covers every generic ordered pair contracting to the actual marked loop, including explicit flag and marking compatibility and connected contracted fibres. The orbit counts 2, 1 and 4 give the [constructed five-slot identity](../../AxiomaticGW/GKM/Fixtures/LoopSquarePacketBinding.lean) at original positions 3, 4, 18, 21 and 23. The [repository validation](../../environments/gkm-loop-square-refinements-validation.json) records sixteen warning-free builds and 48 exact standard-only audits. These finite results still require geometric identification of the fibre-product components and their excess classes before they imply a boundary product or Hodge/CohFT interpretation.

The [explicit gluing descriptions](../../AxiomaticGW/GKM/Fixtures/LoopSquareGluing.lean) now bind the actual double-loop and both ordered parallel constructions to the frozen packet graphs. Existing primitive realization laws give the image of their constructed five-slot combination with explicit compatibility and fundamental normalization. The [actual record](../../environments/gkm-loop-square-gluing-validation.json) verifies two targets and sixteen standard-only audits. No geometric boundary product or excess-intersection comparison has been added as either an input or a conclusion.

The [external-psi consumer](../../AxiomaticGW/GKM/Fixtures/HodgeExternalPsi.lean) now identifies exactly original positions 0, 1, 2, 9 and 15 of the 28-column degree-two packet with the external-psi operation on the five degree-one columns. The square coefficient occurs once and the mixed coefficients twice. Primitive psi compatibility realizes this constructed portion; an explicit 23-occurrence remainder prevents it from being presented as a complete square or geometric Hodge theorem. Its fourteen actual audits are recorded in the [consolidated checkpoint](../../environments/research-reconstruction-checkpoint-validation.json).

The [loop-kappa consumer](../../AxiomaticGW/GKM/Fixtures/HodgeKappaLoopProduct.lean) and [separating-kappa consumer](../../AxiomaticGW/GKM/Fixtures/HodgeKappaSeparatingProduct.lean) now bind actual positions 10–14 under explicit covariant forget/glue composition laws. The new hypotheses quantify over arbitrary source classes; their consequences retain every kappa index and the ordered component conventions. The [actual checkpoint](../../environments/reconstruction-checkpoint130-validation.json) audits the conditional theorems without adding Lean axioms. It does not construct a geometric model of these hypotheses or identify a complete Hodge product or imported CohFT.

A class interpretation of this genus-two unit expression is also distinct from a producer semisimple CohFT. The current producer numerically integrates Hodge/ψ expressions; [state-space transport](../../AxiomaticGW/GKM/StateSpaceTransport.lean) and [CohFT transport](../../AxiomaticGW/CohFT/Transport.lean) consume an existing class-valued theory. An actual comparison still needs class expressions or a justified reconstruction action with all-genus unit/gluing laws, plus the constant-map virtual Euler/stabilization identification. The contracted-vertex Hodge factor in [Graber–Pandharipande, §4](https://arxiv.org/pdf/alg-geom/9708001) supplies the mathematical convention to formalize, not an already accepted localization theorem for these targets.

## Current ordinary validation and structural reuse

The [repository validation checkpoint](../../environments/genus-two-blowup-reconstruction-validation.json) records successful default builds (3,013 jobs, then 3,018 after the five public exports) and a successful configured test run with 52 inherited warnings. Lint failed on 216 classified findings: 153 serialized-name reports, 60 literal identity-witness reports and three missing documentation reports. These are the actual command outcomes; the default build does not include every isolated or newly copied fixture.

The [ordinary F₁ relabelling consumer](../../AxiomaticGW/Surfaces/Fixtures/BlowupF1RootRelabel.lean) now proves equal contractions for original rows 122, 141 and 156 from their unchanged decorated core and actual transported HEEE assignment. Original weighted rows keep the coefficient ratio 7054/12777. The [three-file actual record](../../environments/gkm-f1-root-relabel-validation.json) includes production/test builds and fourteen standard-only audits; numerical-consumer/cache integration and the staged 414-transfer extension remain separate. This improves replay of the existing ordinary reconstruction without importing GKM CohFT classes or proving the outstanding geometric comparisons.

The [ordinary zero-row replay](../../environments/genus-two-f1-root-zero-rows-validation.json) now kernel-checks every zero coordinate and required source genus guard for original indices 0–120, preserving all 815 positions. It has 269 prefix audits plus a generic left-zero lemma and one original row-123 slot audit. These are zeros of the existing guarded contraction and that single dimension-zero slot, with no full row-123/124/125 or full-constant claim. The portable [record checker](../../scripts/check_node_zero_records.py) verifies the embedded actual evidence and canonical source/import closure without reopening temporary files. This numerical replay step does not supply class-valued GKM input or the missing geometric product/comparison laws.

The [subsequent actual cache replay](../../environments/genus-two-f1-actual-cache-validation.json) verifies 235 repository targets and 2,505 exact standard-only audits, including the full 722-component cache and complete original weighted rows 123–125. Their values are 161/38880, −745/50544 and zero, with all 37 root slots checked. The [portable checker](../../scripts/check_f1_actual_numeric_record.py) binds the 582-source import closure, preserves both RSS regimes and the failed attempt, and verifies compressed full logs without reopening temporary evidence. This is ordinary guarded-contraction evidence; the full 815-term contraction and the class-valued semisimple CohFT bridge remain outside this record.

The [full structural-transfer replay](../../environments/genus-two-f1-structural-transfers-validation.json) is now accepted in the actual repository: all seventeen targets and 2,275 exact audits pass for the 414 original coefficient-ratio identities. The source binding preserves decorated cores and transported HEEE assignments and uses no numerical coincidence or new geometric hypothesis. The [portable checker](../../scripts/check_f1_actual_transfers_record.py) verifies all source pins and the unchanged 51-warning multiset in each of 34 complete logs. Representative values, the original Fin 815 sum and class-valued semisimple CohFT interpretation remain distinct acceptance obligations.

For ordinary numerical replay, the [equivalent left-first root evaluation](../../AxiomaticGW/Surfaces/ScalarPointRootOrder.lean) preserves the original ordered factors and dual signs while allowing early zero evaluation. Its [six-audit actual record](../../environments/scalar-point-root-order-validation.json) distinguishes the simple build wrappers, failed 2 GiB Lean audit and successful sampled 3 GiB audit. Only the named five slots are numerically checked by its consumers; missing representative values and the geometric CohFT bridge remain separate.

The [consolidated numerical checkpoint](../../environments/research-reconstruction-checkpoint-validation.json) adds complete representatives 131–139 and 170–173 and twelve numerical transfers. Five bounded adapters bind every original weighted index 0–159 to the same frozen candidate table, leaving 655 indices unassembled. The candidate arithmetic sum 1/288 and actual block-03 sum −1/585 are distinct theorems. These 39 targeted builds and 817 exact audits, including the separate external-psi result, provide neither the full 815-term contraction nor class-valued semisimple CohFT input. Configured tests passed before the final four adapters; earlier lint failures remain unresolved.

The [subsequent actual checkpoint](../../environments/reconstruction-checkpoint130-validation.json) contains 130 targeted builds and 3,629 exact audits, including 67 new canonical representative values and five additional weighted-interval adapters. Every original index 0–319 is now bound to the frozen table; 495 positions remain unassembled. The final configured tests cover 173 historical roots, with later roots explicitly outside that run. Default build success and recorded style warnings do not resolve the earlier lint failure or the separate class-valued GKM bridge.

The [next fixed checkpoint](../../environments/reconstruction-checkpoint96-validation.json) records 96 targeted builds and 2,671 audits, with all original weighted indices 0–447 now assembled and 367 remaining. Its [kappa-square consumer](../../AxiomaticGW/GKM/Fixtures/HodgeKappaSquare.lean) distinguishes the square of realized `rawGraph2` from realization of `rawGraph21`: only the former receives the corrected pushforward formula, under new universal base-change and tail-contraction hypotheses. These inputs have no constructed geometric model here. Configured tests cover 174 historical roots; the earlier default build is inherited, and lint failures remain unresolved.

The [148-target follow-up](../../environments/reconstruction-checkpoint148-validation.json) assembles all original weighted indices 0–607 and audits the [conditional rawGraph21 realization](../../AxiomaticGW/GKM/Fixtures/HodgeKappaCorolla.lean). The new `CorollaForgetfulCompatible` hypothesis ranges over all kappa exponent vectors and positive forgotten indices; generator compatibility and the two-factor product follow using the constructed finite operation and prior primitive geometry. No geometric instance, boundary/excess comparison or complete Hodge product is established. This fixed record contains 4,330 audits and final 176-root configured tests, while its remaining 207 numerical positions and later batches stay outside its assembly scope. New style warnings are recorded; default-build evidence is inherited and lint remains unresolved.

The [complete constant and loop-square checkpoint](../../environments/reconstruction-full-f1-constant-validation.json) closes all original 815 weighted rows and proves the complete F₁ guarded contraction `1/288`. The scalar target-F row is checked, including the target/shifted-source distinction; a complete fiber invariant remains open in this record. The [five-slot loop-square theorem](../../AxiomaticGW/GKM/Fixtures/HodgeLoopSquare.lean) uses the new `LoopSquareGysin.SelfGysinCompatible` hypothesis: an equality of actual pull-push and constructed excess-correspondence operators on every source class. Projection then derives the product; the finite graph classification alone does not supply that geometric input. No instance of the hypothesis, remaining packet products, complete Hodge/GRR comparison or semisimple CohFT realization is accepted. The record contains 131 actual targets, 3,479 exact audits and 178-root configured tests, with source-bound style warnings and unchanged inherited default-build evidence.

The [first positive-class F₁ genus-two query](../../AxiomaticGW/Surfaces/Fixtures/BlowupF1FiberHValue.lean) is now reconstructed as zero: full class `(E,F)=(0,1)`, powers `(1,0,0)` and labels `(H,pt,pt)`. The [saved incoming report](../../environments/gkm-f1-fiber-h.json) and [kernel replay](../../AxiomaticGW/GKM/Fixtures/BlowupF1FiberHReplay.lean) preserve that exact ordered request and incoming ordinary rational. A coherent changed answer still reaches Lean and is rejected; changed class and state/power pairing are also rejected. The configured test root keeps this path in future `lake test` runs. The producer comparison shares conventions and admcycles dependencies and certifies no localization or class-valued CohFT input.

The same [37-target/161-audit checkpoint](../../environments/reconstruction-first-f1-fiber-h-validation.json) includes the mixed and separating-square consumers and the [complete raw-square assembly](../../AxiomaticGW/GKM/Fixtures/HodgeFullSquare.lean). With L the actual five-term degree-one image and Q = x² − xy + y², its three complete candidate classes become Q·A(raw₀₀) + (9/2)L², 4L² and −Q·A(raw₀₀) + (7/2)L². These are conditional on the named all-source-class Gysin laws and existing realization/forgetful/psi inputs; the raw unit terms remain explicit. No such geometric model or identification of L with lambda one is constructed. Final configured checks cover 182 roots, three new style warnings remain recorded, and the post-success stdout-check failure is preserved. The fixed benchmark bounds, nonzero shared genus-two cases, actual semisimple CohFT data and geometric comparison remain required.

For the genus-two, one-marked unit at curve degree zero, Lean now specializes the full saved class candidate in the free rational strata module. It sums all 540 fixed-point, ordered Hodge-pair and degree-component references before setting both torus weights to zero in each decorated-graph coordinate. For \(\mathbb P^2\), \(F_1\) and \(\operatorname{Bl}_2\mathbb P^2\), the resulting cycles are respectively 9, 8 and 7 times the same sixteen-term degree-two packet. The coefficient sum of that packet is \(13/1152\), so each ordinary representative is nonzero in the free module. Its image in geometric cohomology and its identification with a GW class require a realization and a virtual-localization comparison. The pinned producer itself evaluates the Hodge monomials at each contracted vertex. [Specialization proof](../../AxiomaticGW/GKM/Fixtures/HodgeDegreeZeroStrataSpecialization.lean) · [Saved fixed-point packet](../../environments/gkm-degree-zero-hodge-strata-factored-candidate.json)

### Original relations for the genus-two Hodge packet

Write \(L\) for the held five-term degree-one packet and \(B=\frac12\xi_{\rm irr,*}(1)+2\xi_{1,*}(1)\) for the raw ordered loop and marked separating pushforwards. The original full-stable codimension-one 3-spin row has coordinates \((-30,30,42,3)\) on \((\kappa_1,\psi,\xi_{1,*}(1),\xi_{\rm irr,*}(1))\). Lean checks the free-strata identity \(10L-B=-R/36\). Thus \(L=B/10\) holds in the quotient by this row, and in any linear realization killing it. The loop factor accounts for its two ordered branches. [Picard certificate](../../AxiomaticGW/GKM/Fixtures/HodgeGenusTwoPicard.lean) · [Original-row check](../../scripts/check_admcycles_hodge_picard.py) · [3-spin relations](https://arxiv.org/abs/1303.1043)

An independent codimension-two certificate compares the sixteen-term packet \(P\) directly to the boundary square. The exporter regenerates all 14 original PPZ rows (six interior, eight boundary), their 17 ordered monomial columns and the 16 and 28 occurrences of the two held packets. Lean matches every occurrence up to decorated graph isomorphism. The residual \(200P-B^2\) is exactly a linear combination of 12 original rows, including the negative node-psi excess terms in the square. The auxiliary \(\kappa_2\) coordinate cancels. The quotient statement requires no geometric hypotheses. [Source rows](../../AxiomaticGW/GKM/Fixtures/HodgeBoundarySquareRows.lean) · [Certificate and quotient theorem](../../AxiomaticGW/GKM/Fixtures/HodgeBoundarySquareCertificate.lean)

For \(r=0,1,2\) blowups the realization of the ordinary packet is \((9-r)B^2/200\). This proof requires the 12 contributing rows to vanish, the loop self-intersection, mixed and separating self-intersection Gysin laws, the listed fundamental and node-psi compatibilities, and realization of the loop, separating and refined gluing graphs. It requires no independent identification of a kappa or Hodge class and no forgetful pushforward. A geometric GW comparison still requires virtual localization and identification of stabilization of the virtual class with these graph pushforwards. [Realization theorem with full hypotheses](../../AxiomaticGW/GKM/Fixtures/HodgeBoundarySquareRealization.lean) · [Regression tests](../../AxiomaticGWTest/GKM/HodgeBoundarySquareCertificate.lean)

In the pinned Sage environment these commands regenerate the source rows and check both certificates.

```bash
python -B scripts/check_admcycles_hodge_picard.py
python -B scripts/export_gkm_hodge_boundary_square.py --check
lake build AxiomaticGWTest.GKM.HodgeGenusTwoPicard AxiomaticGWTest.GKM.HodgeBoundarySquareCertificate
```


From the repository root, the saved first-H report can be checked offline and its public replay path rebuilt with:

```bash
python3 -B scripts/gkm_f1_fiber_h.py replay environments/gkm-f1-fiber-h.json --output AxiomaticGW/GKM/Fixtures/BlowupF1FiberHReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.BlowupF1FiberHReplay AxiomaticGWTest.GKM.BlowupF1FiberHReplay
python3 -B -m unittest discover -s scripts -p test_gkm_f1_fiber_h.py -v
```

The test command includes the three negative Lean claims; it requires the accepted local Lean dependencies and runs no Sage exploration.

## F₁ canonical fiber comparisons through energy two

For the fiber class \(F=(0,1)\) in the effective basis \((E,F)\), the genus-two P, N and K requests are respectively \(\langle\tau_1(\mathrm{pt}),\mathrm{pt}\rangle\), \(\langle\mathrm{pt},\mathrm{pt},\mathrm{pt}\rangle\), and \(\langle\tau_1(E),\mathrm{pt},\mathrm{pt}\rangle\). Each ordinary localization value is zero. Together with the H comparison above these cover every canonical family at the fiber. The Lean proofs use the sixteen-state table at \(0,E,2E,F\). Interpretation as geometric GW invariants uses the original BP and L24 equations, the finite seeds, and exceptional point support. [Saved localization report](../../environments/gkm-f1-fiber-remaining.json) · [Lean comparison](../../AxiomaticGW/GKM/Fixtures/BlowupF1FiberRemainingReplay.lean) · [Table proof](../../AxiomaticGW/Surfaces/Fixtures/BlowupF1FiberTable.lean).

The following commands replay the saved report offline and check the ordered query and value against Lean. Regression cases change each incoming value in turn, substitute the equal-energy class \(2E\), switch the exceptional divisor, and move the cotangent power to a different marking.

```bash
python3 -B scripts/gkm_f1_fiber_remaining.py replay environments/gkm-f1-fiber-remaining.json --output AxiomaticGW/GKM/Fixtures/BlowupF1FiberRemainingReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.BlowupF1FiberRemainingReplay AxiomaticGWTest.GKM.BlowupF1FiberRemainingReplay
python3 -B -m unittest discover -s scripts -p test_gkm_f1_fiber_remaining.py -v
```

To repeat the exploration, run the following command with the pinned Sage/admcycles environment active and set `GKM_PRODUCER` to the pinned producer checkout. The exporter checks the exact equivariant functions at ordinary specialization. The Lean comparison checks the resulting ordinary values.

```bash
python -B scripts/gkm_f1_fiber_remaining.py explore --producer "$GKM_PRODUCER" --output /tmp/gkm-f1-fiber-remaining.json
```

## The strict-transform line on the two-point blowup

The pinned producer returns ordinary value zero for the five canonical
genus-two requests at \(L=H-E_1-E_2\), in effective coordinates \((0,0,1)\).
In order, the insertions are \((\tau_1 H,\mathrm{pt})\),
\(\tau_1\mathrm{pt}\), \((\mathrm{pt},\mathrm{pt})\),
\((\tau_1 E_1,\mathrm{pt})\), and \((\tau_1 E_2,\mathrm{pt})\).
The importer uses the complete ordered descendant key for each row.
[Producer report](../../environments/gkm-bl2-line-canonical.json) ·
[Importer](../../scripts/gkm_bl2_line_canonical.py) ·
[Lean request identities](../../AxiomaticGW/GKM/Fixtures/BlowupTwoLineCanonical.lean)

The reconstruction uses the original hyperplane equation at \(L+E_1\).
The coefficients of the degree-zero columns \(H_0,K_{1,0},K_{2,0}\) are
\(3,1,-3\). Their boundary values contribute \(-7/2880\).
The lower-genus constant uses all 815 positions in the original L24 frame.
[Divisor contributions](../../AxiomaticGW/Surfaces/Fixtures/BlowupTwoLineHDivisors.lean) ·
[Original lower-genus sum](../../AxiomaticGW/Surfaces/Fixtures/BlowupTwoLineHConstant.lean)

The complete lower-genus sum is \(7/2880\), giving \(H_L=0\).
The point, exceptional and primary equations give the same value for the
other four families. All 20 states through effective energy one pass the
original bounded checker, including the five at \(L\). The five incoming
GKM coefficients agree with the reconstruction. Each coherent change of
one ordinary and equivariant coefficient to \(1/19\) fails comparison.
[Full graph certificate and bounded table](../../AxiomaticGW/Surfaces/Fixtures/BlowupTwoLineL24/Assembly.lean) ·
[Five GKM equalities](../../AxiomaticGW/GKM/Fixtures/BlowupTwoLineCanonicalReplay.lean) ·
[Mutation tests](../../scripts/test_gkm_bl2_line_canonical.py)

Of the 815 positions, 121 satisfy the original zero-weight or higher-genus
guard. Lean evaluates 280 decorated representatives and transports 414
others by equality of the four pulled-back labels on the original graph.
Each transport retains its two original rational weights. In total, 180
weighted positions are nonzero. The 458 one-cotangent component values
used in these evaluations are checked at their complete ancestor keys.
The frame, constant, hyperplane value, bounded table and GKM replay all
audit to `propext`, `Classical.choice` and `Quot.sound`.

Run `lake env lean --run scripts/explore_bl2_line_l24.lean` to produce the
815 indexed rational contributions and cumulative sums from the original
component functions. The structural certificate generator compares graph
cores, decorations, decision procedures for labels, and pulled-back
insertions. It regenerates the assignment of every position using only the
original L24 data and the checked set of positions with a genus-two vertex.

```sh
python3 scripts/export_bl2_line_l24_frame.py --check
python3 scripts/gkm_bl2_line_canonical.py replay environments/gkm-bl2-line-canonical.json \
  --output AxiomaticGW/GKM/Fixtures/BlowupTwoLineCanonical.lean --check
lake build AxiomaticGWTest.GKM.BlowupTwoLineCanonical
python3 scripts/test_gkm_bl2_line_canonical.py
```

## A positive-degree fixed-locus class and its unit pullback

On \(\overline M_{0,4}\), take the degree-one plane class with ordered primary insertions \((\mathrm{pt},H,\mathrm{pt},H)\). For the plane fan in the exchange choose toric lifts \((D_0D_1,D_1,D_0D_2,D_2)\). The two point lifts are supported at distinct fixed points, the cones \((0,1)\) and \((0,2)\). This choice forces markings \(1,2\) onto the first endpoint and \(3,4\) onto the second. Exactly one of the 48 fixed loci survives. Both contracted components have three special points. Forgetting the map contracts the unmarked moving line between them to a single node. With the incident flags retained before integration the result is the raw boundary class \(D_{12|34}\) with equivariant coefficient exactly one. [Fixed-locus report](../../environments/gkm-plane-line-boundary-class.json) · [Lean class, coefficient and graph identification](../../AxiomaticGW/GKM/Fixtures/PlaneLineBoundaryClass.lean)

Adding a fifth unit leaves two of the 96 five-marked loci. The two undecorated terms have coefficient one. Their node-psi terms carry coefficients \(+1/y\) and \(-1/y\). At either four-point contracted component the original rational psi relation replaces the flagged psi term by the same labelled tree \(12|5|34\). Lean checks both graph attachments and cancellation, so every rational functional annihilating the two attached relations has a regular ordinary value. Each surviving undecorated graph is one placement in the universal pullback of \(D_{12|34}\). The resulting five-point class is \(D_{125|34}+D_{12|345}\). The Sage run verifies these identities on the source tautological classes and checks that the central tree has degree one. [Class and flat-unit checks](../../AxiomaticGW/GKM/Fixtures/PlaneLineBoundaryClass.lean) · [Missing-pole-partner and marking regressions](../../AxiomaticGWTest/GKM/PlaneLineBoundaryClass.lean)

On the section that bubbles the fifth unit together with the first point, the ordinary restriction gives the original four-point boundary class on the main factor. The incoming three-point tail rows for degrees 0 and 1 are \((1,0,0)\) and \((0,0,0)\) on the node states \((1,H,\mathrm{pt})\). Lean compares all six entries with its genus-zero primary reconstruction. Contracting the complete ordinary inverse metric and both ordered effective degree splits leaves the degree-one main class with node insertion \(\mathrm{pt}\). The class realization uses the sector's graph-map, universal-curve base-change and rational-tail section compatibilities. [Separating restriction and inverse-metric contraction](../../AxiomaticGW/GKM/Fixtures/PlaneLineBoundarySplitting.lean)

The pinned producer at revision `a09c6625b280312721c5e0f2f915791781339aa5` enumerates the maps in `StableMapsGKM.fixed_loci`. Its `StableMapGKM._localization_factors` returns the actual edge, tangent, insertion and automorphism factors and lists the ordered tangent and flag weights of each supported vertex. Its stable-vertex loop selects only total degree \(3g-3+n\) and calls `hodge_integral`, which evaluates a number. The companion exporter uses those pre-integration factors and retains both powers of the flag on the four-point vertex, including the constant term that the integral would discard. General identification with stabilized virtual GW classes still requires class-level virtual localization, the actual stabilization pushforward on every supported map type and its compatibility with gluing and units. The three certified loci use a degree-one bridge with two stable endpoints. [Exporter](../../scripts/gkm_plane_line_boundary_class.py) · [Source pin](../../environments/gkm-localization-source.json) · [Liu–Sheshmani, §4](https://arxiv.org/abs/1407.1370) · [Graber–Pandharipande](https://arxiv.org/abs/alg-geom/9708001)

The first command checks native enumeration, the source factors, the tautological classes, both comparisons and byte-for-byte regeneration. The second replays the saved exchange without Sage.

```bash
python -B scripts/gkm_plane_line_boundary_class.py --producer "$GKM_PRODUCER" --check
python3 -B scripts/gkm_plane_line_boundary_class.py --replay environments/gkm-plane-line-boundary-class.json --check
lake build AxiomaticGWTest.GKM.PlaneLineBoundaryClass
```

## Primitive exceptional classes on the two blowups

The same positive-degree construction gives the ordinary class \(-D_{12|34}\) on \(\overline M_{0,4}\) in each of the following three cases. The first three insertions are lifts of the indicated exceptional divisor. Shifting each lift by a torus character forces the two stable endpoints and leaves its ordinary class unchanged.

| Target | Full class | Fourth ordinary divisor | Flag weight on the first endpoint |
| --- | --- | --- | --- |
| \(F_1\) | \(E=(1,0)\) | \(H-E\) | \(x-y\) |
| \(\mathrm{Bl}_2\mathbb P^2\) | \(E_1=(1,0,0)\) | \(H-E_1-E_2\) | \(x-y\) |
| \(\mathrm{Bl}_2\mathbb P^2\) | \(E_2=(0,1,0)\) | \(H-E_2\) | \(y\) |

The pinned producer enumerates 16 four-marked and 32 five-marked loci for each primitive class. The invariant line has normal degree \(-1\). One four-point locus and two five-point loci support the restrictions. Lean specializes each insertion in the surface basis, multiplies the incoming factors to \(-1\), and checks that integrating the signed divisor gives the value from the surface primary reconstruction. The five-point class with one unit is \(-D_{125|34}-D_{12|345}\) after the two opposite flag-psi residues cancel on the common refinement. [Native exceptional packets](../../environments/gkm-exceptional-boundary-classes.json) · [Signed class and regularity proofs](../../AxiomaticGW/GKM/Fixtures/ExceptionalBoundaryClass.lean)

On the \(15|234\) section the degree-zero tail has coefficient \(-1\) at its own exceptional node and zero at every other node state. The inverse metric contributes the second minus sign. The positive-degree tail vanishes. The original primary reconstruction checks all 28 incoming tail entries across both degrees and the actual target bases. The class formula requires the four-point cotangent relation, graph realization, the universal-curve gluing compatibility and the rational-tail section identity. Virtual localization and comparison of the stabilized virtual class with these finite fixed-locus expressions remain geometric inputs. [Boundary splitting](../../AxiomaticGW/GKM/Fixtures/ExceptionalBoundarySplitting.lean) · [Sign and equal-energy regressions](../../AxiomaticGWTest/GKM/ExceptionalBoundaryClass.lean)

```bash
python -B scripts/gkm_exceptional_boundary_classes.py --producer "$GKM_PRODUCER" --check
python3 -B scripts/gkm_exceptional_boundary_classes.py --replay environments/gkm-exceptional-boundary-classes.json --check
lake build AxiomaticGWTest.GKM.ExceptionalBoundaryClass
```

## Positive-degree small quantum products and the plane idempotents

The pinned producer computes 155 genus-zero primary three-point tensors up to permutation on the six primitive effective generators. The classes are \(H\) on the plane, \(E,F\) on \(F_1\), and \(E_1,E_2,L=H-E_1-E_2\) on the two-point blowup. Every coefficient is regular at the torus origin. The exchange keeps the exact polynomial in the two characters, including zero coefficients. Lean evaluates all 530 ordered basis entries at the ordinary origin and compares them with the established primary reconstruction. Raising the third index uses the actual ordinary inverse pairing. The unit, commutativity and coefficientwise associativity checks retain both ordered splittings of each individual generator. This covers the ordinary augmentation quotient modulo products of positive Novikov monomials. [Native three-point report](../../environments/gkm-small-quantum-generators.json) · [Ordinary reconstruction comparison](../../AxiomaticGW/GKM/Fixtures/SmallQuantumGeneratorComparison.lean) · [First-order multiplication](../../AxiomaticGW/GKM/Fixtures/OrdinarySmallQuantumGenerators.lean)

On the plane write \(P\) for the held point lift, \(P=H(H+x)\), and \(q\) for the full line class. The nonzero degree-one three-point coefficients, up to permutation, are \(\langle H,P,P\rangle=1\) and \(\langle P,P,P\rangle=x-2y\). Lowering the proposed product recovers both values and every zero entry on the original frame. Its degree-zero term is the previously accepted localized product. In this basis \(H\star P=-yP+q\) and \(P\star P=(y^2-xy)P+q(H+x-y)\). Lean verifies the unit, associativity and invariance of the accepted classical metric. The cubic \(H(H+x)(H+y)=q\) represents these coefficients. Identifying them with the formal GW product requires an equivariant GW realization with the named metric and the three-point inputs; the comparison with actual incoming GW data here reaches line degree. [Plane product and GW coefficient interface](../../AxiomaticGW/GKM/Fixtures/PlaneSmallQuantumProduct.lean)

Over \(K=\mathbb Q(x,y)\), work in \(K[q]/(q^2)\). At fixed point \(i\) the hyperplane root moves from \(r_i\in\{0,-y,-x\}\) to \(r_i+q/e_i\), with \(e_i\) the accepted tangent Euler class. Evaluating a state at the three lifted roots is bijective. The inverse images of the three coordinate units are mutually orthogonal primitive idempotents, sum to the flat unit, and reduce to the accepted classical fixed-point projectors. The inverse restriction matrix gives their first-order coefficients explicitly; Lean proves the first projector's correction is nonzero. Higher Novikov orders and an all-genus semisimple reconstruction action remain open. [Idempotent lift and nonvanishing proof](../../AxiomaticGW/GKM/Fixtures/PlaneQuantumIdempotents.lean) · [Regression tests](../../AxiomaticGWTest/GKM/SmallQuantumGenerators.lean)

```bash
python -B scripts/gkm_small_quantum_generators.py explore --producer "$GKM_PRODUCER" --output /tmp/gkm-small-quantum-generators.json
python3 -B scripts/gkm_small_quantum_generators.py replay environments/gkm-small-quantum-generators.json --output AxiomaticGW/GKM/Fixtures/SmallQuantumGeneratorData.lean --check
lake build AxiomaticGWTest.GKM.SmallQuantumGenerators
```

## First-order equivariant primitive bases of the blowups

For each blowup let \(D\) index the primitive effective curve generators and set \(A=K[q_d:d\in D]/(q_d q_{d'}:d,d'\in D)\), where \(K=\mathbb Q(x,y)\). The square-zero algebra retains each full curve label. For an ordered pair \((l,r)\) in the accepted fixed-point order, put \(\Delta a=a_r-a_l\). Its contribution to the three-point tensor is \(k\,\Delta a\,\Delta b\,\Delta c\). Lean checks the following six contributions against every one of the 128 ordered entries on \(F_1\) and 375 on the two-point blowup. The two fixed fibers both contribute to the single class \(F\). [Blowup presentations and native comparison](../../AxiomaticGW/GKM/Fixtures/BlowupQuantumIdempotents.lean)

| Surface | Full class | Fixed-point pair | Cubic weight \(k\) |
| --- | --- | --- | --- |
| \(F_1\) | \(E=(1,0)\) | \((1,3)\) | \(-1/(x-y)^3\) |
| \(F_1\) | \(F=(0,1)\) | \((0,1)\) | \(1/[y^3(x-y)]\) |
| \(F_1\) | \(F=(0,1)\) | \((2,3)\) | \(-1/[x^3(x-y)]\) |
| \(\operatorname{Bl}_2\) | \(E_1=(1,0,0)\) | \((1,2)\) | \(-1/(x-y)^3\) |
| \(\operatorname{Bl}_2\) | \(E_2=(0,1,0)\) | \((3,4)\) | \(-1/y^3\) |
| \(\operatorname{Bl}_2\) | \(L=(0,0,1)\) | \((2,3)\) | \(-1/x^3\) |

For each pair in class \(d\), add \(k\,\Delta a\,(e_l\delta_l+e_r\delta_r)\) to \(T_d(a)\), using the accepted Euler factors. The map \(1+\sum_d q_d T_d\) identifies multiplication with coordinatewise multiplication over \(A\). Hence the lifted projector is \(p_i=\delta_i-\sum_d q_d T_d(\delta_i)\). These projectors form a basis over the full square-zero ring. They are primitive, multiply orthogonally, and sum to the flat unit. The original flat pairing lowers each product coefficient to its incoming three-point tensor. The theorem for a geometric GW theory requires its toric metric and native three-point values to agree. All five directions have an explicitly tested nonzero projector correction. [Square-zero product and projectors](../../AxiomaticGW/GKM/FirstOrderFixedPoints.lean) · [Nonvanishing tests](../../AxiomaticGWTest/GKM/BlowupQuantumIdempotents.lean)

Put \(u_i=\sum_d q_d T_d(\delta_i)_i\). In the primitive basis the Gram diagonal and its inverse are \(g_i=e_i^{-1}(1-2u_i)\) and \(g_i^{-1}=e_i(1+2u_i)\). After choosing \(s_i^2=e_i\) in a field extension, the diagonal scale \(s_i(1+u_i)\) gives unit Gram entries. Lean proves that such a choice exists over an algebraically closed extension and checks the inverse matrix before any root choice. These data fix the normalization for a candidate first loop coefficient \(B\), whose self-adjointness test is \(g_i B_{ij}=B_{ji}g_j\). The pinned producer exposes fixed loci, localization contributions and integrated correlators. Its package supplies no calibrated \(R(z)\) series. Determining positive-loop coefficients and proving their all-genus class action requires additional input. [Metric, scalar extension and adjoint test](../../AxiomaticGW/GKM/Fixtures/BlowupQuantumIdempotents.lean)

```bash
lake build AxiomaticGWTest.GKM.BlowupQuantumIdempotents
```

## Equivariant two-point calibration in the primitive basis

The first and higher calibration archives retain the exact equivariant two-point correlators. For the six primitive generators the retained marking has cotangent powers \(m=0,1,2\), the node has power zero, and \(S\) uses inverse-loop power \(m+1\) at zero primary deformation. These 18 matrices have 348 ordered entries. The exchange computes both the classical anticanonical matrix \(C\) and its divisor coordinates from the pinned surface products. Restriction conjugates \(C\) to the accepted tangent sums \(\chi_i\). Writing \(n=\int_\beta c_1\) and \(F_m(a,b)=\langle a,\tau_m(b)\rangle_{0,\beta}\), the identities checked on the reports are

\[
  nF_0(a,b)=\langle c_1,a,b\rangle_{0,\beta},\qquad
  nF_{m+1}=C^{\mathsf T} F_m-F_m C\quad(m=0,1).
\]

The positive sign is attached to \(C\) at the node and the negative sign to \(C\) at the retained marking. The equivariant divisor comparison uses the original three-point packet at each full class. An identified GW theory recovers the same raised column by contracting the node with its inverse metric. The positive tail then inserts that column into the main component's linear functional. [Incoming coefficient extractor](../../scripts/gkm_equivariant_calibration.py) · [Source matrix comparison](../../AxiomaticGW/GKM/Fixtures/EquivariantCalibrationReplay.lean)

The [operator importer](../../scripts/gkm_calibration_operators.py) preserves the separate `operator_equivariant` field. The [entry proof](../../AxiomaticGW/GKM/Fixtures/IncomingCalibrationOperators.lean) checks its equality with the result of raising the node of \(F_m\). The [comparison](../../AxiomaticGW/GKM/Fixtures/IncomingCalibrationComparison.lean) identifies the resulting linear map on arbitrary insertions with the generator wall calculation, including both walls of the ruling on \(F_1\). Given the actual pairing, `geometric_iff` reduces the geometric identification precisely to the ordered, lowered two-point invariants. This last step requires virtual localization.

For each of the 18 generator matrices, the lowered matrix \(B=\eta S_{m+1}\) satisfies \(B+(-1)^{m+1}B^{\mathsf T}=0\). In the [13 composite rows](../../AxiomaticGW/GKM/Fixtures/CalibrationSewingFrame.lean) Lean checks the endpoint and all positive-positive cuts, using the imported operator on the right of each cut. At \(2E\) the \(E,E\) entry of the interior term at inverse-loop power two is \(1\). The [sewing tests](../../AxiomaticGWTest/GKM/CalibrationSewing.lean) retain this contribution and distinguish transposed indices and equal-energy directions. The [third descendant](GKMNonzeroDescendants.md#packet-to-number-replay) uses the original packet metric and all three incoming operator columns in each comparison.

In classical fixed-point coordinates let \(A_{ij}\) be the raised native coefficient at \(z^{-1}q^\beta\) and \(t_{ij}=(\chi_i-\chi_j)/n\). The three checked coefficients are \(A_{ij},t_{ij}A_{ij},t_{ij}^2A_{ij}\). At primitive degree their continuation under the anticanonical commutator is the expansion of \(A_{ij}/(z-t_{ij})\) at infinity. The source comparison reaches the three reported powers. On the diagonal the expression is \(A_{ii}/z\). For \(i\ne j\) the tangent sums are distinct, and expansion at zero begins with \(-A_{ij}/t_{ij}\) and \(-A_{ij}/t_{ij}^2\). The constant term equals the \(i\)-entry of the actual degree-\(\beta\) correction to the primitive projector \(p_j\). For the plane entry \((0,1)\), the primary inverse-loop coefficient is \(-1/[y(x-y)]\) and the gap is \(y\), giving the constant projector correction \(1/[y^2(x-y)]\). In the same coordinate pair \((1,2)\) on the two-point blowup, the raised primary coefficient is \(-y/(x-y)\) along \(E_1\) and zero along \(E_2\). Alternating signed transpose gives the primitive-class sewing identity for the three source powers. [Transition and sewing proofs](../../AxiomaticGW/GKM/Fixtures/SemisimpleCalibration.lean)

For arbitrary powers at both ends, the primitive support theorem identifies each connected fixed graph with a single cover of a primitive fan wall. The normal-bundle factor agrees with the independently held three-point weight times the oriented tangent character. There are four placements of the two labels. When both marks meet, the contracted three-point vertex kills every positive cotangent power. When they lie at opposite ends, their cotangent characters have opposite signs. Consequently, for fixed idempotents at points \(i,j\), the paired localization sum at powers \(p,q\) is \((-t_{ij})^p t_{ij}^q F_0(i,j)\). The statement concerns the complete primitive fixed-locus sum. Its use as a stable-map integral still requires geometric virtual localization. [Source shapes and edge factors](../../AxiomaticGW/GKM/Fixtures/PrimitiveCalibrationEdges.lean) · [Two-marking formula](../../AxiomaticGW/GKM/Fixtures/PrimitiveCalibrationPowers.lean)

This comparison determines a small-\(z\) off-diagonal term of the primitive-degree resolvent. Identifying a complete calibrated positive-loop \(R(z)\) still needs an asymptotic normalization and the higher-order, all-genus comparison. Adding an arbitrary diagonal to a candidate first coefficient preserves the linear symplecticity equation and commutes with the classical spectrum. Under \(T(z)=z(1-R(z)^{-1})\mathbf 1\) it changes the \(z^2\) translation by that diagonal vector. The pinned exchange explicitly leaves its \(R\)-matrix and translation fields empty. [Loop expansion and gauge calculation](../../AxiomaticGW/GKM/CalibrationSpectrum.lean) · [Pinned exchange fields](../../environments/gkm-inputs-osx-arm64.json)

```bash
python3 -B scripts/gkm_equivariant_calibration.py --check
python3 -BS scripts/gkm_calibration_operators.py --check
lake --no-cache --no-ansi --wfail build AxiomaticGWTest.GKM.SemisimpleCalibration \
  AxiomaticGWTest.GKM.CalibrationSewing
```

For each of the six primitive curve directions, choose a translation coefficient $u_d$ and put $C_{ij}=-A_{ij}/t_{ij}^2$ for $i\ne j$, with $C_{ii}=0$. The unique matrix with these off-diagonal coefficients and row sums $u_d$ is $B_d=C+\operatorname{diag}(u_d-C\mathbf 1)$. In the square-zero Novikov ring $B=\sum_d q_dB_d$ is self-adjoint for the actual Gram matrix $G$ of the lifted projectors. With $R(z)=1+zB$, Lean checks both inverse identities, $R(-z)^tGR(z)=G$, and $z(1-R(z)^{-1})\mathbf1=z^2\sum_d q_du_d$. The plane entry $(0,1)$ is $1/[y^3(x-y)]$. The entry $(1,2)$ on the two-point blowup is $y/(x-y)^3$ along $E_1$ and zero along $E_2$. This loop coefficient has zero classical Novikov part. The geometric translation, higher Taylor coefficients and higher Novikov degrees remain to be determined. [Primitive coefficient, metric and translation proofs](../../AxiomaticGW/GKM/Fixtures/PrimitiveLoopTranslation.lean) · [Sign and curve-class checks](../../AxiomaticGWTest/GKM/SemisimpleCalibration.lean)

The full primitive-degree resolvent also has higher powers of $z$. Its Taylor coefficient at power $m$ is $-A_{ij}/t_{ij}^{m+1}$. Lean proves the exact remainder for every truncation order and the reciprocal-Euler transpose sign $(-1)^{m+1}$. On the plane, the $(0,1)$ quadratic coefficient is $1/[y^4(x-y)]$, which is nonzero in the coefficient field. Thus the linear polynomial above supplies only the first Taylor coefficient of the off-diagonal comparison. [Exact Taylor remainder](../../AxiomaticGW/GKM/CalibrationSpectrum.lean) · [All-power native sewing sign](../../AxiomaticGW/GKM/Fixtures/SemisimpleCalibration.lean)

At any finite set of positive Taylor powers the square-zero construction has a precise translation test. At odd powers the diagonal is free and the translation vector fixes it uniquely. At even powers the metric equation forces zero diagonal, so the only admissible translation is the row sum of the native off-diagonal matrix. Under these conditions the finite loop is normalized at zero, has an explicit inverse, preserves the lifted projector metric at opposite parameters, and induces the indicated flat-unit translation. The regression combines the native quadratic and cubic terms and rejects a shifted even-power row. [Finite Taylor loops](../../AxiomaticGW/GKM/Fixtures/PrimitiveTaylorTranslation.lean) · [Regression](../../AxiomaticGWTest/GKM/PrimitiveTaylorTranslation.lean)

## Four-point classes at primitive curve degree

Let $q_d$ denote one of the six primitive curve directions, $G$ the metric in the lifted projector basis and $D=G^{-1}$. In the square-zero Novikov ring, write the inverse loop as $1-C(z)$. The node insertion is an explicit finite polynomial $E(z,w)$ satisfying
\[
(z+w)E(z,w)=D-(1-C(z))D(1-C(w))^t.
\]
This identity remains valid at $z=-w$. For cotangent powers $a,b$ on the two flags, the coefficient is $(-1)^b B_{a+b+1}D$. Exchanging the flags transposes it. For the plane line, the two linear flag decorations at fixed points $(0,1)$ give opposite nonzero coefficients $-1/y^3$ and $1/y^3$. [Edge construction](../../AxiomaticGW/GKM/Fixtures/PrimitiveEdgeBivector.lean) · [Signed regression](../../AxiomaticGWTest/GKM/PrimitiveEdgeBivector.lean) · [Pandharipande–Pixton–Zvonkine, Definitions 2.2 and 2.13](https://arxiv.org/pdf/1303.1043)

On $\overline{\mathcal M}_{0,4}$, the codimension-one correction has eight original strata. The four leg terms have a minus sign from the inverse loop, the forgotten squared cotangent line gives $\kappa_1$ with the translation coefficient, and the three boundary divisors carry the node tensor contracted with both three-point vertices. Lean builds their finite linear combination over $\mathbb Q(x,y)$, proves its support has codimension one, and realizes it under the existing marking, forgetting and gluing laws. Integration uses the genus-zero point formula. If $K_{ij}=B_{1,ij}/e_i$ is the lowered coefficient in direction $d$, the degree is
\[
\frac12\sum_{i,j} K_{ij}\prod_{n=1}^4\big(v_n(i)-v_n(j)\big).
\]
The degree is symmetric in the inputs, vanishes if any mark is the flat unit, and is independent of the diagonal translation choice. An anticanonical insertion gives $\langle c_1,d\rangle$ times the archived three-point tensor on each primitive class, for all 530 ordered triples on the three targets. [Graph weights](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointWeights.lean) · [Four-point realization](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointRealization.lean) · [Divisor comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointDivisor.lean)

The universal-curve formulas also identify all eight columns in cohomology. On $\overline{\mathcal M}_{0,3}$, $\kappa_1$ and each $\psi$ vanish by dimension. Forgetting a mark on $\overline{\mathcal M}_{0,4}$ identifies $\kappa_1$ with the new cotangent class, and the old-marking correction is the actual rational-tail boundary. Relabelling identifies all four cotangent lines and all three WDVV divisors. Consequently the graph action is its computed coefficient times $\kappa_1$ as a class, and a unit insertion kills the class before integration. [Universal-curve proof](../../AxiomaticGW/Tautological/FourPointDivisors.lean) · [Graph action in cohomology](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointClass.lean)

The primitive four-point basis report contains 15, 70 and 210 native calculations on the plane, one-point blowup and two-point blowup. Permutation symmetry extends the 295 sorted cases to all 2,468 ordered primitive-class four-marking basis inputs. For each class and basis tuple Lean proves the full two-character degree, regular specialization, and equality with the original genus-zero primary evaluator. For four point insertions on a plane line the coefficient is $x^2-3xy+3y^2$. The ordinary value is zero, while the equivariant class is $(x^2-3xy+3y^2)\kappa_1$ under the graph-action hypotheses. [Basis comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointBasisReplay.lean) · [Native basis report](../../environments/gkm-primitive-four-point-basis.json)

Eight independent four-marking calls to the pinned producer use the sum of the tangent characters as the first insertion. On the plane line they give $3$ for $(c_1,H,\mathrm{pt},\mathrm{pt})$ and $3x-6y$ for $(c_1,\mathrm{pt},\mathrm{pt},\mathrm{pt})$. On the two-point blowup, $(c_1,E_1,E_1,E_1)$ gives $-1$ on $E_1$ and zero on $E_2$. Lean checks each full fraction before taking its regular ordinary specialization. The geometric identification of the all-genus surface CohFT and higher Novikov orders remains open. [Native report](../../environments/gkm-primitive-four-point.json) · [Offline replay](../../AxiomaticGW/GKM/Fixtures/PrimitiveFourPointReplay.lean)

```sh
python -B scripts/gkm_primitive_four_point.py explore --producer "$GKM_PRODUCER" --output four-point.json
python3 -B scripts/gkm_primitive_four_point.py replay four-point.json --output AxiomaticGW/GKM/Fixtures/PrimitiveFourPointReplay.lean --check
lake build AxiomaticGW.GKM.Fixtures.PrimitiveFourPointRealization AxiomaticGW.GKM.Fixtures.PrimitiveFourPointReplay
```

## The classical one-marked elliptic class

At a fixed point let \(w_i,v_i\) be the two ordered weights of the tangent representation, let \(e_i=w_iv_i\), and let \(a_i\) be the restriction of the marking. The classical graph calculation uses the fixed-point metric \(e_i^{-1}\). For a diagonal linear loop coefficient \(b_i\), the translation and inverse leg contribute \(a_ib_i(\kappa_1-\psi_1)\). The raw nonseparating graph has two automorphisms and contributes \(a_ib_i\xi_*1/2\). The two original admcycles rows on \(\overline{\mathcal M}_{1,1}\) imply \(\kappa_1=\psi_1=\xi_*1/24\) under their geometric vanishing and the marking, forgetful and gluing laws. Thus the graph contribution is \(12a_i b_i\psi_1\). [Curve relations](../../AxiomaticGW/Tautological/EllipticDivisors.lean) · [Class comparison](../../AxiomaticGW/GKM/Fixtures/EllipticClassicalDiagonal.lean)

The tangent Hodge product fixes \(b_i=-(w_i^{-1}+v_i^{-1})/12\). Including the TFT term gives \(\sum_i a_i(1-\psi_1/w_i)(1-\psi_1/v_i)\) before integration. Identifying the elliptic Hodge line with this cotangent line supplies the geometric interpretation of the localization factor. Agreement of the primary degrees on the toric basis determines every diagonal entry by invertibility of the restriction matrix. The two numerical functionals are

\[
\langle a\rangle_{1,0}=-\frac{1}{24}\sum_i a_i\frac{w_i+v_i}{e_i},
\qquad
\langle\tau_1(a)\rangle_{1,0}=\frac{1}{24}\sum_i a_i.
\]

Lean independently compares both to the 24 fresh computations from the pinned Sage producer over the complete two-character field. For example, on the two-point blowup the cotangent insertions of \(E_1\) and \(E_2\) give \((x+y)/24\) and \((y-2x)/24\). Their ordinary values are both zero. The primary is the localized pairing with \(-c_1/24\), which specializes regularly through the certified metric and Chern coordinates. [Integration and specialization](../../AxiomaticGW/GKM/Fixtures/EllipticClassicalGeometry.lean) · [Native packet](../../environments/gkm-elliptic-classical.json) · [Independent replay](../../AxiomaticGW/GKM/Fixtures/EllipticClassicalReplay.lean)

At Novikov degree zero the diagonal entry of the loop is \(R_i(z)=\exp L_i(z)\), where the classical normalization uses cotangent weights. In the producer's tangent-weight frame this gives

\[
L_i(z)=-\sum_{n\ge1,\;n\text{ odd}}\frac{B_{n+1}}{n(n+1)}
(w_i^{-n}+v_i^{-n})z^n.
\]

Lean proves \(R_i(z)R_i(-z)=1\) as a formal series and the corresponding matrix identity with the actual toric metric. The linear coefficient agrees with the diagonal obtained from the elliptic graph. The flat-unit translation \(z(1-R_i(-z))\) starts in degree two with exactly that coefficient. Geometric use of higher coefficients requires the toric localization and reconstruction comparison. [Formal series](../../AxiomaticGW/GKM/Fixtures/ClassicalBernoulliLoop.lean) · [Givental, Theorem 9.1](https://arxiv.org/pdf/math/0108100) · [Pandharipande–Pixton–Zvonkine, §2](https://arxiv.org/pdf/1303.1043)

Every requested Taylor coefficient has a terminating finite evaluator. At order \(n\), the computation takes at most \(n\) logarithm factors and uses exact convolution in each factor. For the rational tangent weights \(1,2\), the cubic coefficient is \(43/15360\). The generic proof identifies the same calculation on the actual toric weights with the formal exponential coefficient. [Finite evaluator](../../AxiomaticGW/GKM/Fixtures/ClassicalBernoulliTaylor.lean)

```lean
import AxiomaticGW.GKM.Fixtures.ClassicalBernoulliTaylor
#eval AxiomaticGW.GKM.ClassicalBernoulliLoop.taylor (1 : ℚ) 2 3
```

The two-flag edge is a formal series in \(z,w\). A signed divided difference constructs the unique regular solution \(E\) of
\[
(z+w)E_i(z,w)=e_i\bigl(1-R_i(-z)R_i(-w)\bigr).
\]
Lean proves symmetry under flag exchange. The constant term is \(e_i b_i\), and each single-flag linear term is \(-e_i b_i^2/2\). On the plane at the fixed point with tangent weights \(y,x\), these are \(-(x+y)/12\) and \(-(x+y)^2/(288xy)\). [Formal edge and its coefficients](../../AxiomaticGW/GKM/Fixtures/ClassicalBernoulliEdge.lean)

At genus two with one marking, the codimension-one calculation retains all five source columns. These are the external cotangent class, the forgotten kappa class, the raw nonseparating boundary, and the two orders of the separating boundary. The nonseparating graph uses one genus-one vertex. The separating graph uses two genus-one vertices. The inverse metric supplies the Euler factor at their node. On each of the twelve fixed points of the three surfaces, the signed graph coefficient agrees with the original Hodge archive. The realized term is \(-a_i(w_i+v_i)\lambda_1\) under the existing Picard and Hodge identifications. [Genus-two graph comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalDivisor.lean)

At codimension two the project enumerator finds exactly seventeen one-marked genus-two decorated graph classes. Their weights include both one-flag derivatives of the edge and the symmetry factors of the double loop. Forgetting two translation marks produces \(\kappa_1^2+\kappa_2\). The cubic translation cancels the \(\kappa_2\) term. Summing the seventeen classes gives the nine ordered tangent Hodge coefficients from the native archive. At fixed point \(i\), the geometric realization is \(a_i e_i(w_i^{-1}+v_i^{-1})^2\lambda_2\) under the stated Hodge identifications. [Graph enumeration and weights](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalQuadraticGraphs.lean) · [Hodge comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalQuadratic.lean)

At codimension three the Sage enumeration gives 62 decorated graphs, of which 49 satisfy the dimension bound at every vertex. Lean proves the component dimension vanishing and checks the comparison on the 49 retained graphs against all nine ordered Hodge components, including the 230 source occurrences. Under the stated relation and Hodge realization hypotheses, the contribution of fixed point \(i\) is \(-a_i(w_i^{-1}+v_i^{-1})\lambda_1\lambda_2\). The two certificates use the original PPZ rows. [Graph comparison and realization](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalCubic.lean) · [Relation certificates](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalCubicCertificate.lean)

At codimension four, the input contains 252 terms in the native square of the top Hodge class. The 92 dimension-admissible graphs come from 214 enumerated graphs. Lean checks the two original PPZ certificates for the linear and mixed contributions. The degree-four graph and native archive vanish in the quotient by the displayed relations. Geometric realization uses vanishing of the indicated original rows. All higher homogeneous degrees vanish on the one-marked genus-two space by its dimension. [Quartic comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalQuartic.lean)

Summing all five degrees over the fixed points identifies the one-marked genus-two degree-zero graph with the two normalized tangent Hodge factors on the complete primary basis. With a unit insertion and \(q=x^2-xy+y^2\), the three values are \(q\mathbf{1}+9\lambda_2\), \(8\lambda_2\) and \(-q\mathbf{1}+7\lambda_2\) in target order. Each has a quotient comparison on the explicit PPZ rows and a geometric theorem under their stated realization and Hodge hypotheses. [Complete class comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalComparison.lean) · [Unit calculation](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalUnit.lean)

Integrating the degree-zero graph against the five one-marked cotangent monomials gives zero in power zero. For powers one through four the fixed-point weights are respectively \(-(u^{-1}+v^{-1})/2880\), \(7uv(u^{-1}+v^{-1})^2/5760\), \(-(u+v)/480\) and \(uv/1152\). The comparison uses the geometric DVV and Hodge moments. The vanishing primary removes the fifth potential two-point column from every primitive genus-two descendant of power at least five. The remaining four columns are the rational fixed-locus sums at successive powers. Identifying these expressions with geometric GW invariants requires virtual localization on the rational tails and the scalar extension of the degree-zero surface class. [Classical ancestors](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalAncestors.lean) · [Primitive reconstruction](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveHigh.lean) · [Geometric comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveGeometry.lean)

## The one-marked elliptic class at primitive curve degree

Write \(r_{ij}\) for the primitive coefficient of the linear term of \(R(z)\) in the lifted projector basis, \(a_i\) for the classical restriction of a flat insertion, and \(\dot a_i\) for its variation in this basis. The off-diagonal entries come from the independently reconstructed genus-zero two-point resolvent. Write \(b_i=-\chi_i/(12e_i)\) for the classical linear diagonal. On \(\overline{\mathcal M}_{1,1}\) the primary degree from the translation, inverse leg and nonseparating graph is

\[
\frac1{24}\sum_{ij}r_{ij}(a_i-a_j)+\frac12\sum_i(\dot a_i b_i+a_i r_{ii}).
\]

On each active fixed pair \(l,r\), the tangent Euler difference satisfies \(e_r-e_l=(\chi_r-\chi_l)(\chi_l+\chi_r)/e(\beta)\). This cancels the off-diagonal sum against the classical Hodge term. The remaining functional is \(\frac12\sum_i a_i r_{ii}\). The 26 native primary values vanish on the complete toric bases of all six curve generators. Invertibility of the restrictions forces \(r_{ii}=0\) in each primitive direction and determines the quadratic flat-unit translation by the row sums of the off-diagonal matrix. The formal linear symplectic identity and the self-node contraction use the full first-order Gram matrix. Higher primitive loop powers and composite curve degrees require further calibration. For one-marked elliptic descendants of every cotangent power at least two, the class-zero elliptic trace and two successive primitive rational columns give an exact field formula. These columns come from the one-edge fixed loci. Their first three matrices agree with the independently imported two-point tables. The stable-map comparison assumes virtual localization for the relevant rational tails and the classical elliptic class identification. [All-power comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticAllPowers.lean) [Diagonal and translation](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticCalibration.lean) · [Moving metric and two-flag contraction](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticWeights.lean)

The two original elliptic admcycles rows now reduce the class itself to \(\sum_i\dot a_i\,1\). A first cotangent ancestor therefore has degree \(\sum_i\dot a_i/24\). A stable-map descendant additionally receives the classical elliptic primary applied to the raised two-point column of the rational tail. The primitive effective class admits exactly one positive-tail splitting, including on the plane and in the ruling class of \(\mathbb F_1\). Lean derives the comparison for a GW theory from the virtual cotangent laws, the two class identifications, and the native metric and two-point column. It matches all 26 native descendants over the full field and the ordinary genus-one evaluator. [Geometric hypotheses and comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticGeometry.lean) · [Complete native frame](../../environments/gkm-elliptic-primitive.json)

For an arbitrary one-marked primitive descendant of power \(r\), moving cotangent powers one at a time yields the primitive ancestor and at most \(3g-1\) zero-class terms for \(g\ge1\). The latter require calibration columns \(k+1\) with \(\max(0,r-(3g-1))\le k<r\). The bound is two for genus one and five for genus two. For \(g=1\) and \(r=m+2\), the primitive ancestor vanishes and the two remaining terms are the classical cotangent functional on column \(m+1\) and the classical primary on column \(m+2\). The comparison uses only the degree-zero class identification in this range. [All-power reduction from rational-tail geometry](../../AxiomaticGW/GW/Descendants/PrimitiveOneMarking.lean)

The full three-column native two-point archive supplies both terms at powers two and three. The Euler-state restrictions verify the toric lift of \(c_2(TX)\) on each fan. Its pairing contracts the first column, and the negative \(c_1(TX)\) pairing contracts the second, with overall factor \(1/24\). All 104 held genus-one functions at powers zero through three, including their regular ordinary specializations, agree with the graph calculation and the ordinary evaluator. On \(L=H-E_1-E_2\), the second and third descendants of \(E_1\) give \(y/24\) and \(-x^2/24\), respectively. [Higher elliptic proof](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticHigher.lean) · [Exact replay](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticReplay.lean)

## Sewing at composite curve classes

The higher-calibration archive contains 13 requests at sums of two primitive curves. The plane contributes \(2H\) at inverse-loop power 4. On \(\mathbb F_1\), \(E+F\) and \(2E\) occur at powers 2 and 3. On the two-point blowup, \(E_2+L,E_1+L,2E_1,2E_2\) occur at powers 2 and 3, where \(L=H-E_1-E_2\). Each row retains its native toric basis, full effective coordinates and inverse-loop power. [Source requests](../../environments/gkm-higher-calibration-comparison.json) · [Formal request and cut binding](../../AxiomaticGW/GKM/Fixtures/CalibrationSewingFrame.lean)

Write \(F_{k,\beta}(a,b)=\langle a,\tau_{k-1}(b)\rangle_{0,\beta}\) for \(k>0\). For every listed \((p,\beta)\), the following identity holds over \(\mathbb Q(x,y)\):

\[
F_{p,\beta}+(-1)^pF_{p,\beta}^{\mathsf T}
+\sum_{\substack{c+d=\beta\\c,d>0}}\sum_{k=1}^{p-1}
 (-1)^k F_{k,c}^{\mathsf T}\eta^{-1} F_{p-k,d}=0.
\]

The curve sum uses the full effective monoid. Mixed directions occur in both orders and equal directions give one ordered pair. Of 273 toric basis entries, 48 have a nonzero endpoint sum. In the plane point/point entry at \(2H\), both endpoints are \(1/2\), and the three signed interior contributions are \(-1,+1,-1\). On \(\mathbb F_1\), the interior is \(+1\) at the \(E,E\) entry for \(2E\) and power 2. The two-point blowup distinguishes the \(H,E_1\) entry at \(E_2+L\) and \(E_1+L\), with interior contributions 0 and 1. [Matrix proof](../../AxiomaticGW/GKM/Fixtures/CalibrationSewing.lean) · [Nonzero regression cases](../../AxiomaticGWTest/GKM/CalibrationSewing.lean)

For a GW theory with the identified toric metric, primitive two-point descendants at inverse powers 1 through 3 and the specified composite two-point row, the actual coefficient of \(S(-z)^*S(z)\) vanishes on arbitrary states. The proof uses the two-point calibration's unstable conventions for the zero class and zero power, exhaustive effective and loop splittings, and bilinearity. It assumes neither a sewing relation nor an equivariant localization theorem. The positive-loop \(R\)-matrix, flat-unit translation and all-degree symplecticity remain open. [Geometric theorem](../../AxiomaticGW/GKM/Fixtures/CalibrationSewingGeometry.lean)

```bash
python3 -B scripts/gkm_calibration_sewing.py --check
python3 -B scripts/test_gkm_calibration_sewing.py -v
lake build AxiomaticGWTest.GKM.CalibrationSewing
```

## Next required bridge

The ordinary rational blowup equations now have a [uniform H pivot and cross-column cancellation](../../AxiomaticGW/Surfaces/GenusTwoBlowupHContributions.lean), [decreasing H-family coefficient support](../../AxiomaticGW/Surfaces/GenusTwoBlowupHCoupling.lean), and [complete canonical P-row support](../../AxiomaticGW/Surfaces/GenusTwoBlowupPPrimarySupport.lean), including strict lower-plane support of every surviving primary coefficient. These are exact identities of the existing normalized BP/L24 algorithms at full curve classes. They do not import localized CohFT classes, prove equivariant localization or ordinary specialization, or certify either complete blowup numerical suite. No producer source or exchange schema is changed.

The [ordinary exceptional support interface](../../AxiomaticGW/Surfaces/ExceptionalEvaluationSupport.lean) now gives point-supported zero values at positive zero-hyperplane-degree classes and helps derive the [F₁ degree-zero primary point](../../AxiomaticGW/Surfaces/GenusTwoExceptionalInitialValues.lean) from original BP geometry. It concerns the ordinary rational point class in the existing surface theory. A chosen equivariant point lift need not restrict to zero on an exceptional curve, so these theorems require the ordinary comparison before use with localized GKM data. They provide no localization derivation or imported CohFT classes, and full blowup reconstruction and benchmark replay remain open.

Extend kernel replay from the classical state, curve, and invariant-edge data to stable-map localization graphs and relation-to-GW derivations. Export actual CohFT class expressions or an identified semisimple reconstruction action, prove its formal action laws, and retain the geometric comparison hypotheses explicitly. Geometric instantiation of the mixed comparison inputs, full descendant--ancestor potential comparison, higher Novikov product coefficients and a calibrated R-matrix, graph normalization/stabilization, all fixed benchmark query round-trips, and the full shared release corpus remain required. The present target-data certificates and algebraic transport do not discharge those obligations.

## Genus-two primitive fourth descendants

For each effective generator, the one-point genus-two descendant at cotangent power four has a main-vertex contribution and three rational-tail contributions. The top power of the cotangent class selects the scalar part of the main vertex. Its multiplier is the universal integral $\int_{\overline{\mathcal M}_{2,1}}\psi_1^4=1/1152$. The remaining three terms use genus-zero localization columns and degree-zero genus-two ancestor moments of powers three, two and one. [Descendant formula](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveQuartic.lean)

The first-order Novikov ring has one square-zero coordinate for each primitive generator. Sewing in the curve-resolved GW theory determines its scalar coefficient in each of these coordinates from the metric and the genus-zero three-point tensors in class zero and the primitive classes. For a primitive class, a separating node can place the class on either side and the other side must have degree zero. Nonseparating sewing gives the induction on genus. The resulting finite comparison determines the scalar correlator for arbitrary insertions at every stable arity. The coordinate sewing theorem also applies to ungraded scalar data over the localized field. Applying it to geometric GW classes requires a compatible curve-resolved theory. [Finite comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveTruncation.lean) · [Curve-resolved sewing](../../AxiomaticGW/GW/PrimitiveTopologicalPart.lean)

For the fourth descendant the rational point-target DVV relation, the genus-zero volume normalization and the elliptic cotangent relation give the factor $1/1152$. A coefficient map preserving the cotangent line and proper integration transports this calculation to the localized field. One geometric identification of the degree-zero surface class with the rational graph supplies all its one-marked ancestor moments. The resulting comparison retains the rational strata and Hodge realization, the stable-map rational-tail law and three genus-zero toric two-point columns for the chosen curve. [DVV normalization](../../AxiomaticGW/GKM/Fixtures/GenusTwoQuarticNormalization.lean) · [Coefficient change](../../AxiomaticGW/GKM/Fixtures/GenusTwoCotangentBaseChange.lean) · [Geometric comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveGraphComparison.lean)

The 26 native toric basis insertions span six primitive curve classes. Each exported numerator and denominator is compared in the full two-character field before regular specialization. The ordinary hyperplane descendant in the plane line class is $-1/960$ and the unit descendant in the fiber of $F_1$ is $-1/120$. For examples with ordinary value zero, changing a coefficient of the native function can still invalidate the certificate. [Native replay](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveQuarticReplay.lean) · [Archived field values](../../environments/gkm-genus-two-primitive-quartic.json)

### Two-marked top ancestors at primitive curve degree

The dimension of $\overline{\mathcal M}_{2,2}$ is five. When the two cotangent powers add to five, only the degree-zero cohomological part of the primitive curve coefficient contributes to the ancestor. It is the first-order toric topological field theory evaluated on both insertions, multiplied by the corresponding rational integral. For ordered powers $(0,5)$, $(1,4)$ and $(2,3)$, these integrals are $1/1152$, $1/384$ and $29/5760$. Exchanging the markings preserves each integral. The Lean calculation uses rational DVV, the three-point volume and the elliptic one-point normalization. The surface comparison assumes the rational class map preserves the two cotangent lines and integration. [Top ancestors and moment table](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitivePairTopAncestor.lean)

For stable-map descendants in a primitive class, one positive tail can attach at either marking. At total power five the comparison has five degree-zero terms. In each term the other marking retains its insertion and cotangent power. The comparison uses rational-tail intersection and the genus-zero two-point localization columns for the marked basis states. [Comparison for arbitrary stable arity](../../AxiomaticGW/GW/Descendants/PrimitiveMarkings.lean)

One geometric identity determines all five degree-zero ancestors. It identifies the unintegrated constant-map class with a sum over torus fixed points. On each component both insertions evaluate at the same point, and the two tangent weights supply the two Hodge factors. A rational class map preserving the cotangent lines and integration, together with the stated stable-curve relations, then determines the integral for every ordered pair of powers. With two unit insertions its ordinary specialization vanishes outside total cotangent degree three. At ordered powers $(1,2)$ it is $21(9-k)/5760$ on the blowup of the plane at $k=0,1,2$ points. [Constant-map class and hypotheses](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairGeometry.lean) · [Rational Hodge moments](../../AxiomaticGW/GKM/Fixtures/GenusTwoPairHodgeMoments.lean) · [Unit specialization](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairUnit.lean)

The native archive covers the zero curve class with two unit insertions at each of the 21 ordered pairs $(a,b)$ satisfying $a+b\le5$, on all three surfaces. Replay checks the full two-character polynomial and its ordinary value in all 63 cases. The archive was computed with Sage 10.9, admcycles 1.4, and `gkm_localization` revision `a09c6625b280312721c5e0f2f915791781339aa5`. Its SHA-256 is `59694d514508147769e350bfd8c1529f4658d941e39c3060e9ce64dffe1bae81`. [Native archive](../../environments/gkm-genus-two-classical-pair-units.json) · [Lean replay](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairUnitReplay.lean)

From the repository root, regenerate the report with `GKM_PRODUCER` set to the pinned producer checkout. The last two commands replay the archived report offline.

```sh
report=environments/gkm-genus-two-classical-pair-units.json
replay=AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairUnitReplay.lean
sage -python scripts/gkm_genus_two_classical_pair_units.py explore --producer "$GKM_PRODUCER" --output /tmp/gkm-classical-pair-units.json
cmp "$report" /tmp/gkm-classical-pair-units.json
python3 scripts/gkm_genus_two_classical_pair_units.py replay "$report" --output "$replay" --check
lake build AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairUnitReplay
```

For the same zero curve class and the same 21 cotangent splits, a second archive retains every ordered toric basis pair. The 189 plane, 336 one-point blowup, and 525 two-point blowup entries include all 48 nonzero ordinary values. The ordinary reconstruction uses the original string, dilaton and divisor equations, the initial Belorousski–Pandharipande equation and the one-marked square relation. The equivariant comparison uses constant-map localization with the rational Hodge relations. The two constructions agree for all powers. [Ordinary reconstruction](../../AxiomaticGW/Surfaces/GenusTwoClassicalPairs.lean) · [Comparison](../../AxiomaticGW/GKM/Fixtures/GenusTwoClassicalPairComparison.lean) · [All 1,050 native fractions](../../environments/gkm-genus-two-classical-pair-basis.json)

The all-basis archive uses the same producer and has SHA-256 `33f9dd559a6c36a399d76a78906462c85253ad2c93c0a4137736f48083ef57d2`. Offline validation uses the archived signed tangent characters and basis restrictions to check each rational function as well as its specialization.

```sh
report=environments/gkm-genus-two-classical-pair-basis.json
sage -python scripts/gkm_genus_two_classical_pair_basis.py explore --producer "$GKM_PRODUCER" --output /tmp/gkm-classical-pair-basis.json
cmp "$report" /tmp/gkm-classical-pair-basis.json
python3 scripts/gkm_genus_two_classical_pair_basis.py check "$report"
lake build AxiomaticGW.GKM.Fixtures.GenusTwoClassicalPairComparison
```

For a fixed primitive curve and two basis states, the sum of the topological term and the five degree-zero corrections gives the descendant under these geometric inputs. The native archive contains all six ordered distributions of total cotangent power five for one chosen pair of states on each of the six primitive curves. For example, on a plane line the archive gives $7/480$ at $\tau_2(1),\tau_3(H)$. On the two-point blowup it gives $(11x^3-16x^2y)/2880$ at $\tau_2(E_1),\tau_3(E_2)$ on the strict transform of the line. The latter specializes to zero, so comparing the full field element detects errors that an ordinary comparison would miss. [Stable-map formula](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitivePairGeometry.lean) · [Exact native values](../../environments/gkm-genus-two-primitive-pair-top.json)

### Primitive descendants at arbitrary cotangent power

For a primitive curve of anticanonical energy $e$, a basis insertion of codimension $c$, and any cotangent power $k\ge4$, the full two-character wall formula is homogeneous of degree $c+k-e-2$. At $k\ge5$ it is a polynomial. The squared flag characters on every contributing wall belong to $\{x^2,y^2,(x-y)^2\}$. Their elementary symmetric functions give a recurrence in $k$ that advances by six and uses the three preceding powers of the same parity. Powers six through eleven initialize the recurrence. Power five has its own initial value because the collision term can survive there. Lean compares all 130 additional initial polynomials at powers seven through eleven to the wall formula. [Character degree](../../AxiomaticGW/GKM/Fixtures/PrimitiveCharacterDegrees.lean) · [Recurrence](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveHighRecurrence.lean) · [Sage seed archive](../../environments/gkm-genus-two-primitive-high-seeds.json)

Setting both characters to zero gives $1/128$ for the plane line with $\tau_5(1)$ and zero for every other primitive one-marked request with $k\ge5$. Identification of the wall polynomial with a stable-map descendant uses the degree-zero graph realization, rational-tail comparison, toric pairing and the four genus-zero two-point columns specified by the chosen power. [Polynomial and specialization](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveHighPolynomial.lean) · [Stable-map hypotheses](../../AxiomaticGW/GKM/Fixtures/GenusTwoPrimitiveGraphComparison.lean)
