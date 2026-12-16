# Native support for a class-valued surface query

The inventory starts from a surface, full effective curve, genus and ordered list of named descendant insertions. It calls the pinned producer's unfiltered `StableMapsGKM.fixed_loci` once for that query. Every returned fixed locus has an entry, including maps whose integrated contributions vanish. Each entry preserves the genera and fixed images of the contracted components, all numbered markings, and the degree of every cover. Its identifier uses a canonical numbering of this coloured multigraph and distinguishes parallel covers. [Inventory adapter](../../scripts/gkm_locus_inventory.py)

## Reproduce the complete native example

On the two-point blowup, take the strict-transform line in full coordinates `[0,0,1]` at genus zero, with ordered insertions `E1, E1, E2, E2`. The native producer enumerates 16 marking distributions. In 15, at least one insertion restricts to zero at its actual fixed point. In the one remaining distribution, markings 1 and 2 meet the first component and 3 and 4 meet the second. Both components are trivalent rational curves. The resulting candidate class on the stabilized four-point space is the raw boundary stratum for `12|34` with coefficient (+1). [Request and native inventory](../../environments/gkm-locus-inventory/strict-line/inventory.json) · [Surviving fixed-locus class packet](../../environments/gkm-locus-inventory/strict-line/classes/b1b728fd024019664ea4c0774c76e8214819125f64669246fd79be962fa72ca8.json)

From the research checkout, set `PRODUCER` to the local `gkm_localisation` checkout or its package directory.

```bash
example=environments/gkm-locus-inventory/strict-line
conda run -n axiomatic-gw-sage python -B scripts/gkm_locus_inventory.py \
  "$example/query.json" --producer "$PRODUCER" \
  --output "$example/inventory.json" --classes "$example/classes" --check

python3 -B scripts/gkm_locus_inventory_replay.py \
  "$example/query.json" "$example/inventory.json" --classes "$example/classes" \
  --require-complete \
  --expected-sha256 10554c9a6cdc7b3c894ccff4bb2e3ab7d6bd6a5431d79f696dbda22a7868c1be \
  --lean-output /tmp/StrictLineInventory.lean
```

For a new query, omit `--check` and choose an output location. Supplying `--classes` also emits a complete request and pre-integration class packet for each supported candidate. `--check` recomputes and compares both the inventory and any requested class files.

The second command runs with ordinary Python and the project Lean toolchain. It checks the request, inventory, classification evidence and each required packet, then emits a single Lean source. In its inventory namespace, `recordedRawClass` is the sum of the supported labelled classes. Each coefficient already contains the full stable-map automorphism denominator. The theorem `realize_inventory` evaluates this sum in any supplied strata realization. An inventory containing only class-level exclusions yields the zero class. [Offline inventory replay](../../scripts/gkm_locus_inventory_replay.py)

Use `--expected-sha256` with the digest obtained independently when the native inventory was acquired. This pins all its bytes, including the list of returned graph IDs. Without an external digest, offline replay checks the graph record it receives and its declared count. A matching digest establishes the identity of that record. Its relation to all geometric fixed loci still depends on the native enumeration. Each record also names the producer revision and source hashes.

With `--require-complete`, an uncovered vertex causes replay to stop. Omitting that option permits a partial replay and yields `supportedRawClass` when any recorded locus remains unresolved. In either mode, replay requires the exact per-ID request and packet for every supported term. [Replay regression tests](../../scripts/test_gkm_locus_inventory_replay.py)

## Read the coverage claim

| Status | Evidence carried by the entry |
| --- | --- |
| `zero_insertion` | The listed marked insertions have exactly zero restriction at their fixed images, so the insertion product kills the fixed-locus class before integration. |
| `zero_vertex_degree` | On an all-stable rational source, the old cotangent powers on a specified component already exceed its dimension. Adding flag powers only increases the degree. |
| `supported_candidate` | The positive-degree map has stable rational contracted components and admits the labelled class export. A candidate can integrate to zero. |
| `uncovered` | The entry records each unsupported vertex or the degree-zero contracted-map geometry. Its possible class contribution remains unresolved here. |

`complete_relative_to_native_enumeration` is true exactly when every map returned by the pinned producer has an explicit class-level exclusion or a supported class request. The record carries the producer's revision and source hashes and the checked surface-frame hash. A completeness proof for the producer's fixed-map enumeration and a geometric identification with the virtual stabilization pushforward remain separate mathematical obligations. [Regression checks](../../scripts/test_gkm_locus_inventory.py)

## Rational loci with unstable ends

Use the [rational adapter](../../scripts/gkm_rational_inventory.py) for a connected positive-degree map with rational contracted vertices and a stable ambient curve. A cycle of covers may give the source positive genus. The adapter checks the original inventory before refining its classifications. A stable rational vertex with excessive old cotangent degree still gives zero. Positive-genus contracted vertices and degree-zero maps still require separate treatment unless an insertion already vanishes.

The version-one `gkm_localization.rational_locus_class` packet retains every moving cover. With signed outgoing weights $w,w'$ and tangent Euler class $e$, the local factors for a marked tip of power $k$, an unmarked tip and a bivalent vertex are respectively $(-w)^k/e$, $w/e$ and $1/((w+w')e)$. A path through bivalent vertices ends at a node or at a marking. A marking at a moving tip contributes its signed weight there. The smoothing series at the other end is independent. Each unmarked tip adds one auxiliary label after the original labels. Keep every codimension of the expanded class, then apply proper forgetful pushforward to those labels. The original map automorphism factor is included once. [Native extraction](../../scripts/gkm_rational_locus_class.py) · [Lean stabilization](../../AxiomaticGW/GKM/StableLocusStabilization.lean)

For the following genus-zero triples, the columns count all native maps, maps eliminated by zero insertions, and remaining class packets. The value is the ordinary specialization of the complete integral. The directories contain the separate query, the original inventory and the supported packets.

| Directory | Surface and curve | Ordered states | Maps | Zero | Packets | Value |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| [plane-triple](../../environments/gkm-locus-inventory/plane-triple) | X0 `[1]` | H, pt, pt | 24 | 21 | 3 | 1 |
| [exceptional-triple](../../environments/gkm-locus-inventory/exceptional-triple) | X1 `[1,0]` | E1, E1, E1 | 8 | 0 | 8 | −1 |
| [marked-tail](../../environments/gkm-locus-inventory/marked-tail) | X2 `[0,0,1]` | E1, E2, E2 | 8 | 7 | 1 | 1 |
| [unmarked-tail](../../environments/gkm-locus-inventory/unmarked-tail) | X2 `[0,0,1]` | E1, E1, E1 | 8 | 7 | 1 | 1 |

### Regenerate with Sage and replay offline

Set `PRODUCER` to the root of the local checkout of `gkm_localisation` at revision `a09c6625b280312721c5e0f2f915791781339aa5`. The first command reproduces the original enumeration. The second checks the rational class packets against the same source. Both use Sage 10.9 and admcycles 1.4. For a fresh export, omit both `--check` flags and use a fresh directory containing your query.

```bash
case_dir=environments/gkm-locus-inventory/exceptional-triple
conda run -n axiomatic-gw-sage python -B scripts/gkm_locus_inventory.py \
  "$case_dir/query.json" --output "$case_dir/inventory.json" --producer "$PRODUCER" --check
conda run -n axiomatic-gw-sage python -B scripts/gkm_rational_inventory.py export \
  "$case_dir/query.json" "$case_dir/inventory.json" --classes "$case_dir/classes" \
  --producer "$PRODUCER" --check
```

With the library and Lean dependencies built locally, the remaining commands need only Python and Lean. The [regression suite](../../scripts/test_gkm_rational_inventory.py) contains the independent inventory digests for all four cases.

```bash
case_dir=environments/gkm-locus-inventory/exceptional-triple
python3 -B scripts/gkm_rational_inventory.py replay \
  "$case_dir/query.json" "$case_dir/inventory.json" --classes "$case_dir/classes" \
  --require-complete --expected-sha256 a3a985edf17c6bed6bb8199f2dcd7039b48ecdcdc181df238c5bea5da6e95bd3 \
  --lean-output /tmp/ExceptionalTriple.lean
lake env lean -DwarningAsError=true /tmp/ExceptionalTriple.lean
```

For an individual locus, use the [mixed path](../../environments/gkm-rational-loci/mixed-tails-request.json) or [parallel cycle](../../environments/gkm-rational-loci/parallel-cycle-request.json) request. The former includes a marked tip with a cotangent, an unmarked tip and a bivalent vertex. The latter contracts two parallel covers to a loop.

```bash
locus=environments/gkm-rational-loci/mixed-tails
python3 -B scripts/gkm_rational_locus_replay.py "$locus-request.json" "$locus.json" \
  --lean-output /tmp/MixedTails.lean
lake env lean -DwarningAsError=true /tmp/MixedTails.lean
```

### What the certificates prove

* `stabilizedValue_pairing` pulls any test class on the original marking set through the forgetful tower. With no nodes upstairs, `integrate_stabilizedValue` evaluates the full class using leg-psi compatibility, fundamental normalization and the genus-zero psi formula. For example, forgetting the fourth marking of the unmarked-tail case kills the degree-zero term and integrates the fourth cotangent to one.
* `realize_inventory` sums the stabilized terms in the original arity. If an uncovered locus remains, replay without `--require-complete` exposes only `supportedClass`. Otherwise it exposes `recordedClass`. The original inventory's counts precede refinement. Read the replay receipt for the refined counts.
* For a genus-zero curve with coordinate sum one, `single_cover_support` checks the duplicate-free list of incidences against every wall of that class and every distribution of numbered markings. `covers_fixed_graph` derives coverage of any genus-zero `FixedGraphSupport` over that wall table. Even a missing zero contribution invalidates this check. The argument uses positivity of the wall classes, distinct endpoints and the genus-zero vertex count. [Single-cover proof](../../AxiomaticGW/GKM/SingleCoverInventory.lean)
* For complete primary triples in the first positive energy window, `primitive_request` fixes the curve and ordered states. `complete_cubic` proves exact cancellation in the character field. For instance the eight exceptional terms have individual poles. Their sum is $-1$. `integrate_inventory` identifies the integral of the realized sum and `ordinary_inventory` specializes it. Given connected degree-zero cohomology and the stated realization laws, `semisimple_inventory` identifies the class with the full moving-frame action on the three-point curve. This step uses its dimension zero and normalized volume.

The [three-point interface](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketThreePoint.lean) includes the zero class and all first positive energy classes, namely the plane line, the exceptional curve on the one-point blowup, and all three generators on the two-point blowup. `PrimitiveNovikovWindow.three_point_gw` transfers the primary comparison to the specified ordinary query. `three_point_descendant` applies the certified frame, jet and native two-point calibration to arbitrary regular states with powers zero or one independently at the three markings. It proves the required ancestor specializations internally. This descendant comparison concerns the packet action. The inventory comparison above concerns primary triples.

The ordinary GW conclusion requires the identified surface theory, divisor, string and dilaton laws, WDVV with its marked pullbacks, and the line and exceptional seeds. The descendant conclusion also uses the stable-map rational-tail intersection law. The formal map from the fan to geometric fixed loci and virtual localization with stabilization still require geometric justification. For general curves the enumeration remains external evidence. The three-point comparison gives no inference from a scalar integral to a class on higher-dimensional moduli spaces.

## One-marked elliptic covers

Use this adapter for genus one with one insertion and a generator of the effective curve monoid. In particular, the elliptic component is a contracted vertex. The map has one moving edge. [Lean support proof](../../AxiomaticGW/GKM/EllipticCoverInventory.lean) · [Native packets](../../environments/gkm-elliptic-covers)

The class on $\overline{\mathcal M}_{1,1}$ has the form $A\,1+B\psi_1$. The integral detects only $B/24$. All three primary examples give the same integral, yet the two blowup classes have opposite fundamental coefficients.

| Archive | Surface | Full curve | Insertion | Maps | Terms | $A$ | $B$ | Integral |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| [plane](../../environments/gkm-elliptic-covers/plane/query.json) | X0 | `[1]` | pt | 12 | 48 | 0 | 0 | 0 |
| [exceptional](../../environments/gkm-elliptic-covers/exceptional/query.json) | X1 | `[1,0]` | E1 | 4 | 16 | 1 | 0 | 0 |
| [strict-line](../../environments/gkm-elliptic-covers/strict-line/query.json) | X2 | `[0,0,1]` | E1 | 4 | 16 | −1 | 0 | 0 |
| [exceptional-psi](../../environments/gkm-elliptic-covers/exceptional-psi/query.json) | X1 | `[1,0]` | $\tau_1(E_1)$ | 4 | 12 | $-x-y$ | 2 | $1/12$ |
| [exceptional-square](../../environments/gkm-elliptic-covers/exceptional-square/query.json) | X1 | `[1,0]` | $\tau_2(E_1)$ | 4 | 8 | $-2xy$ | 0 | 0 |
| [second-exceptional-cubic](../../environments/gkm-elliptic-covers/second-exceptional-cubic/query.json) | X2 | `[0,1,0]` | $\tau_3(E_2)$ | 4 | 6 | 0 | $y^2$ | $y^2/24$ |
| [ruling](../../environments/gkm-elliptic-covers/ruling/query.json) | X1 | `[0,1]` | $\tau_1(\mathrm{pt})$ | 8 | 24 | $2x-2y$ | −2 | $-1/12$ |
| [plane-high](../../environments/gkm-elliptic-covers/plane-high/query.json) | X0 | `[1]` | $\tau_4(1)$ | 12 | 18 | 0 | −6 | $-1/4$ |
| [strict-line-high](../../environments/gkm-elliptic-covers/strict-line-high/query.json) | X2 | `[0,0,1]` | $\tau_5(E_1)$ | 4 | 6 | $x^4y$ | $-x^4$ | $-x^4/24$ |

In the exceptional square, four nonzero integrals cancel. The last row has a nonzero equivariant integral that specializes to zero. These two cases distinguish cancellation over the coefficient field from taking an ordinary limit.

### Reproduce the elliptic comparison

Set `PRODUCER` as in [the rational workflow](#regenerate-with-sage-and-replay-offline). Both live commands use the pinned checkout. For a new case, put the query in a fresh directory and omit the two `--check` flags.

```bash
case_dir=environments/gkm-elliptic-covers/exceptional-psi
conda run -n axiomatic-gw-sage python -B scripts/gkm_locus_inventory.py \
  "$case_dir/query.json" --output "$case_dir/inventory.json" --producer "$PRODUCER" --check
conda run -n axiomatic-gw-sage python -B scripts/gkm_elliptic_cover_class.py \
  "$case_dir/query.json" "$case_dir/inventory.json" --producer "$PRODUCER" \
  --output "$case_dir/classes.json" --check
```

With the Lean library built, replay uses only local files, Python and Lean. The SHA-256 here belongs to the exceptional descendant inventory. Use the corresponding [independent pin](../../scripts/test_gkm_elliptic_cover.py) when changing archives.

```bash
python3 -B scripts/gkm_elliptic_cover_replay.py \
  "$case_dir/query.json" "$case_dir/inventory.json" "$case_dir/classes.json" \
  --expected-sha256 c22ca8910a798500c68782ded4f591d38a7e58b9172dc569278fe692f739da9e \
  --require-comparison --lean-output /tmp/EllipticCover.lean
lake env lean -DwarningAsError=true /tmp/EllipticCover.lean
```

The [exporter](../../scripts/gkm_elliptic_cover_class.py) calls the pinned producer's private `_localization_factors` and checks its top integral. It separately obtains the moving factors when a zero restriction causes early return. Sage and admcycles check each Hodge monomial on the one- or two-marked elliptic curve and its proper pushforward. These shared computations supply candidate data. The [offline generator](../../scripts/gkm_elliptic_cover_replay.py) emits and audits the following Lean proofs.

1. `covers_fixed_graph` and `single_cover_support` check the full, duplicate-free list of genus and marking placements on every wall of the specified class. The preliminary inventory still labels positive-genus components as uncovered. The elliptic replay processes every row, even one with a zero insertion.
2. `packet_binding` pairs each incidence with its own toric factors and complete ordered expansion. The flag weight $w$ points outward from the elliptic vertex. At the opposite end an empty tip contributes $-w$ and a tip carrying the mark contributes $w^m$. The Hodge numerator is $uv-(u+v)\lambda_1$ for the two tangent characters $u,v$. The endpoints have different genera and the cover has one sheet, giving symmetry order one. [Expansion and reduction](../../AxiomaticGW/GKM/EllipticCoverContribution.lean)
3. If the mark lies on the elliptic component, keep its original cotangent power upstairs and forget the flag. Otherwise the flag becomes the marking. `realize_inventory` sums the resulting classes. `Laws.of_operations` derives the needed pushforwards from connected degree zero, cotangent and gluing compatibility, the two elliptic divisor identities and rational three-point volume. [Stabilization](../../AxiomaticGW/GKM/EllipticCoverStabilization.lean)
4. `hodge_inventory` evaluates the existing surface Hodge CohFT on the elliptic projector at each vertex. It requires a Hodge Chern polynomial with its naturality and gluing laws, and $\lambda_1=\psi_1$ on the one-marked curve. [Projector evaluation](../../AxiomaticGW/GKM/Fixtures/EllipticCoverHodge.lean)
5. `cover_permutation` checks the list of wall indices, elliptic endpoints and marking placements. `factor_order` identifies the five toric factors, marking choice and power for each address. Together they give `canonical_inventory`, equality with the [fan sum](../../AxiomaticGW/GKM/Fixtures/EllipticCoverFan.lean) before imposing stabilization laws.
6. The [class comparison](../../AxiomaticGW/GKM/Fixtures/EllipticCoverComparison.lean) uses the realized elliptic strata and two divisor relations in `EllipticRealization`. The ordered loop has raw gluing normalization. The primary class is the moving trace. At power one the ancestor acquires a raised two-point tail. At power $m+2$, the two surviving terms are the [curve-zero packet](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketEllipticHigher.lean) evaluated on the raised columns $m$ and $m+1$, with a cotangent on the lower column. The trace and equivariant integral also have separate rational-function proofs.
7. `ordinary_native` proves that the exact native fraction specializes to the rational value of the identical ordinary query. It uses no geometric realization. `ordinary_inventory` transfers the result to the integrated class under the stabilization laws and the cotangent volume $1/24$. Individual summands can have poles. The [ordinary comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveEllipticSpecialization.lean) uses the anticanonical commutator for higher columns. The [GW interpretation](../../AxiomaticGW/GKM/Fixtures/PrimitivePacketEllipticGW.lean) additionally requires the identified surface theory, its seeds and reconstruction laws and the stable-map rational-tail intersection formula.

### Reading the comparison scope

Use `--require-comparison` for every nonnegative power in the six generator directions. The receipt gives the exact two-character `native_integral`, its checked `ordinary_value` as a numerator and positive denominator, and the class theorem in `semisimple_comparison`. For the exceptional descendant above, `ordinary_value` is `[1, 12]`. Read `comparison_scope` to determine which construction it compares.

| Scope | Curve and power | Comparison |
| --- | --- | --- |
| `bounded_packet` | Plane line, X1 exceptional curve and all three X2 generators, every power | `semisimple_inventory` for primary insertions or `descendant_class_inventory` for positive powers. `descendant_inventory` identifies the integral with the full calibrated packet recursion. |
| `primitive_graph` | X1 ruling, powers zero and one | `primitive_class_inventory` compares the primitive graph including the classical tail at power one. |
| `classical_packet_with_tails` | X1 ruling, powers two and above | `descendant_class_inventory` compares the two raised columns on the curve-zero packet. |

The ruling has energy two and lies beyond the first X1 window. The standalone inventory command above still rejects that direction with `--require-bounded-packet`. For the complete bounded recursion use [the energy-two replay with `--cover`](GKMExchange.md#energy-two-on-the-one-point-blowup). It compares the one-marked class and its integral with the submitted X1 packet at every power. Geometric identification of the fixed loci, their virtual normal factors and the stabilization pushforward remains external.

### Using the comparison from Lean

For example, the following proof keeps the full ruling class and the point insertion fixed while leaving the power arbitrary. It uses only the algebraic specialization and the ordinary query evaluator.

```lean
import AxiomaticGW.GKM.Interoperability

open AxiomaticGW AxiomaticGW.GKM EquivariantCoefficients PrimitiveNovikovWindow
open SmallQuantumGeneratorComparison (generator state)

example (n : ℕ) :
    ∃ c, Specializes (ellipticValue .hirzebruchOne 1 3 n) c ∧
      SurfaceGenusOne.queryValue? (⟨1, ![0,1], [⟨.point, n⟩]⟩ : SurfaceQuery .hirzebruchOne) = some c := by
  have hb : generator .hirzebruchOne 1 = ![0,1] := by decide +kernel
  have hs : state .hirzebruchOne 3 = .point := by decide +kernel
  simpa only [hb, hs] using ellipticValue_query .hirzebruchOne 1 3 n
```

Use `PrimitiveNovikovWindow.elliptic_cover_integral` to start with the fan sum in a realized cohomology model. For the stable-map interpretation, `PrimitiveNovikovWindow.elliptic_cover_gw` lists the additional geometric inputs.

## Two-marked elliptic covers

The [version-one class adapter](../../scripts/gkm_elliptic_pair_class.py) handles two **ordered** basis insertions in genus one on any of the six generator curves of X0, X1 and X2. The producer enumerates labelled fixed maps and computes their integrals. The adapter constructs the class terms from the fan and checks the monomial integrals and stabilization with admcycles. The Lean certificate checks the terms before integration, including zero restrictions and terms below top degree.

| Archive | Target and curve | Ordered insertions | Maps | Terms | Equivariant integral | Ordinary limit |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| [plane](../../environments/gkm-elliptic-pairs/plane/query.json) | X0 `[1]` | $H,\mathrm{pt}$ | 24 | 120 | 0 | 0 |
| [exceptional](../../environments/gkm-elliptic-pairs/exceptional/query.json) | X1 `[1,0]` | $\tau_1(E_1),E_1$ | 8 | 26 | $-1/12$ | $-1/12$ |
| [strict-line](../../environments/gkm-elliptic-pairs/strict-line/query.json) | X2 `[0,0,1]` | $H,\tau_1(E_2)$ | 8 | 26 | $-1/12$ | $-1/12$ |
| [both](../../environments/gkm-elliptic-pairs/both/query.json) | X1 `[1,0]` | $\tau_1(E_1),\tau_1(1)$ | 8 | 18 | $1/12$ | $1/12$ |
| [power5](../../environments/gkm-elliptic-pairs/power5/query.json) | X1 `[1,0]` | $\tau_5(E_1),E_1$ | 8 | 10 | $xy(x-y)^2/12$ | 0 |
| [ruling](../../environments/gkm-elliptic-pairs/ruling/query.json) | X1 `[0,1]` | $\mathrm{pt},\tau_1(H)$ | 16 | 52 | $-1/12$ | $-1/12$ |

### Replay a pair offline

From the research checkout, with the Lean dependencies and the [interoperability target](../../AxiomaticGW/GKM/Interoperability.lean) built, use ordinary Python. The two SHA-256 pins check the exact bytes of the native inventory and class packet independently. Use the corresponding pins in [the regression suite](../../scripts/test_gkm_elliptic_pair.py) for another archive.

```bash
case_dir=environments/gkm-elliptic-pairs/exceptional
python3 -B scripts/gkm_elliptic_pair_replay.py \
  "$case_dir/query.json" "$case_dir/inventory.json" "$case_dir/classes.json" \
  --expected-sha256 74dab0273c960b720486e8b6cc6b09b374768ab1c77ef3feae35a0e426c7718d \
  --expected-packet-sha256 d8f3c405e42f53dfc6f0b250510347cd4a5cb1143d07867169ee497513c8f1fb \
  --lean-output /tmp/PairExceptional.lean
```

The JSON receipt identifies the query, producer revision, both hashes, exact rational function, ordinary value, Lean namespace and audited statements. Open the emitted file to inspect their hypotheses. The replay needs neither a producer checkout nor Sage. To reproduce the native checks, set `PRODUCER` to the pinned checkout and run the following in the Sage environment.

```bash
case_dir=environments/gkm-elliptic-pairs/exceptional
conda run -n axiomatic-gw-sage python -B scripts/gkm_locus_inventory.py \
  "$case_dir/query.json" --producer "$PRODUCER" --output "$case_dir/inventory.json" --check
conda run -n axiomatic-gw-sage python -B scripts/gkm_elliptic_pair_class.py \
  "$case_dir/query.json" "$case_dir/inventory.json" --producer "$PRODUCER" \
  --output "$case_dir/classes.json" --check
```

For a new request, create a fresh directory with a version-one query. Preserve the full curve vector and the slot order in `insertions`. Set `case_dir` accordingly, omit both `--check` flags on first export and retain the hashes of the new files for replay. The general inventory can report a positive-genus vertex as uncovered. The dedicated [pair replay](../../scripts/gkm_elliptic_pair_replay.py) checks its contributions.

### What the pair certificate establishes

1. `labelled_request`, `covers_fixed_graph`, `incidence_order` and `packet_binding` tie the ordered claim and every row to the [fan](../../AxiomaticGW/GKM/Fixtures/EllipticPairFan.lean). There are two orientations and four distributions of the two labels per active wall. Equal state labels still have distinct marking numbers.
2. Write $w$ for the tangent weight leaving the elliptic vertex. Its smoothing pole is $(w-\psi)^{-1}$ and the numerator is $uv-(u+v)\lambda_1$ for the two tangent characters $u,v$. If the opposite end is empty, it contributes $-w$ and the elliptic flag is forgotten by proper pushforward. One opposite mark of power $m$ contributes $w^m$ and replaces the flag in its original slot. Two opposite marks contribute $(-w)^{-1}$ and a separating pushforward with a three-pointed rational tail. A positive cotangent power on that tail kills the term. [Stabilization](../../AxiomaticGW/GKM/EllipticPairStabilization.lean) · [Hodge evaluation](../../AxiomaticGW/GKM/Fixtures/EllipticPairHodge.lean)
3. `hodge_inventory` and `calibrated_inventory` give equalities on $\overline{\mathcal M}_{1,2}$. Write $D_{a,b}$ for the stabilized fan and $A_k,B_k$ for the classical surface Hodge CohFT with the raised genus-zero two-point column of power $k$ in the first or second slot. The [two increments](../../AxiomaticGW/GKM/Fixtures/EllipticPairRecursion.lean) and [iteration](../../AxiomaticGW/GKM/EllipticPairIteration.lean) give

$$
D_{a,b}=D_{0,0}\psi_1^a\psi_2^b
+\sum_{k=0}^{a-1} A_k\psi_1^{a-1-k}\psi_2^b
+\sum_{k=0}^{b-1} B_k\psi_1^a\psi_2^{b-1-k}.
$$

Each empty sum is zero. A generator class supports at most one positive tail. The correction from the section of the forgetful map appears precisely at initial power zero. The [class comparison](../../AxiomaticGW/GKM/Fixtures/EllipticPairDescendant.lean) works for arbitrary powers under the [geometric laws](../../AxiomaticGW/GKM/EllipticPairVolumes.lean) and the Hodge identification $\lambda_1=\psi_1$ on the one-marked elliptic curve. It takes its primitive primary class from the fan. The current linear R-matrix jet alone does not determine the full two-marked class.

4. `integrate_inventory` identifies the integral of the recorded class with the exact equivariant total. `ordinary_native` checks regularity of that total at zero weights and the ordinary genus-one query independently. For example, the fifth-power case has nonzero equivariant value and vanishing ordinary limit. The [ordinary GW interpretation](../../AxiomaticGW/GKM/Fixtures/EllipticPairGW.lean) uses the existing WDVV, Getzler, seed and rational-tail hypotheses.
5. `geometric_inventory` identifies the equivariant integral with the stable-map descendant **conditionally**. It requires rational-tail intersection, localization of the stabilized primary class, the degree-zero Hodge comparison, metric agreement and localization of the two-point columns for $k<a$ or $k<b$ at the respective marks. Numerical agreement alone cannot establish the virtual localization and stabilization theorem.

6. `packet_inventory` uses a [certified semisimple frame and jet](../../AxiomaticGW/GKM/Fixtures/EllipticPairPacket.lean) with both curve zero and the requested class retained. The required loop order is at least two, the dimension of $\overline{\mathcal M}_{1,2}$. The proof expands the [packet evaluator](../../AxiomaticGW/GKM/PacketPrimitivePair.lean) in either processing order. Compare the primary class for $a+b\leq 2$ and, for positive total power, the [classical tensor on ordered basis pairs](../../AxiomaticGW/GKM/Fixtures/EllipticPairFrame.lean). The other inputs are the raised two-point columns. For the five directions in the first positive energy window, replay uses `PrimitivePacketTails.calibration_column`. The X1 ruling requires a calibration supplied for its full class. In the first slot only $k<a$ with $a-1-k+b\leq2$ can contribute. In the second only $k<b$ with $a+b-1-k\leq2$ can contribute. The witness for each class comparison may use a [checked combination of rational relations](../../AxiomaticGW/GKM/SurfacePacketLocalizationComparison.lean). The [quadratic replay](GKMExchange.md#quadratic-calibration-and-two-ordered-elliptic-insertions) now supplies that jet in all five retained directions.

7. `submitted_pair` binds the exact version-two calibration and inventory. The [moment reduction](../../AxiomaticGW/GKM/Fixtures/EllipticPairPacketMoments.lean) uses multilinearity on the ordered basis. The marking outside a primitive tail retains its power, so each classical test has total degree at least $\min(a,b)$. If both powers exceed two the packet vanishes. The [integrated comparison](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticComparison.lean) covers all powers for the certified quadratic jet in the first window. At zero powers it compares the [nineteen graph contributions](../../AxiomaticGW/GKM/Fixtures/PrimitiveQuadraticContraction.lean) to the [primary fan integral](../../AxiomaticGW/GKM/Fixtures/EllipticPairPrimaryIntegral.lean). The [classical cancellation](../../AxiomaticGW/GKM/Fixtures/EllipticPairTopIntegral.lean) handles a bare correction when just one marking has positive power. Neither equality is a premise of the submitted claim. The proof uses the specified geometric operations.

8. `submitted_pair_class` identifies the submitted packet with the entire recorded class at the given labelled powers. The [rational-tail calculation](GKMExchange.md#quadratic-calibration-and-two-ordered-elliptic-insertions) recovers the component missed by both cotangent tests. The additional geometric input is injectivity of integration on degree two of the two-marked elliptic space, together with the top-stratum operations even when the integrated test only needs divisors. The proof covers the five retained directions. The ruling on the one-point blowup is outside this quadratic window.

The [energy-two replay with `--pair`](GKMExchange.md#energy-two-on-the-one-point-blowup) binds the X1 ruling inventory to a certified jet which also contains twice the exceptional class. It compares the full ordered class as well as its integral, under the same geometric conditions. The ruling has two walls and sixteen oriented marking assignments. A tail in this class must use the whole ruling. The imported comparison therefore needs primary tensors only at zero and the ruling.
