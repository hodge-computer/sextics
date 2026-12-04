# Draft proof sketch for `one-reflection-skew`

> **Status: incomplete draft proof sketch.** This submission does **not** solve `one-reflection-skew` and does **not** claim an accepted certificate. Four helper modules compile with zero `sorry` and formalize the complete algebraic reduction from the protected six-variable polynomial certificate down to the Hermite-reduced one-row physical-cover residual of `fqlx` and `benediamond`. The single remaining genuinely open mathematical milestone is isolated as `OneReflectionSkew.exists_reduced_residual_primitive` (`sorry`) in [`Solution.lean`](Solution.lean).

## Target and mathematical overview

The protected instance in [`instance.rec`](instance.rec) (see also the [motivation](why.md)) asks for a pole-order \(q = 1\) rational vector-field certificate (`HodgeComputer.HasCertificate`) for the target monomial \(A = X_0^3 Y_0^3\) on the smooth projective sextic fourfold \(X \subset \mathbb{P}^5\) cut out by

\[
F = X_0^6 + X_0^3 X_1 Y_0 Y_1 + \frac{1}{7} X_0 X_1 Y_0^3 Y_1 - \frac{1}{7} X_0 X_1 Y_0 Y_1^3 + X_1^6 + X_1^3 X_2 Y_0 Y_1 + X_2^6 + Y_0^6 + Y_1^6 + Y_2^6.
\]

As established in [Discussion #127](https://github.com/hodge-computer/sextics/discussions/127), the skew coupling \(\frac{1}{7} X_0 X_1 Y_0 Y_1 (Y_0^2 - Y_1^2)\) breaks the hidden \(Y_0 \leftrightarrow Y_1\) exchange that powered the [unskewed one-reflection solution](../one-reflection/solution.md), cuts the projective diagonal symmetry group down to \(G_{24} = \langle \tau, s_1, r_6 \rangle\) of order \(24\), and puts the target residue in a rational conjugate Hodge pair of Hodge numbers \((0, 47, 154, 47, 0)\) that is family-level Higgs-irreducible on the \(G_{24}\)-invariant locus ([Comment 10](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19869131), using the weight-four Higgs lemma of [Chapter 3D, §3D.8](../../docs/03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family)). Unconditional low-degree exclusions show every legal certificate denominator has degree at least \(7\) ([Comment 1](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19049585), [Comment 2](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19051428), [Comment 9](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19345488)), and all pure-character Jacobian degree-\(7\) denominators are excluded over \(\mathbb{C}\) ([Comment 6](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19080252), [Comment 10](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19869131)).

The sharpest constructive formulation to date is the physical-cover and Gauss–Manin / twisted elliptic companion reduction developed by `fqlx` ([Comment 6](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19080252), [Reply 6.1](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19108825), [Reply 6.3](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19113830)) and simplified by `benediamond` ([Reply 6.4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19129985)). This draft formalizes that entire reduction pipeline in Lean 4 without a single `sorry` — including irreducibility, legal denominator clearing, homogenization, coordinate-chart Piola lifting, `benediamond`'s pole-free Laurent current subtraction, all five universal cubic Hermite reductions, the full rank-two Gauss–Manin connection, `fqlx`'s twisted elliptic companion identities, and normalized-trace descent from arbitrary finite field extensions — leaving only the genuinely open primitive existence problem.

## What is already proved in Lean (zero `sorry`)

### 1. Target structure, irreducibility, and \(G_{24}\) symmetries — [`TargetSymmetry.lean`](TargetSymmetry.lean)

- **Target properties**: proves `HodgeSubmission.F` is nonzero (`skewF_ne_zero`), homogeneous of degree \(6\) (`skewF_isHomogeneous`), has `HodgeSubmission.F.totalDegree` equal to \(6\) (`skewF_totalDegree`), and `HodgeSubmission.A` is homogeneous of degree \(6\) (`skewA_isHomogeneous`, `skewA_homogeneous`).
- **Univariate \(Y_2\)-monic presentation and irreducibility**: constructs the ring equivalence `skewToUni : Poly ≃+* Polynomial Coeff` cycling \(Y_2\) to the univariate variable so that `skewToUni` sends `HodgeSubmission.F` to `skewUniPoly` (`skewToUni_F`). Specializing \((X_0, X_1, X_2, Y_0, Y_1) \mapsto (T + 1, 0, 0, i, 0)\) yields \(Y_2^6 + (T + 1)^6 - 1\), whence `HoldoutConstruction.irreducible_power_add_constant` (from [`HoldoutCover`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/README.md)) establishes `skewUniPoly_irreducible`, `skewF_irreducible`, and `skewF_prime`. Restricting to the \(Y_2\)-axis proves `skewF_not_dvd_pderiv_Y2`, i.e., \(F \nmid \partial_{Y_2} F\).
- **Symmetries and broken exchange**: proves via `HodgeComputer.signChange` (from [`CoordinateChanges.lean`](../../formal/lean/HodgeComputer/CoordinateChanges.lean)) exact invariance of `HodgeSubmission.F` and exact character action on `HodgeSubmission.A` under all generators of \(G_{24}\): \(\tau : (X, Y) \mapsto (X, -Y)\), \(s_1 : (X_1, Y_1) \mapsto (-X_1, -Y_1)\), \(r_{Y_2} : Y_2 \mapsto -Y_2\), \(r_6 : Y_2 \mapsto \zeta Y_2\) (for any \(\zeta^6 = 1\)), and the \(X\)-block involution \(\iota_X : (X_0, X_1, X_2) \mapsto (-X_0, -X_1, -X_2)\). Proves exact breaking of the unskewed hidden exchange `swapY0Y1` (`rename_swapY0Y1_sub`, `rename_swapY0Y1_ne`), and proves the \(s_1\)-sector reduction `certificate_of_Aplus` showing that a certificate for \(A_+ = \frac{1}{2} X_0^3 (Y_0^3 + Y_1^3)\) alone suffices for \(A = A_+ + A_-\).

### 2. Function field, tangent derivations, and legal clearing — [`FunctionFieldClearing.lean`](FunctionFieldClearing.lean)

- **Hypersurface function field**: constructs the integral domain `SkewCoordinateRing` (as `AdjoinRoot skewUniPoly`) and characteristic-zero function field `SkewFunctionField` (as `FractionRing SkewCoordinateRing`), with surjective projection `skewProjection` of exact kernel \((F)\) (`skewProjection_kernel`) and residue map `skewResidueMap`. Proves nonvanishing of all six coordinate images \(x_0, x_1, x_2, y_0, y_1, y_2\) and of the normal derivative \(\partial_{Y_2} F = 6 Y_2^5\).
- **Commuting tangent derivations**: constructs `skewTangent (i : Fin 5)` corresponding to \(\partial_{X_0}, \partial_{X_1}, \partial_{X_2}, \partial_{Y_0}, \partial_{Y_1}\) on \(F = 0\) with \(Y_2\) implicit via `HoldoutConstruction.residueTangent`, and proves `skewTangents_commute` together with exact coordinate actions.
- **Cone-divergence-to-certificate bridge**: using `HoldoutConstruction.residue_solution_clearing`, `residueDivergence_cancel_density`, and `hasCertificate_of_normalized` from [`HoldoutCover`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/README.md) (targeting [`Verify.lean`](../../formal/lean/HodgeComputer/Verify.lean)), proves `hasCertificate_of_cone_divergence`: any five-tuple \(u : \operatorname{Fin} 5 \to K_{\mathrm{skew}}\) satisfying

\[
\sum_{i=0}^4 E_i(u_i) = \frac{5 X_0^3 Y_0^3}{36 Y_2^{11}}
\]

automatically clears to a legal polynomial denominator (`IsRelPrime HodgeSubmission.F D`) and homogenizes to a full `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. Also proves the finite-extension trace-descent form `hasCertificate_of_finite_extension_cone_divergence` via `HoldoutConstruction.finiteNormalizedTrace_derivation`.

### 3. Physical cover, Piola lift, and pole-free Laurent current — [`PhysicalCover.lean`](PhysicalCover.lean)

- **Physical cover coordinates inside `SkewFunctionField`**: defines the \(Y_0 = 1\) chart \((x, r, w, t, z)\), the \(U = x^2\) quotient, and `benediamond`'s physical cover coordinates \(V = r U = X_0 X_1 / Y_0^2\) and \(v = r^{-1} + r w = (X_0^3 + X_1^2 X_2) / (X_0^2 X_1)\) ([Reply 6.4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19129985)). Proves the exact curve equation \(z^6 + P_{\mathrm{phys}}(V, r, v, t) = 0\) (`physical_curve_eq`), the degree-\(18\) physical cover equation \(r^{18} + r^{12} + (v r - 1)^6 - A_{\mathrm{phys}} r^{15} = 0\) (`degree18_cover_eq`), and nonvanishing of both \(A_{\mathrm{phys}}\) and the cubic discriminant \(\delta_{\mathrm{phys}}\) (`A_phys_ne_zero`, `delta_phys_ne_zero`).
- **Exact derivations and divergence-free Piola lift**: constructs the four physical-cover derivations `DV`, `Dr`, `Dv`, `Dt` directly as explicit `SkewFunctionField`-linear combinations of `skewTangent 0 .. 4`, proves their Kronecker-delta identities on \((V, r, v, t)\) and implicit \(z\)-derivatives, and proves `liftCoverField_divergence`: lifting any four-tuple \((q_V, q_r, q_v, q_t)\) through four explicitly divergence-free tangent vectors multiplies the divergence by the exact Jacobian factor \(2 X_1^2 / (X_0^3 Y_0^4)\), transforming \(5 V^2 / (72 r^4 z^{11})\) directly into \(5 X_0^3 Y_0^3 / (36 Y_2^{11})\) (`hasCertificate_of_cover_divergence`).
- **Pole-free Laurent current subtraction**: combining `benediamond`'s explicit current \(\Xi\) and rational primitive \(H = \psi_r A_v^2 / A_r + K\) ([Reply 6.4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19129985)) eliminates every \(A_r\) denominator identically, leaving the explicit pole-free current

\[
q_r^{\mathrm{expl}} = \frac{K(r, v) V}{36 t^2 z^5}, \qquad
q_v^{\mathrm{expl}} = \frac{1}{12 r^4 t z^5} - \frac{(v r - 1)^5 V}{2 r^{18} t^2 z^5},
\]

where \(K(r, v) = 90 \sum_{k=0}^4 \binom{4}{k} \frac{(-1)^{4-k} v^k r^{k-16}}{k - 16}\). Theorem `expl_current_divergence` proves

\[
D_r(q_r^{\mathrm{expl}}) + D_v(q_v^{\mathrm{expl}}) = \frac{5 V^2}{72 r^4 z^{11}} + \frac{5 L(r, v) V^4}{216 t^2 z^{11}}, \qquad L(r, v) := A_r K - \frac{3}{r^4} A_v^2,
\]

yielding `hasCertificate_of_reduced_residual` and its finite-extension trace-descent corollary `hasCertificate_of_finite_extension_residual`.

### 4. Universal cubic Hermite reductions, compact Gauss–Manin connection, and twisted companion — [`HermiteConnection.lean`](HermiteConnection.lean)

- **All five cubic Hermite reductions**: proves `hermite_poly_identity` and `hermite_field_reduction` for \(k \in \{0, 1, 2, 3, 4\}\), giving explicit primitives \(Q_k(V) / (6 a \delta z^5)\) and cohomology coefficients \((m_{k,0}, m_{k,1})\) reducing \(5 V^k / (6 z^{11})\) onto \((1/z^5, V/z^5)\).
- **Rank-two Gauss–Manin connection and compact lift**: defines the four universal \(2 \times 2\) connection matrices \((M_d, M_c, M_b, M_a)\) (proving the Hankel relations \(M_a e_0 = M_b e_1\), \(M_b e_0 = M_c e_1\), \(M_c e_0 = M_d e_1\)) and the physical connection \((N_r, N_v, N_t)\). Reduces `reducedResidualSource` to the Hermite-reduced one-row target

\[
\text{reducedResidualHermiteTarget} = \frac{L(r, v)}{36 t^2 z^5} \bigl((M_a e_1)_0 + (M_a e_1)_1 V\bigr)
\]

(`reducedResidualSource_eq_hermite`, `hasCertificate_of_reduced_residual_hermite`), proves normalized-trace descent from any finite extension (`exists_reduced_residual_hermite_of_finite_extension`), and proves `exists_reduced_residual_hermite_of_compact_connection` and `hasCertificate_of_compact_connection`: any base-only horizontal current \((\mathbf{f}_r, \mathbf{f}_v, \mathbf{f}_t)\) in \((r, v, t)\) solving the two-row compact Gauss–Manin system

\[
(D_r + N_r)\mathbf{f}_r + (D_v + N_v)\mathbf{f}_v + (D_t + N_t)\mathbf{f}_t = \frac{L(r, v)}{36 t^2} M_a e_1
\]

explicitly constructs the vertical primitive \(p_V\) via `physPrim 0 .. 4` and yields `HodgeComputer.HasCertificate`.
- **Twisted elliptic companion identities**: proves all exact algebraic and differential identities of `fqlx`'s quartic cover \(\mathcal{R}(\beta) = 0\) ([Comment 6, §§2–3](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19080252)): `twisted_quartic_identity`, `twisted_quartic_deriv_identity`, `twisted_cubic_weierstrass_identity`, the twisted elliptic curve equation \(\upsilon^2 + M(1 + a \xi^3) = 0\) (`twisted_elliptic_equation`), the exact pullback \(d\xi / (2\upsilon) = -(U + L)/(6 z^5)\,dU\) (`twisted_elliptic_pullback`), and the pushed-source simplification `twisted_pushed_source_identity`.

## Open subgoals (`sorry` inventory)

Because legal denominator clearing, coprimality (`IsRelPrime HodgeSubmission.F D`), homogenization, coordinate lifting, Laurent current subtraction, and Hermite reduction are all proved without `sorry`, the entire open problem reduces to one single milestone:

| Declaration | File | Statement summary | Mathematical roadmap |
| --- | --- | --- | --- |
| `OneReflectionSkew.exists_reduced_residual_primitive` | [`Solution.lean`](Solution.lean) | Existence of `(pV, pr, pv, pt)` in `SkewFunctionField` satisfying `DV pV + Dr pr + Dv pv + Dt pt = reducedResidualHermiteTarget` | Discharge via either (1) a multidirectional base-only compact Gauss–Manin current \((\mathbf{f}_r, \mathbf{f}_v, \mathbf{f}_t)\) in \((r, v, t)\) using `exists_reduced_residual_hermite_of_compact_connection` (note: pure \(r\)-direction currents are excluded with rank \(38/39\) in [Reply 6.4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19129985), and one bounded \(2106\)-parameter space is excluded in [Comment 8](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19167075)), (2) a direct fibre-dependent primitive with moving poles in \((V, z)\), or (3) a primitive over a finite extension \(L / K_{\mathrm{skew}}\) such as `fqlx`'s quartic twisted elliptic companion cover \(\mathcal{R}(\beta) = 0\) ([Comment 6, §4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19080252)) descended via `exists_reduced_residual_hermite_of_finite_extension`. |

## Credits and attribution

- Problem statement, certificate framework ([`Verify.lean`](../../formal/lean/HodgeComputer/Verify.lean), [`CoordinateChanges.lean`](../../formal/lean/HodgeComputer/CoordinateChanges.lean), [`CertificateOperations.lean`](../../formal/lean/HodgeComputer/CertificateOperations.lean)), degree-\(18\) physical cover coordinates, explicit pole-free Laurent current reduction, and \(G_{24}\) Hodge/Higgs analysis: `benediamond` ([Reply 6.4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19129985), [Comment 10](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19869131)).
- Serving twisted elliptic companion correspondence, Hermite reduction, compact connection / rank-\(17\) formulation, and shared [`HoldoutCover`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/README.md) clearing and trace machinery: `fqlx` ([Comment 4](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19057788), [Comment 6](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19080252), [Reply 6.1](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19108825), [Reply 6.3](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19113830)).
- Unconditional degree bounds \(\deg D \ge 7\), pure-sector exclusions, and bounded full-current tests: `rbajaj5` ([Comment 1](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19049585), [Comment 2](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19051428), [Comment 3](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19052407), [Comment 8](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19167075)) and `kejace` ([Comment 9](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19345488)).
- Symmetry obstructions, \(s_1\)-sector split, and cubic-surface / fibration analysis: `DiamondJM` ([Comment 7](https://github.com/hodge-computer/sextics/discussions/127#discussioncomment-19134103)), building on the hidden-reflection observations of `fringewidth`.
- This Lean 4 draft proof sketch and its documentation were prepared with AI assistance.
