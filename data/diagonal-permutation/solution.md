# Simultaneous permutations · standard sector — draft proof sketch

> **Status: incomplete proof sketch (draft).** This submission does **not** prove `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A` unconditionally. Every symmetry reduction, linear coordinate transport, Eisenstein irreducibility proof, birational Piola lift, common-denominator clearing, and degree-\(3\) canonical-trace reduction is formally proved in Lean 4 with zero `sorry`, isolating the entire remaining open mathematical gap in a **single** named `sorry` milestone (`CanonicalTrace.canonical_trace_primitive_exists` in [`CanonicalTrace.lean`](CanonicalTrace.lean)).

## 1. Target and overall architecture

The fixed target in [`instance.rec`](instance.rec) (see [motivation](why.md)) is the smooth sextic fourfold \(X = \{F = 0\} \subset \mathbb{P}^5_{\mathbb{C}}\) with pole order \(q = 1\), equation
\[
F = \sum_{i=0}^{2}(X_i^6 + Y_i^6)
  + \frac{5}{7} \sum_{0 \le i < j \le 2} X_i X_j (X_i^2 + X_j^2) Y_i Y_j
  + \frac{5}{11} \sum_{\{i,j,k\}=\{0,1,2\}} X_i X_j (X_i^2 + X_j^2) Y_k^2
  + \frac{5}{13} \sum_{\{i,j,k\}=\{0,1,2\}} X_k^2 Y_i Y_j (Y_i^2 + Y_j^2),
\]
and target numerator
\[
A = X_0^3 Y_0^3 - X_1^3 Y_1^3.
\]
Here \(F\) is invariant under the nonabelian group \(S_3 \times \langle\tau\rangle\), where \(S_3\) acts simultaneously on \((X_0, X_1, X_2)\) and \((Y_0, Y_1, Y_2)\) and \(\tau : (X, Y) \mapsto (X, -Y)\) negates the \(Y\)-block. Every simultaneous permutation has determinant \(+1\) on \(\mathbb{C}^6\), so the group action preserves the residue volume form without an extra sign; the target \(A\) spans the \((01)\)-anti-invariant line \(\operatorname{std}_-\) inside the two-dimensional standard representation \(\operatorname{std} = \operatorname{std}_+ \oplus \operatorname{std}_-\).

Following the source-preserving transposition reduction of `benediamond` ([Discussion #177, Comment 1](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19150562)) and the reflection-chart and canonical-trace framework of `kmehltretter82` ([Discussion #177, Comment 3](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19789474)), [`Solution.lean`](Solution.lean) chains four flat helper modules:

1. [`Symmetry.lean`](Symmetry.lean) (sorry-free): complete \(S_3 \times \langle\tau\rangle\) invariance, irreducibility and primality of \(F\), general \((01)\)-antisymmetrization, exact equivalence `hasCertificate_A_iff_B2` between \(A\) and the \((01)\)-invariant standard-sector target \(B_2 = X_0^3 Y_0^3 + X_1^3 Y_1^3 - 2 X_2^3 Y_2^3\), and full \(S_3\)-orbit closure across \(\operatorname{std}\).
2. [`EigenChart.lean`](EigenChart.lean) (sorry-free): the invertible linear \((01)\)-eigen-coordinate change \((U_0, U_1, U_2, V_0, V_1, V_2) = (X_0+X_1, X_0-X_1, X_2, Y_0+Y_1, Y_0-Y_1, Y_2)\) with exact certificate transport (`hasCertificate_of_eigen`), followed by the blown-up \((01)\)-reflection cubic chart \((\lambda, b, c, d, u)\), exact pullback identities for \(f_{\mathrm{diag}}\) and \(P_{\mathrm{diag}}\), Eisenstein irreducibility and primality of both \(f_{\mathrm{diag}}\) and \(f_{\mathrm{diag}}(\lambda, b, c, d, v^2)\), and smooth-point non-divisibility lemmas.
3. [`ReflectionDescent.lean`](ReflectionDescent.lean) (sorry-free): the complete birational Piola lift and clearing bridge (`certificate_of_relative_primitive`) sending any legal \(4\)-variable relative primitive on the cubic chart \((\lambda, b, c, d, u)\) to a verified complex certificate `HasCertificate HodgeSubmission.F 1 B2`.
4. [`CanonicalTrace.lean`](CanonicalTrace.lean) (1 named `sorry`): the exact degree-\(3\) canonical-trace polynomial identity (`canonical_trace_identity`) reducing \(P_{\mathrm{diag}}\) to the strictly linear-in-\(u\) numerator \(K_{\mathrm{lin}} = K_0 + K_1 u\), proving **both** directions of equivalence with zero loss of generality (`relative_primitive_of_canonical_trace` and `canonical_trace_of_relative_primitive`), the fiberwise special case (`canonical_trace_of_fiberwise`), and isolating the single open theorem `canonical_trace_primitive_exists`.

## 2. What is proved (sorry-free) in Lean

### 2.1. \(S_3 \times \langle\tau\rangle\) symmetry and transposition reduction ([`Symmetry.lean`](Symmetry.lean))

- **Target binding and irreducibility:** Proves `q_eq_one`, homogeneity (`F_isHomogeneous`, `A_isHomogeneous`, `B2_isHomogeneous`), `F_not_dvd_pderiv_zero`, and `F_irreducible` / `F_prime`. Irreducibility of \(F\) is certified via [`HypersurfaceDomain.lean`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/HypersurfaceDomain.lean) (`irreducible_power_add_constant`) by specializing \((X_0, X_1, X_2, Y_0, Y_1, Y_2) \mapsto (X_0, T + 1, i, 0, 0, 0)\), which produces the monic polynomial \(X_0^6 + ((T + 1)^6 - 1)\) Eisenstein at \((T) \subset \mathbb{C}[T]\).
- **Exact group action:** Defines the permutations `σ01`, `σ02`, `σ12`, `ρ` on `Fin 6` and the \(Y\)-sign map `τ`, proving `rename_σ01_F`, `rename_σ02_F`, `rename_σ12_F`, `rename_ρ_F`, `signChange_τ_F`, together with the anti-invariances `rename_σ01_A`, `signChange_τ_A`, `signChange_τ_B2` and the \((01)\)-invariance `rename_σ01_B2`.
- **Certificate operations and source-preserving reduction:** Extends [`CertificateOperations.lean`](../../formal/lean/HodgeComputer/CertificateOperations.lean) and [`CoordinateChanges.lean`](../../formal/lean/HodgeComputer/CoordinateChanges.lean) with scalar multiplication (`HasCertificate.smul`), negation (`HasCertificate.neg`), and subtraction (`HasCertificate.sub`), and proves:
  - **General antisymmetrization (`hasCertificate_of_antisymmetrization`):** for any \(B \in \mathbb{C}[X, Y]\) with \(B - \sigma_{01}(B) = c A\) (\(c \ne 0\)), a certificate for \(B\) yields a certificate for \(A\); in particular, `hasCertificate_of_T0` reduces \(A\) to the single monomial \(X_0^3 Y_0^3\).
  - **Exact equivalence with \(B_2\) (`hasCertificate_A_iff_B2`):** from the simultaneous-permutation identities
    \[
    A = \frac{1}{3}\bigl(\sigma_{12}(B_2) - \sigma_{02}(B_2)\bigr),
    \qquad
    B_2 = A + 2\,\sigma_{02}(A),
    \]
    we obtain an exact equivalence between `HasCertificate HodgeSubmission.F 1 HodgeSubmission.A` and `HasCertificate HodgeSubmission.F 1 B2`.
  - **Standard-representation closure (`standard_orbit_closure`):** a certificate for \(A\) immediately yields certificates for \(X_1^3 Y_1^3 - X_2^3 Y_2^3\) and \(X_2^3 Y_2^3 - X_0^3 Y_0^3\).

### 2.2. Linear \(\sigma_{01}\)-eigen-coordinates and the reflection cubic chart ([`EigenChart.lean`](EigenChart.lean))

- **Invertible linear eigen-change:** Defines `toEigen` and `fromEigen` implementing
  \[
  (U_0, U_1, U_2, V_0, V_1, V_2) = (X_0 + X_1,\, X_0 - X_1,\, X_2,\, Y_0 + Y_1,\, Y_0 - Y_1,\, Y_2),
  \]
  proves they are mutual ring-automorphism inverses (`fromEigen_toEigen`, `toEigen_fromEigen`), intertwines \(\sigma_{01}\) with the paired sign involution \(\sigma_{\mathrm{eig}} : (U_1, V_1) \mapsto (-U_1, -V_1)\) (`toEigen_rename_σ01`), shows \(F_{\mathrm{eig}}\) and \(B_{2,\mathrm{eig}}\) are \(\sigma_{\mathrm{eig}}\)-even while \(A_{\mathrm{eig}}\) is \(\sigma_{\mathrm{eig}}\)-odd, and proves exact transport of `Verify` and `HasCertificate` (`Verify.fromEigen_transport`, `hasCertificate_of_eigen`, `hasCertificate_A_of_eigen`, `hasCertificate_B2_of_eigen`).
- **Blown-up \((01)\)-reflection cubic chart:** Passing to affine chart coordinates
  \[
  (X_0, X_1, X_2, Y_0, Y_1, Y_2) = (1 + v,\, 1 - v,\, b,\, c + \lambda v,\, c - \lambda v,\, d),
  \qquad u = v^2,
  \]
  proves exact pullback identities `chartEval_F` and `chartEval_B2` expressing \(F\) and \(B_2\) as \(f_{\mathrm{diag}}(\lambda, b, c, d, v^2)\) and \(P_{\mathrm{diag}}(\lambda, b, c, d, v^2)\), where
  \[
  f_{\mathrm{diag}}(\lambda, b, c, d, u) = \ell(\lambda)\,u^3 + B(\lambda, b, c, d)\,u^2 + C(\lambda, b, c, d)\,u + D(\lambda, b, c, d),
  \qquad \ell(\lambda) = 2 + \frac{10}{7}\lambda^2 + 2\lambda^6,
  \]
  and
  \[
  P_{\mathrm{diag}}(\lambda, b, c, d, u) = 2\lambda^3 u^3 + (6\lambda c^2 + 18\lambda^2 c + 6\lambda^3) u^2 + (6 c^3 + 18\lambda c^2 + 6\lambda^2 c) u + (2 c^3 - 2 b^3 d^3).
  \]
- **Eisenstein irreducibility and smooth-point legality:** Specializing \(b\) as the leading variable at \((\lambda, c, d, u) = (0, 0, 0, T - 1)\) (respectively \(v = T + i\) for the double cover) yields a monic degree-\(6\) Eisenstein polynomial in \(b\) over \(\mathbb{C}[T]\), proving `f_diag_irreducible`, `f_diag_prime`, `squareU_f_diag_irreducible`, and `squareU_f_diag_prime`. Evaluating at the smooth chart point \((0, 0, 0, 0, -1)\) where \(f_{\mathrm{diag}} = 0\) and \(\partial_u f_{\mathrm{diag}} = -24 \ne 0\) proves `f_diag_not_dvd_fu` and `f_diag_not_dvd_six_ell_sq`, while an explicit even-exponent extractor `halfV` proves `not_dvd_squareU_of_not_dvd`.

### 2.3. Birational Piola descent and common-denominator clearing ([`ReflectionDescent.lean`](ReflectionDescent.lean))

Define the tangential derivations \(\mathcal{D}_j g = f_u \partial_j g - f_j \partial_u g\) for \(j \in \{0, 1, 2, 3\}\) corresponding to \((\lambda, b, c, d)\). A cleared \(4\)-variable relative primitive (`IsRelativePrimitive P_diag D C Q`) consists of polynomials \(D, Q \in \mathbb{C}[\lambda, b, c, d, u]\) and \(C : \mathrm{Fin}\,4 \to \mathbb{C}[\lambda, b, c, d, u]\) with \(f_{\mathrm{diag}} \nmid D\) and
\[
D^2 (f_u P_u - f_{uu} P) + f_u^2 \sum_{j=0}^{3} \bigl(C_j \mathcal{D}_j D - D \mathcal{D}_j C_j\bigr) = f_{\mathrm{diag}}\,Q.
\]
[`ReflectionDescent.lean`](ReflectionDescent.lean) proves `certificate_of_relative_primitive` unconditionally in three stages:

1. **Five-variable quotient vector field (`quotient_E1`, `quotient_E2`, `quotient_legal`):** Setting \(D_q = f_u D\), \(M_j = -f_u^2 C_j\) (\(j = 0, \dots, 3\)), and \(M_u = P_{\mathrm{diag}} D + f_u \sum_{j=0}^3 C_j f_j\) gives a legal \(5\)-variable vector field solving \(\nabla f_{\mathrm{diag}} \cdot M = P_{\mathrm{diag}} D_q\) and \(D_q \operatorname{div} M - M(D_q) = f_{\mathrm{diag}} Q\).
2. **Six-variable birational Piola lift:** On `AmbientField := FractionRing Poly6`, introduce the rational coordinates
   \[
   s = \frac{X_0 + X_1}{2}, \quad
   \lambda = \frac{Y_0 - Y_1}{X_0 - X_1}, \quad
   b = \frac{2 X_2}{X_0 + X_1}, \quad
   c = \frac{Y_0 + Y_1}{X_0 + X_1}, \quad
   d = \frac{2 Y_2}{X_0 + X_1}, \quad
   v = \frac{X_0 - X_1}{X_0 + X_1}.
   \]
   We compute the exact \(6 \times 6\) Jacobian matrix \(M_{\mathrm{jac}}\) and its explicit inverse \(N_{\mathrm{jac}}\), proving `M_jac_mul_N_jac`, `N_jac_mul_M_jac`, and `M_jac_det` (\(\det M_{\mathrm{jac}} = 4 s^5 v\)). Crucially, the blowup factor \(v\) in \(\det M_{\mathrm{jac}}\) cancels the double-cover ramification \(du = 2 v\,dv\) identically! Setting \(w = (0, 4 s^5 v M_0/D_q, \dots, 4 s^5 v M_3/D_q, 2 s^5 M_4/D_q)\) and pushing forward via [`Piola.lean`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/Piola.lean) (`column_directional`, `piola_divergence`) produces a rational vector field \(W\) on \(\mathbb{C}^6\) satisfying \(\sum_j W_j \partial_j F = B_2\) and \(\operatorname{div}_X W = (F / s^6) Q / D_q^2\).
3. **Common-denominator clearing and homogenization:** Using [`CommonDenominatorSubstitution.lean`](../../formal/lean/HodgeComputer/Constructions/RationalFields/CommonDenominatorSubstitution.lean) from [`RationalFields`](../../formal/lean/HodgeComputer/Constructions/RationalFields/README.md) with common degree-\(3\) denominator \(B_{\mathrm{den}} = (X_0 + X_1)^2 (X_0 - X_1)\) clears \((D_q, M, Q)\) to polynomial data \((D_6, N_6, Q_6)\) over \(\mathbb{C}[X, Y]\). Primality of \(F\) and `squareU f_diag` certifies `IsRelPrime F D6`, and [`HomogeneousCertificate.lean`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/HomogeneousCertificate.lean) from [`HoldoutCover`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/README.md) (`hasCertificate_of_normalized`) extracts `HasCertificate HodgeSubmission.F 1 B2`.

### 2.4. Degree-\(3\) canonical-trace reduction ([`CanonicalTrace.lean`](CanonicalTrace.lean))

Unlike the quadratic quotient of the separate-permutation case, \(P_{\mathrm{diag}}\) has nonzero cubic leading coefficient \(p_3 = 2\lambda^3\). Setting the \(u\)-independent polynomials
\[
K_0 = 6\ell^2 p_0 - 2\ell C p_2 + (3\ell D + B C) p_3,
\qquad
K_1 = 6\ell^2 p_1 - 4\ell B p_2 + 2 B^2 p_3,
\qquad
K_{\mathrm{lin}} = K_0 + K_1 u,
\]
[`CanonicalTrace.lean`](CanonicalTrace.lean) proves the exact polynomial identity (`canonical_trace_identity`, generalized in `cubic_canonical_trace_identity`)
\[
6\ell^2 (f_u P_u - f_{uu} P)
= \bigl(f_u K_1 - f_{uu} K_{\mathrm{lin}}\bigr) + 6\ell p_3 (3\ell u + B) f_{\mathrm{diag}}.
\]
Defining `IsCanonicalTracePrimitive D C Q` by \(f_{\mathrm{diag}} \nmid D\) and
\[
D^2 \bigl(f_u K_1 - f_{uu} K_{\mathrm{lin}}\bigr)
+ 6\ell(\lambda)^2 f_u^2 \sum_{j=0}^{3} \bigl(C_j \mathcal{D}_j D - D \mathcal{D}_j C_j\bigr)
= f_{\mathrm{diag}}\,Q,
\]
we retain **all four** tangential components \((C_\lambda, C_b, C_c, C_d)\) — avoiding any premature restriction to \(C_\lambda = 0\) (fiberwise primitives on the generic CY3 fiber at fixed \(\lambda\)). Using `f_diag_prime` and `f_diag_not_dvd_six_ell_sq`, we prove **both** directions:
- `relative_primitive_of_canonical_trace`: any solution of `IsCanonicalTracePrimitive` yields a solution of `IsRelativePrimitive P_diag`;
- `canonical_trace_of_relative_primitive`: conversely, any solution of `IsRelativePrimitive P_diag` yields a solution of `IsCanonicalTracePrimitive` with the same \((D, C)\);
- `canonical_trace_of_fiberwise`: if one sets \(C_\lambda = 0\), scaling \((D, C_{bcd}) \mapsto (6\ell^2 D, C_{bcd})\) recovers the exact fiberwise scaling of `kmehltretter82` ([Discussion #177, Comment 3](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19789474)).

## 3. Open subgoals (`sorry` inventory)

| Declaration | File | Statement summary | Mathematical roadmap & known obstructions |
| :--- | :--- | :--- | :--- |
| `DiagonalPermutation.CanonicalTrace.canonical_trace_primitive_exists` | [`CanonicalTrace.lean`](CanonicalTrace.lean) | Existence of \(D, Q \in \mathrm{Poly}_5\) and \(C : \mathrm{Fin}\,4 \to \mathrm{Poly}_5\) solving `IsCanonicalTracePrimitive D C Q` (equivalently `IsRelativePrimitive P_diag` or a \((01)\)-invariant certificate for `B2`). | Open mathematical core. Must produce a denominator \(D\) with \(f_{\mathrm{diag}} \nmid D\) and four tangential polynomials \(C_\lambda, C_b, C_c, C_d\) cancelling the linear-in-\(u\) canonical-trace source \(f_u K_1 - f_{uu} K_{\mathrm{lin}}\) modulo \(f_{\mathrm{diag}}\), either via an explicit higher-degree algebraic certificate (\(\deg D \ge 7\) in homogeneous coordinates) or via a correspondence family with \(h^{2,0} \ge 69\) supporting the \(\operatorname{std}_+\) variation. |

## 4. Known obstructions and geometric context

Any attack on `canonical_trace_primitive_exists` must navigate four sharp obstructions already established in the discussion thread and project book:

1. **Quadratic nets and toric fibrations excluded:** `benediamond` ([Comment 1](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19150562), [Comment 4](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20010229)) proved that the [quadratic-net theorem](../../docs/03c-quadratic-nets.md#3c1-the-quadratic-net-theorem) fails in both block orientations, that the natural \((t, b/a)\)-surface fibers in \(\mathbb{P}(1, 1, 1, 2)\) have \(p_g = 3\), and that exhaustive zero-skipped 5D/4D/3D toric scans of \(X / \langle\tau, \sigma_{01}\rangle\) and \(X / \langle\tau, C_3\rangle\) find no toric \(g = 0\) curve, \(p_g = 0\) surface, or \(h^{3,0} = 0\) threefold fibrations — only the CY3 pencil \(v^2 = \lambda u^2\) on which \(\tau\) sends \(\lambda \mapsto -\lambda\).
2. **Unrestricted degree lower bound \(\deg D \ge 7\):** `kejace` ([Comment 2](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19345478)) proved over \(\mathbb{C}\) that no homogeneous certificate exists with \(\deg D \le 6\), and `benediamond` ([Reply 2.1](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20118226)) gave a purely linear-algebraic proof of \(\deg D \ge 7\) via a \(404/405\) symmetric-square rank plus a rank-\(5\) hyperplane restriction. At degree \(8\), the unique non-Jacobian \(E_1\) class \(D_8\) lies in the \((\tau, \sigma_{01}) = (+, +)\) sector (`benediamond`, [Comment 4](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20010229)), and the fixed-\(D_8\) \(E_2\) obstruction is nonzero, leaving shifted families \(D_8 + J_8\) and higher degrees open.
3. **Weight-four Higgs irreducibility of \(\operatorname{std}_+\):** Under \(S_3 \times \langle\tau\rangle\), the \(\tau\)-invariant primitive cohomology \(H^4(X, \mathbb{Q})^\tau_{\mathrm{prim}}\) of type \((0, 208, 866, 208, 0)\) splits as \(\mathbf{1} = (0, 39, 154, 39, 0)\), \(\operatorname{sgn} = (0, 31, 136, 31, 0)\), and \(\operatorname{std} = 2 \times (0, 69, 288, 69, 0)\). By the criterion of [Chapter 3D, §3D.8](../../docs/03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family), the \((69, 288, 69)\) variation \(\operatorname{std}_+\) is Higgs-irreducible over the \(50\)-dimensional \(S_3 \times \langle\tau\rangle\)-invariant sextic family (`benediamond`, [Comment 4](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20010229)): any dominating correspondence family carrying \(B_2\) inside \(\operatorname{std}_+\) must have \(\sum h^{2,0}(E_i) \ge 69\).
4. **Split-section and weighted-Fano walls:** Scans of symmetric split-section Hodge loci and moving weighted-Fano extensions \(W_6 \subset \mathbb{P}(1^5, 3)\) and \(W_{(2,6)} \subset \mathbb{P}(1^6, 3)\) (cf. [Chapter 4, §4.6](../../docs/04-known-locus-and-frontier.md#46-quotient-representations-and-extension-obstructions)) hit either the two-quartic Jacobian annihilator wall or exact surplus \(+1\) (`benediamond`, [Comment 4](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20010229)).

Consequently, replacing `canonical_trace_primitive_exists` with a genuine proof will likely require either (a) a non-toric correspondence family (for example, a higher-genus or moving-curve construction over a finite algebraic extension \(L / \operatorname{Frac}(\mathbb{C}[\lambda, b, c, d, u]/(f_{\mathrm{diag}}))\) combined with trace descent, analogous to [`HoldoutCover`](../../formal/lean/HodgeComputer/Constructions/HoldoutCover/README.md)), or (b) a genuinely non-Jacobian higher-degree (\(\deg D \ge 7\)) certificate exploiting all four tangential components \((C_\lambda, C_b, C_c, C_d)\) in `IsCanonicalTracePrimitive`.

## 5. Verification, module map, and credits

- **Manifest:** [`proof.json`](proof.json) (`schemaVersion: 2`, `theorem: "Submission.certificate"`).
- **Entry point:** [`Solution.lean`](Solution.lean) (zero local `sorry`; depends only on `CanonicalTrace.canonical_trace_primitive_exists`).
- **Sorry-free helper modules:** [`Symmetry.lean`](Symmetry.lean), [`EigenChart.lean`](EigenChart.lean), [`ReflectionDescent.lean`](ReflectionDescent.lean).
- **Open-milestone module:** [`CanonicalTrace.lean`](CanonicalTrace.lean) (1 `sorry`: `canonical_trace_primitive_exists`).

**Credits and AI disclosure.** The \(S_3\) transposition reduction to \(B_2\), explicit quotient chart, Hodge/Higgs-irreducibility analysis, and toric/Fano/split-section obstruction scans are due to `benediamond` ([Comment 1](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19150562), [Reply 2.1](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20118226), [Comment 4](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-20010229)). The degree-\(6\) exclusion is due to `kejace` ([Comment 2](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19345478)). The three-stage Lean 4 reduction blueprint (transposition reduction, Eisenstein-certified \((01)\)-reflection cubic chart, and degree-\(3\) canonical-trace identity) is due to `kmehltretter82` ([Comment 3](https://github.com/hodge-computer/sextics/discussions/177#discussioncomment-19789474)), building on the reflection-chart framework of `fqlx` and `benediamond` and the project's [geometric support chapter](../../docs/03-geometric-support.md#31-divisor-support-and-its-source). This Lean 4.36.0 formalization and draft writeup were authored with AI assistance; only the reduction theorems outside `canonical_trace_primitive_exists` are machine-checked, and `diagonal-permutation` remains mathematically open.
