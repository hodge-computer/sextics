# Two-prime \(p\)-curvature simplicity and six-factor Koszul matrix factorizations

This proof establishes `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A` for the protected instance `four-plus-two-residual`,
\[
F = H_{\mathrm{fpt}}(X_0, X_1, Y_0, Y_1) + B_{\mathrm{fpt}}(X_2, Y_2),
\qquad
A = X_0^3 Y_0^3,
\qquad
q = 1,
\]
where the four-variable core and binary summand are
\[
\begin{aligned}
H_{\mathrm{fpt}}(X_0, X_1, Y_0, Y_1)
&= X_0^6 + \frac{5}{7} X_0^5 X_1 + \frac{5}{7} X_0^3 X_1 Y_0 Y_1 + \frac{10}{7} X_0 X_1^5 + \frac{10}{7} X_0 X_1 Y_0^3 Y_1 \\
&\quad + X_1^6 + Y_0^6 + \frac{5}{7} Y_0^5 Y_1 + \frac{15}{7} Y_0 Y_1^5 + Y_1^6, \\
B_{\mathrm{fpt}}(X_2, Y_2)
&= X_2^6 + \frac{15}{7} X_2^4 Y_2^2 + \frac{10}{7} X_2^2 Y_2^4 + Y_2^6.
\end{aligned}
\]
As explained in [`why.md`](why.md), the core \(H_{\mathrm{fpt}}\) retains only the projective involution \(\sigma : (X_0, X_1, Y_0, Y_1) \mapsto (X_0, X_1, -Y_0, -Y_1)\) and its boundary binary sextics are irreducible over \(\mathbb{Q}\) with Galois group \(S_6\), so no quotient collapse to a cubic surface is available as in [`symmetric-sextic-residual`](../symmetric-sextic-residual/solution.md). Instead, the proof realizes the [Chapter 3B weighted-threefold theorem](../../docs/03b-weighted-threefolds.md#3b1-the-weighted-threefold-theorem) purely algebraically in Lean over characteristic zero by combining two halves assembled in [`Solution.lean`](Solution.lean):

1. **Two-prime \(p\)-curvature simplicity and generic-to-target certificate lift:** On the \(44\)-parameter universal \(\sigma\)-even degree-\(6\) family \(H_t \in K[x_0, x_1, y_0, y_1]\) over \(K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\), the rational twisted-divergence kernel `FptSymbols.genericFrameKernel` inside the \(48\)-dimensional \(\sigma\)-odd Jacobian frame \((B_6, B_{12})\) is forced by \(p\)-curvature strict growth at complementary primes \(p \equiv 1 \pmod{6}\) and \(q \equiv 5 \pmod{6}\) (adapting `fqlx`'s two-prime \(p\)-curvature simplicity method) to be either \(0\) or the entire \(48\)-dimensional space ([`FptArithmeticSimplicity.lean`](FptArithmeticSimplicity.lean)). Once it is nonzero, the target basis monomial \(A_{\mathrm{fpt}} = x_0^3 y_0^3\) admits a generic rational primitive over \(K(x_0, x_1, y_0, y_1)\), which specializes unconditionally to \(H_{\mathrm{fpt}}\) via iterated twisted parameter differentiation, homogenizes to degree \(7\), and lifts to a six-variable certificate via the [§2.8 suspension](../../docs/02-explicit-constructions.md#28-a-cyclic-quotient-and-its-density-character) ([`FptSpecialization.lean`](FptSpecialization.lean), [`FptSuspension.lean`](FptSuspension.lean), [`FptPillar1.lean`](FptPillar1.lean)).
2. **Six-factor Koszul matrix factorizations and cubic-cover projection:** On the five-variable cyclic cubic cover \(f = u^3 + H_t\), a \(51\)-parameter family of norm-contact presentations \(H = Q_1^3 + Q_2 g_2 + A^2 - B^2\) puts \(f = q(Y_6) = y_0 y_1 + y_2 y_3 + y_4 y_5\) over a transcendence-degree-one extension \(L / K_{50}\) with non-vanishing \(6 \times 6\) Jacobian determinant \(R = \det J(Y_6)\) modulo the ideal \(I = J_{H} + (u)\) ([`FptSexticNormal.lean`](FptSexticNormal.lean), [`FptNormContactData.lean`](FptNormContactData.lean), [`FptNormContactSeed.lean`](FptNormContactSeed.lean), [`FptNormContactFamily.lean`](FptNormContactFamily.lean)). Extending the matrix-factorization supertrace obstruction to rectangular six-factor graded Koszul factorizations in [`KoszulTrace`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md) produces a \(d\)-annihilating projection \(m : L \to K_{50}\) with \(P_0 = m(R)|_{u=0} \notin J_H\). A six-variable constant-\((u^3 + H)\) polynomial homotopy followed by an exact finite rational \(u\)-projection converts \(m(R)\) into a four-variable twisted-divergence relation \(D_H(w) = \frac{10}{9} P_0 H^{-1}\) ([`FptHomotopyProject.lean`](FptHomotopyProject.lean)), which embeds into \(K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\) and reduces into the \(48\)-dimensional Jacobian frame to give a nonzero element of `FptSymbols.genericFrameKernel` ([`FptNonempty.lean`](FptNonempty.lean)).

## 1. Core PDE reduction, unconditional specialization, and §2.8 suspension

On the four core variables \(z = (x_0, x_1, y_0, y_1)\) over a characteristic-zero field \(L\), the twisted divergence operator attached to a degree-\(6\) polynomial \(H \in L[z]\) is
\[
D_H(W) = \sum_{i=0}^{3} \partial_i W_i - \frac{5}{3 H} \sum_{i=0}^{3} W_i \, \partial_i H
\qquad (W \in L(z)^4).
\]
Clearing a common denominator \(G \in L[z] \setminus \{0\}\) from \(W_i = M_i / G\) converts \(D_H(W) = A\) into the polynomial core equation
\[
3 H \bigl(G \operatorname{div} M - M(G)\bigr) - 5 G \, M(H) = 3 H G^2 A.
\]
The endpoint bridge from a generic solution over \(K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\) to a valid ambient certificate on \(F = H_{\mathrm{fpt}} + B_{\mathrm{fpt}}\) proceeds in three purely algebraic stages:

1. **Clearing spatial and parameter denominators ([`FptSpecialization.lean`](FptSpecialization.lean), `clear_generic_solution`):** Starting from \(W \in K(z)^4\) with \(D_{H_t}(W) = A_{\mathrm{fpt}}\), clearing first the four spatial denominators in \(K[z]\) and then the finitely many parameter denominators in \(\mathbb{C}[t]\) produces a nonzero polynomial \(G \in \mathbb{C}[t][z]\) and \(M \in \mathbb{C}[t][z]^4\) satisfying the cleared core PDE over \(\mathbb{C}[t][z]\).
2. **Unconditional pole-removal specialization (`specialize_cleared_pde`):** Even if \(G\) vanishes identically at the target parameter \(t_0 \in \mathbb{C}^{44}\) defining \(H_{\mathrm{fpt}}\), choosing a point \(t_1 \in \mathbb{C}^{44}\) where \(G\) does not vanish identically restricts the family along the affine line \(t(s) = t_0 + s (t_1 - t_0)\) into \(\operatorname{PolyS} = (\mathbb{C}[z])[s]\). Factoring out the trailing power \(G_s = s^m \tilde{G}\) with \(\tilde{G}(0) \ne 0\) gives \(D_{H_s}(M_s / \tilde{G}) = s^m A_{\mathrm{fpt}}\) in \(\operatorname{Frac}((\mathbb{C}[z])[s])\). Because the twisted parameter connection
   \[
   \nabla_s(f) = \partial_s f - \frac{5}{3} \frac{\partial_s H_s}{H_s} f
   \]
   commutes with \(D_{H_s}\) (`twistedDivS_twistedNablaS`), preserves the subring `RegularAtZero` of fractions whose denominator is nonzero at \(s = 0\), and satisfies \(\nabla_s^m(s^m A_{\mathrm{fpt}}) = m! \, A_{\mathrm{fpt}} + s r\) with \(r\) regular at \(s = 0\) (`iterate_twistedNablaS_X_pow`), applying \(\nabla_s^m\), evaluating at \(s = 0\), and dividing by \(m! \ne 0\) yields a rational core solution over \(\mathbb{C}(z)\) at \(H_{\mathrm{fpt}}\) itself.
3. **Algebraic homogenization and §2.8 suspension (`homogenize_core_pde` in [`FptSpecialization.lean`](FptSpecialization.lean); `hasCertificate_of_core_certificate` in [`FptSuspension.lean`](FptSuspension.lean)):** Applying the scaling homomorphism \(z_i \mapsto u z_i\) and factoring \(G(u z) = u^d \tilde{G}(u, z)\) with \(\tilde{G}(0, z) \ne 0\) yields \(D_{H_{\mathrm{fpt}}}(M(u z) / \tilde{G}) = u^{d+7} A_{\mathrm{fpt}}\). Differentiating \(d + 7\) times in \(u\) via the exact polynomial numerator recursion
   \[
   P_0 = M(u z), \qquad
   P_{k+1} = \tilde{G} \, \partial_u P_k - (k + 1) P_k \, \partial_u \tilde{G},
   \]
   preserves a skew-homogeneity invariant (`SkewHomogeneous`) and, upon evaluating at \(u = 0\) and dividing by \((d + 7)!\), produces homogeneous polynomials \(G_{\mathrm{hom}} \ne 0\) of degree \(k = d(d+8)\) and \(M_{\mathrm{hom}}\) of degree \(k + 7\) solving the cleared core PDE for \((H_{\mathrm{fpt}}, A_{\mathrm{fpt}})\). Finally, embedding \((x_0, x_1, y_0, y_1) \mapsto (X_0, X_1, Y_0, Y_1)\) and forming the [§2.8 suspension](../../docs/02-explicit-constructions.md#28-a-cyclic-quotient-and-its-density-character) tuple \((D, N, Q)\) — with \(D = G_{\mathrm{hom}} B_{\mathrm{fpt}}\) after absorbing any factor of \(H_{\mathrm{fpt}}\) without requiring \(\gcd(G_{\mathrm{hom}}, H_{\mathrm{fpt}}) = 1\) — yields `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A`. Relative primality \(\operatorname{IsRelPrime}(F, D)\) follows purely from monicity of \(F = H_{\mathrm{fpt}} + B_{\mathrm{fpt}}\) in \(X_2\) (for core factors, `isRelPrime_F_core`) and in \(X_0\) (for \(B_{\mathrm{fpt}}\), `isRelPrime_F_B`).

## 2. Two-prime \(p\)-curvature simplicity of `genericFrameKernel`

Over any commutative ring \(R\), let `Symbols R H` be the denominator-free module of normalized four-variable twisted pole symbols \(\langle P, k \rangle\) modulo the integration-by-parts relations \(\langle Q \, \partial_i H, k + 1 \rangle = \langle \partial_i Q, k \rangle\) ([`FptSymbols.lean`](FptSymbols.lean)). Over a characteristic-zero field \(L\) with \(H \ne 0\), the rational realization map
\[
\mathcal{R}_H : \operatorname{Symbols}(L, H) \longrightarrow L(z) / \operatorname{im}(D_H),
\qquad
\langle P, k \rangle \longmapsto \left(\frac{2}{3}\right)_k P \, H^{1 - k} \bmod \operatorname{im}(D_H),
\]
is well-defined (`rationalRealize`), where \((2/3)_k = \prod_{j=0}^{k-1} (j + 2/3)\) (`pochhammer23`).

Let \(E_{44}\) be the \(44\) \(\sigma\)-even degree-\(6\) monomials in \((x_0, x_1, y_0, y_1)\), let \(B_6\) (\(32\) monomials) and \(B_{12}\) (\(16\) monomials) be the \(\sigma\)-odd degree-\(6\) and degree-\(12\) monomials with every exponent at most \(4\), and let \(E_{36} \subset E_{44}\) be the \(36\) tangent monomials with every exponent at most \(4\) ([`FptMonomials.lean`](FptMonomials.lean)). For the universal polynomial \(H_t = \sum_{e=0}^{43} t_e Z^{E_{44}(e)}\) over \(K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\), define the \(48\)-dimensional frame subspace
\[
\operatorname{genericFrameKernel} = \ker\bigl(\mathcal{R}_{H_t} \circ \operatorname{vectorRealize}_{H_t}\bigr) \le K^{32} \oplus K^{16},
\]
mapping the \(32\) upper basis vectors to \(\langle Z^{B_6(i)}, 1 \rangle\) and the \(16\) lower basis vectors to \(\langle Z^{B_{12}(j)}, 2 \rangle\). Because the twisted parameter derivations \(\nabla_e = \partial_{t_e} - \frac{5}{3 H_t} (\partial_{t_e} H_t)\) commute with \(D_{H_t}\) (`twistedDiv_twistedParamDeriv`), the Gauss–Manin connection \(\nabla_{\partial_{t_e}}\) stabilizes `genericFrameKernel` (`genericFrameKernel_stable`).

To prove the dichotomy \(\operatorname{genericFrameKernel} \in \{\bot, \top\}\), the proof follows `fqlx`'s two-prime \(p\)-curvature architecture adapted to the asymmetric \((32, 16)\) four-variable frame:

1. **Universal Jacobian frame and differential minor stability ([`FptJacobianFrame.lean`](FptJacobianFrame.lean), [`FptArithmeticSimplicity.lean`](FptArithmeticSimplicity.lean)):** Over \(\mathbb{C}[t]\), the \(\sigma\)-odd Jacobian reduction matrices in degrees \(6\), \(12\), and \(18\) have product determinant `denominator` evaluating to \(1\) at the Fermat sextic \(H_0 = x_0^6 + x_1^6 + y_0^6 + y_1^6\). Passing to the localized ring `OpenCoefficients := Localization.Away denominator`, the \(48\) basis symbols remain linearly independent and the Gauss–Manin connection is represented by explicit regular matrices `regularConnection e`. Pulling `genericFrameKernel` back to `regularFrameKernel` and choosing a finite Noetherian generating matrix \(P\) over `OpenCoefficients`, differential stability of the Fitting/minor ideals (`minorIdeal_eq_top`) implies that the specialized matrix \(P|_{H_0}\) at the Fermat point retains exact rank \(\dim_K(\operatorname{genericFrameKernel})\).
2. **Simultaneous two-prime specialization via Lefschetz and Dirichlet ([`FptArithmeticSimplicity.lean`](FptArithmeticSimplicity.lean)):** Using finite raw relation certificates (`RelationWitness`), the connection matrices, the generator matrix \(P\), and the three Fermat rank-profile matrices are descended into a finitely generated \(\mathbb{Z}\)-subalgebra of \(\mathbb{C}\). Combining Mathlib's completeness of algebraically closed fields (`Field.ACF_isComplete`) with Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`), we obtain algebraically closed positive-characteristic specializations \(\theta : S \to \overline{\mathbb{F}}_p\) at a split prime \(p > 6\), \(p \equiv 1 \pmod{6}\), and \(\theta' : S \to \overline{\mathbb{F}}_q\) at an inert prime \(q > 6\), \(q \equiv 5 \pmod{6}\), such that the images \(W \le \overline{\mathbb{F}}_p^{32} \oplus \overline{\mathbb{F}}_p^{16}\) and \(W' \le \overline{\mathbb{F}}_q^{32} \oplus \overline{\mathbb{F}}_q^{16}\) share the exact four-entry `rankProfile` (total rank, upper-projection rank, lower-projection rank, and upper-kernel rank) and satisfy \(\dim W = \dim_K(\operatorname{genericFrameKernel})\).
3. **Exact Fermat \(p\)-curvature blocks and asymmetric \((32, 16)\) strict growth ([`FptFermatPcurv.lean`](FptFermatPcurv.lean), [`FptStrictGrowth.lean`](FptStrictGrowth.lean)):** In characteristic \(p\), the \(p\)-fold connection iterate \((\nabla_{\partial_{t_e}})^p\) is strictly scalar-linear (`primeMatrix`), so stability of `regularFrameKernel` specializes directly to \(W\) and \(W'\) at \(H_0\) with no rank-jump obstruction. Evaluating the Pochhammer shifts on the Fermat symbol detector `normalForm`:
   - At a split prime \(p \equiv 1 \pmod{6}\), the \(36\) tangent directions \(m \in E_{36}\) act strictly **forward** from \(B_6\) to \(B_{12}\), supported on the bipartite edge relation `exponentEdge` (\(B_6(i) + E_{36}(m) = B_{12}(j)\)) with nonzero entries (`rowFactor_split`).
   - At an inert prime \(q \equiv 5 \pmod{6}\), the exact same \(36\) directions act strictly **backward** from \(B_{12}\) to \(B_6\), supported on the transposed `exponentEdge` graph with nonzero entries (`rowFactor_inert`).

   Using a `decide`-verified \(2\)-to-\(1\) fiber partition \((\mu_1, \mu_2, \pi)\) of `Fin 32` over `Fin 16` paired with a third edge map \(\tau : \operatorname{Fin} 16 \to \operatorname{Fin} 32\) whose composition \(\pi \circ \tau\) is a single \(16\)-cycle, `FptStrictGrowth.nonsplit_dichotomy` and `FptFermatPcurv.opposite_prime_dichotomy` force \((W = 0 \wedge W' = 0) \vee (W = \top \wedge W' = \top)\), proving `genericFrameKernel_eq_bot_or_top`.
4. **Reduction to nonemptiness ([`FptPillar1.lean`](FptPillar1.lean)):** Whenever `FptSymbols.genericFrameKernel ≠ ⊥`, we get `genericFrameKernel = ⊤`. Taking the single basis vector \(v = e_{\mathrm{inl}(27)}\) (`B6 27 = (3, 0, 3, 0)` corresponding to \(A_{\mathrm{fpt}} = x_0^3 y_0^3\)), unpacking `mem_genericFrameKernel_iff` yields \(W \in K(z)^4\) with \(D_{H_t}(W) = \frac{2}{3} A_{\mathrm{fpt}}\); scaling by \(3/2\) and invoking `FptSpecialization.hasCertificate_of_generic_solution` proves
   \[
   \operatorname{genericFrameKernel} \ne \bot \;\Longrightarrow\; \operatorname{HasCertificate}(F, q, A)
   \]
   (`FptPillar1.hasCertificate_of_genericFrameKernel_ne_bot`).

## 3. Six-factor graded Koszul matrix factorizations and local syzygy obstruction

To prove `FptSymbols.genericFrameKernel ≠ ⊥` directly without cohomological or transcendental machinery, the proof extends the scalar-square matrix-factorization supertrace obstruction of [Chapter 3B, §3B.13](../../docs/03b-weighted-threefolds.md#six-factor-koszul-matrix-factorizations-and-cubic-cover-projection) to rectangular graded matrix factorizations \((P, Q)\) with \(P Q = Q P = f I\) in five spatial variables, formalized in the reusable \(6\)-module shared library [`HodgeComputer.Constructions.KoszulTrace`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md):

- **\(4 \times 4\) split-quadratic Koszul matrices and six-factor supertrace ([`KoszulMatrix.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/KoszulMatrix.lean)):** For the split quadratic form \(q(Y) = y_0 y_1 + y_2 y_3 + y_4 y_5\), the \(4 \times 4\) blocks `koszulP Y` and `koszulQ Y` (acting between \(\Lambda^{\mathrm{even}}(\mathbb{Z}^3)\) and \(\Lambda^{\mathrm{odd}}(\mathbb{Z}^3)\)) satisfy `koszul_PQ` (\(P(Y) Q(Y) = q(Y) I_4\)), `koszul_QP` (\(Q(Y) P(Y) = q(Y) I_4\)), identical vanishing of the four-factor supertrace (`str4_zero`), and the exact six-factor supertrace determinant identity (`supertrace_six`):
  \[
  \operatorname{str}_6(M) := \operatorname{tr}\bigl(Q(M_0) P(M_1) Q(M_2) P(M_3) Q(M_4) P(M_5)\bigr) - \operatorname{tr}\bigl(P(M_0) Q(M_1) P(M_2) Q(M_3) P(M_4) Q(M_5)\bigr) = \det(M).
  \]
- **Rectangular supertrace invariance and basis independence ([`Supertrace.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/Supertrace.lean), [`GradedExact.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedExact.lean)):** For any six commuting derivations \(D_0, \dots, D_5\) and any rectangular factorization \(P Q = f I_n\), \(Q P = f I_m\) over a ring \(R\) mapping to \(S\) where \(D_i f \mapsto 0\) for \(i < 5\) and \(D_5 f = 0\), the six-factor alternating supertrace `sval D P Q` vanishes on split trivial factorizations (`sval_zero`), is additive on block-upper-triangular extensions (`sval_upper`), commutes with finite free scalar-restriction expansion (`sval_expandRect`), is invariant under change of basis (`sval_change_basis`), and is additive on short exact sequences of graded matrix factorizations (`sval_exact`).
- **Six-step regular local syzygy resolution and non-exactness ([`GradedLattice.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedLattice.lean), [`GradedChart.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedChart.lean), [`GradedNonexact.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedNonexact.lean)):** Given a transcendence-degree-one function field \(L / K\) with derivation \(d\) and a five-variable polynomial \(f \in K[x_0, \dots, x_4]\) whose partial derivatives lie in an ideal \(I \triangleleft K[x_0, \dots, x_4]\) with radical \((x_0, \dots, x_4)\), assuming a nonzero \(K\)-basis coordinate of \(\operatorname{sval}(P, Q) \bmod I\) equals \(d(g)\) yields a local parameter \(t = g^{-1}\) and logarithmic derivation \(\delta = (g / d g) \, d\) with \(\delta(t) = -t\). Expanding the lattice over the \(6\)-dimensional regular local ring \(A = K[t, x_0, \dots, x_4]_{(t, x)}\) and taking six successive free graded covers (`resolve6`, applying Auslander–Buchsbaum to the \(6\)th syzygy) reduces the supertrace at infinity to a free factorization whose supertrace vanishes modulo \(t\), contradicting `no_residue6`. Linear projection (`separate6`) then supplies a \(K\)-linear functional \(m : L \to K\) annihilating \(d(L)\) such that
  \[
  m\bigl(\det J(Y)\bigr) \notin I
  \]
  whenever \(q(Y) = f\) and \(\det J(Y) \notin I \cdot L[x_0, \dots, x_4]\).

## 4. Norm-contact family, \(7\)-term algebraic seed, and separated presentation

To apply `KoszulTrace.GradedNonexact.separate6` to the cyclic cubic cover \(f = u^3 + H(x_0, x_1, y_0, y_1)\):

1. **Sextic Jacobian normal form and five-variable cover ideal ([`FptSexticNormal.lean`](FptSexticNormal.lean)):** Deforming from the four-variable Fermat sextic \(H_0 = x_0^6 + x_1^6 + y_0^6 + y_1^6\), the monomial replacement operator `changeBasis6` establishes that any \(\sigma\)-even sextic \(H\) specializing to \(H_0\) has a regular Jacobian sequence (`regular6`), generates all forms of degree \(\ge 17\) (`high6`), and satisfies \(\sqrt{J_H} = (x_0, x_1, y_0, y_1)\) (`radical6`). Embedding into five variables \((x_0, x_1, y_0, y_1, u)\) via `embed4` and `evalU0`, the cover ideal `coverIdeal H = Ideal.map embed4 (gradient H) ⊔ Ideal.span {u}` contains every partial derivative of \(u^3 + H\) (`partialD_cubicCover_mem`), satisfies \(p \in \operatorname{coverIdeal}(H) \iff p|_{u=0} \in J_H\) (`mem_coverIdeal_iff`), and has radical \((x_0, x_1, y_0, y_1, u)\) (`coverIdeal_radical`).
2. **\(51\)-parameter norm-contact map and \(Z_5\) determinant reduction ([`FptNormContactData.lean`](FptNormContactData.lean)):** Parameterize the five polynomials \(P = (Q_1, Q_2, g_2, A, B)\) of \(\sigma\)-graded weights \((2, 0), (2, 0), (4, 0), (3, 0), (3, 1)\) — spanning `Fintype.card NCAxis = 51` parameters — with
   \[
   H(P) = Q_1^3 + Q_2 g_2 + A^2 - B^2 \in E_{44},
   \qquad
   Y_6(P) = (u + Q_1,\ u^2 - u Q_1 + Q_1^2,\ Q_2,\ g_2,\ A + B,\ A - B).
   \]
   Then `qform_ncY6` gives \(q(Y_6(P)) = u^3 + H(P)\). Expanding the \(6 \times 6\) Jacobian determinant along column \(u\) proves two exact structural identities:
   - `natDegree_u_jac6_det`: the \(u\)-degree of \(\det J(Y_6(P))\) is at most \(1\).
   - `evalU0_jac6_det`: evaluating at \(u = 0\) collapses the \(6 \times 6\) determinant to
     \[
     \det J(Y_6(P))\big|_{u=0} = -3 \det J(Z_5(P)),
     \qquad
     Z_5(P) = (Q_1^2, Q_2, g_2, A, B).
     \]
   Because `z5Det_weight` has bidegree \((12, 1)\) (i.e. \(\sigma\)-odd degree \(12\)), the Koszul-complex detector `survives_Z5` shows that whenever a vertical velocity \(z \in \ker(d H_P)\) fails to lie in the symmetric \(5 \times 5\) boundary subspace `Boundary5 P` (the Koszul relations of the gradient vector \((3 Q_1, g_2, Q_2, 2 A, -2 B)\)), its \(5 \times 5\) Jacobian determinant satisfies \(\det J(Z_5(P)) \notin J_{H(P)}\).
3. **Explicit \(7\)-term algebraic seed and generic non-boundary velocity ([`FptNormContactSeed.lean`](FptNormContactSeed.lean)):** At the explicit sparse \(7\)-term seed \(P_0\) with
   \[
   Q_1 = x_0^2 + x_1^2, \qquad
   Q_2 = y_0^2 + y_1^2, \qquad
   g_2 = y_0^4 + y_1^4, \qquad
   A = x_0^3 + x_1^3, \qquad
   B = x_0^2 y_0 + x_1^2 y_1,
   \]
   direct triangular/diagonal checks over \(\mathbb{Q}\) prove three open properties:
   - The differential \(d H_{P_0} : \mathbb{Q}^{51} \to \mathbb{Q}^{44}\) is surjective (`generic_onto`), so the vertical kernel has dimension \(51 - 44 = 7\).
   - The Koszul boundary subspace has dimension at most \(6\) (`boundarySubspace_finrank_le`, `generic_boundary_dim`), proved by factoring through the \(5\)-dimensional row-0 skew-symmetric block plus at most \(1\) complementary dimension via a \(4 \times 4\) nonzero minor.
   - The pair \((Q_2, A + B)\) is coprime at the seed (`generic_coprime`), giving \(U, V \in L[x]\) with \(U Q_2 + V (A + B) = 1\) generically over \(L(x)\).

   By \(7 > 6\), `generic_motion` produces a generic vertical velocity \(z \in \ker(d H_P) \setminus \operatorname{Boundary5}(P)\).
4. **Generic fiber construction and separated presentation ([`FptNormContactFamily.lean`](FptNormContactFamily.lean)):** Slicing the \(51\)-parameter space along the \(44\) sextic coordinates together with \(6\) transverse coordinates yields a \(50\)-parameter base `NCBase` (`count_ncBase`) with \(H_{\mathrm{univ}}\) specializing to the Fermat sextic \(H_0\) (`ncFamily_at_zero`) and a transcendence-degree-one extension \(L / K_{50}\) (`ncFiber`) equipped with a \(K_{50}\)-derivation \(d\) realizing the non-boundary velocity \(z\). Applying `survives_Z5`, `evalU0_jac6_det`, `mem_coverIdeal_iff`, and `KoszulTrace.GradedNonexact.separate6` yields `exists_separated_presentation`: a \(d\)-annihilating projection \(m : L \to K_{50}\) and presentation \(Y_6\) of \(u^3 + H_{\mathrm{univ}}\) such that \(P_0 := m(\det J(Y_6))|_{u=0} \notin J_{H_{\mathrm{univ}}}\) and \(Q_2, A + B\) generate the unit ideal in \(L(x)\).

## 5. Constant-\((u^3 + H)\) homotopy, rational \(u\)-projection, and closure

1. **Six-variable constant-\((u^3 + H)\) polynomial homotopy ([`FptHomotopyProject.lean`](FptHomotopyProject.lean), `exists_current6`):** Over the localization \(L(x)[u]\), the coprimality identity \(U Q_2 + V (A + B) = 1\) defines a polynomial path \(s \mapsto Y_s = \mathrm{ncPath}(Y_6, U, V, s)\) in \(L(x)[u][s]^6\) along which \(q(Y_s) = u^3 + H\) stays constant (`ncTransport_qform`), \(Y_1 = Y_6\), and the first entry of \(Y_0\) vanishes identically (`ncPath_zero`). Forming the six \(6 \times 6\) cofactor determinants \(C_j(s)\) obtained by replacing column \(j\) of \(J(Y_s)\) by \(\partial_s Y_s\) satisfies \(\sum_{j=0}^5 D_j C_j(s) = \partial_s \det J(Y_s)\) and \(\sum_{j=0}^4 C_j(s) \, \partial_j(u^3 + H) = 0\) (`current6_tangent`). Integrating polynomially in \(s \in [0, 1]\) produces a six-component current \((T_0, \dots, T_3, T_u, T_d)\) whose \(T_d\)-component is killed by applying the \(d\)-annihilating projection \(m : L \to K_{50}\), leaving a polynomial tangent current \((T_0, \dots, T_3, T_u) \in K_{50}(x)[u]^5\) with
   \[
   \sum_{i=0}^{3} \partial_i T_i + \partial_u T_u = m\bigl(\det J(Y_6)\bigr),
   \qquad
   \sum_{i=0}^{3} (\partial_i H) T_i + 3 u^2 T_u = 0.
   \]
2. **Exact finite rational \(u\)-projection (`fCoeff`, `u_project`, `exists_twistedDiv_relation`):** Define the rational sequence
   \[
   f_0 = \frac{5}{9},
   \qquad
   f_{m+1} = \frac{3 m + 1}{5 - 3 m} \, f_m
   \]
   (so \((5 - 3 m) f_{m+1} = (3 m + 1) f_m\) and \(3 f_0 = 5/3\)), and project the polynomial current \(T \in K_{50}(x)[u]^5\) to four variables by the finite sum
   \[
   w_i := 2 \sum_{m \ge 0} f_m \, [u^{3 m}] T_i \, H^{m - 1} \in K_{50}(x).
   \]
   Using \(\sum_i (\partial_i H) [u^{3 m}] T_i = -3 [u^{3 m - 2}] T_u\) (and \(0\) at \(m = 0\)) together with \(\sum_i \partial_i ([u^{3 m}] T_i) + (3 m + 1) [u^{3 m + 1}] T_u = [u^{3 m}] m(\det J(Y_6))\), every \([u^{3 j + 1}] T_u\) term telescopes out identically, while \(\deg_u m(\det J(Y_6)) \le 1\) (`natDegree_u_jac6_det`) kills all \(m \ge 1\) right-hand terms. Evaluating at \(m = 0\) yields
   \[
   D_H(w) = \sum_{i=0}^{3} \partial_i w_i - \frac{5}{3 H} \sum_{i=0}^{3} (\partial_i H) w_i = \frac{10}{9} \, P_0 \, H^{-1}
   \qquad (P_0 \notin J_H).
   \]
3. **Complex transcendence embedding and Jacobian-frame reduction ([`FptNonempty.lean`](FptNonempty.lean)):** Using a self-contained Cantor trisection proof of uncountability of \(\mathbb{R}\) (`not_countable_real`) to extract \(6\) algebraically independent complex numbers over \(\mathbb{Q}\) (`exists_algIndep_complex`) for the \(6\) extra base coordinates alongside the \(44\) shifted sextic parameters (`embedPts_algIndep`), `exists_embedding_into_genericField` constructs a field embedding \(\varphi : K_{50} \hookrightarrow K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\) sending `univSextic` identically onto `FptSymbols.genericH`. Transporting the twisted-divergence relation across \(\varphi\) gives a \(\sigma\)-odd degree-\(12\) polynomial \(P \in K[z]\) with \(P \notin J_{H_t}\) (`not_mem_gradient_map`) and \(P H_t^{-1} \in \operatorname{im}(D_{H_t})\) (`twistedDiv_map`). Reducing \(P\) modulo \(J_{H_t}\) in `FptJacobianFrame` decomposes \(\langle P, 2 \rangle\) into a linear combination of the \(48\) frame symbols \((B_6, B_{12})\) whose lower-block vector \(u \in K^{16}\) is nonzero because \(P \notin J_{H_t}\), yielding a nonzero vector \(v \in \operatorname{genericFrameKernel}\) (`genericFrameKernel_ne_bot`). Finally, [`Solution.lean`](Solution.lean) concludes `Submission.certificate` in a single line:
   ```lean
   FptPillar1.hasCertificate_of_genericFrameKernel_ne_bot FptNonempty.genericFrameKernel_ne_bot
   ```

## 6. Existential certificate and why no `witness.json` is exported

As permitted by the [formal contract](../../formal/README.md), `Submission.certificate` proves `HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A` directly without exporting an expanded `witness.json`. The nonemptiness proof extracts a nonzero element \(v \in \operatorname{genericFrameKernel}\) over \(K = \operatorname{Frac}(\mathbb{C}[t_0, \dots, t_{43}])\) via the non-constructive linear projection \(m : L \to K_{50}\) from `KoszulTrace.GradedNonexact.separate6` and complex transcendence embedding \(\varphi : K_{50} \hookrightarrow K\), and the two-prime \(p\)-curvature theorem then forces the target symbol \(A_{\mathrm{fpt}}\) into `genericFrameKernel` without computing an explicit polynomial primitive over \(K(z)\). Consequently, while the subsequent steps (`clear_generic_solution`, `specialize_cleared_pde`, `homogenize_core_pde`, and `hasCertificate_of_core_certificate`) give a completely algebraic passage from any generic primitive to a valid homogeneous tuple \((D, N, Q)\), the proof establishes existence without materializing a concrete polynomial tuple.

## 7. Module map and attribution

### Shared library modules ([`HodgeComputer.Constructions.KoszulTrace`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md))

- **Six-factor Koszul matrices and rectangular supertraces:** [`README.md`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md), [`KoszulMatrix.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/KoszulMatrix.lean), [`Supertrace.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/Supertrace.lean), [`GradedExact.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedExact.lean).
- **Six-step graded regular local syzygies and separation:** [`GradedLattice.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedLattice.lean), [`GradedChart.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedChart.lean), [`GradedNonexact.lean`](../../formal/lean/HodgeComputer/Constructions/KoszulTrace/GradedNonexact.lean).

### Instance-specific modules (`data/four-plus-two-residual/`)

- **Two-prime \(p\)-curvature simplicity and endpoint bridge:** [`FptMonomials.lean`](FptMonomials.lean), [`FptStrictGrowth.lean`](FptStrictGrowth.lean), [`FptSymbols.lean`](FptSymbols.lean), [`FptFermatPcurv.lean`](FptFermatPcurv.lean), [`FptJacobianFrame.lean`](FptJacobianFrame.lean), [`FptArithmeticSimplicity.lean`](FptArithmeticSimplicity.lean), [`FptSuspension.lean`](FptSuspension.lean), [`FptSpecialization.lean`](FptSpecialization.lean), [`FptPillar1.lean`](FptPillar1.lean).
- **Norm-contact family, \(7\)-term seed, homotopy projection, and final assembly:** [`FptSexticNormal.lean`](FptSexticNormal.lean), [`FptNormContactData.lean`](FptNormContactData.lean), [`FptNormContactSeed.lean`](FptNormContactSeed.lean), [`FptNormContactFamily.lean`](FptNormContactFamily.lean), [`FptHomotopyProject.lean`](FptHomotopyProject.lean), [`FptNonempty.lean`](FptNonempty.lean), [`Solution.lean`](Solution.lean).

### Attribution

The mathematical existence strategy builds on the [weighted-threefold and two-reflection framework of Chapter 3B](../../docs/03b-weighted-threefolds.md) (extending Voisin's curve-correspondence method and Dolgachev's weighted residue calculus), the [§2.8 suspension reduction](../../docs/02-explicit-constructions.md#28-a-cyclic-quotient-and-its-density-character), and the [weight-one criterion of Chapter 3D](../../docs/03d-hodge-loci.md#3d7-the-criterion-from-weight-one). Both key algebraic engines — the two-prime \(p\)-curvature simplicity method replacing transcendental monodromy on the generic rational realization kernel, and the matrix-factorization supertrace / regular-local-syzygy non-exactness method (reusing [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) base modules) — are due to `fqlx`, adapted here to the asymmetric \((32, 16)\) four-variable \(\sigma\)-odd frame, rectangular six-factor graded Koszul matrix factorizations, and the five-variable cyclic cubic cover projection. Proof architecture, symbolic seed certification, and Lean 4.36 formalization were carried out with AI assistance under contributor supervision.
