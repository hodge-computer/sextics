Over six complex variables \(X_0, X_1, X_2, Y_0, Y_1, Y_2\), consider a smooth sextic fourfold \(X \subset \mathbb{P}^5\) defined by a homogeneous sextic \(F(X_0, X_1, X_2, Y_0, Y_1, Y_2)\) invariant under the involution

\[
\iota : (X_0, X_1, X_2, Y_0, Y_1, Y_2) \longmapsto (X_0, X_1, X_2, -Y_0, -Y_1, -Y_2).
\]

The induced action \(\iota^*\) on \(H^4(X, \mathbb{Q})\) acts as \(-1\) on the nowhere-vanishing Calabi–Yau form \(\omega \in H^{4,0}(X)\). As noted by [Voisin](https://www.ms.u-tokyo.ac.jp/journal/abstract_e/jms220116_e.html), the fixed Hodge substructure \(H = H^4(X, \mathbb{Q})^{\iota^*}\) therefore has Hodge coniveau \(1\).

The generalized Hodge conjecture predicts that \(H\) also has geometric coniveau \(1\): there should exist a divisor \(Z \subset X\) such that

\[
H \subset \ker\bigl(H^4(X, \mathbb{Q}) \longrightarrow H^4(X \setminus Z, \mathbb{Q})\bigr).
\]

As [Voisin](https://www.ms.u-tokyo.ac.jp/journal/abstract_e/jms220116_e.html) observes, establishing this divisor support for general smooth even \(F\) would imply [Voisin’s conjecture](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/symmetriccycles1.pdf) for K3 surfaces obtained as double covers of \(\mathbb{P}^2\) ramified along a smooth sextic curve.

> **Parity convention.** In these coordinates, “even” and “odd” mean even and odd total degree in the three \(Y\) variables.

[Diamond](https://arxiv.org/abs/2603.29157) proves that this divisor-support prediction for \(H \subset H^4(X, \mathbb{Q})\) is equivalent to an elementary algebraic existence problem: for every smooth even sextic \(F\), pole parameter \(q = 2\), and odd monomial \(A\) of degree \(6q\), there should exist a homogeneous rational vector field \(v = (v_0, \ldots, v_5)\) of degree \(6q - 5\), with common denominator \(D\) not divisible by \(F\), such that

\[
F^{q+1} \;\bigm|\; A - q \cdot \mathrm{d}F(v) + F \cdot \operatorname{div}(v)
\]

in the local ring \(\mathbb{C}[X_0, X_1, X_2, Y_0, Y_1, Y_2]_{(F)}\).

This reformulation makes divisor support accessible through rational certificates, the Kummer-twisted de Rham realization and its algebraic coniveau kernel \(\mathcal N^1(H,\alpha)\), and the unconditional singular specialization theorem ([Chapter 1](01-certificates.md) and [Chapter 2](02-explicit-constructions.md)). When the denominator is allowed to change, the [strictification theorem in Chapter 5](05-computation.md) reduces the same existence problem to the exact equations \(q\,\mathrm{d}F(v) = A\) and \(\operatorname{div} v = 0\), modifying the auxiliary support via a resultant construction while preserving the pole bound along \(F\).

Geometric and algebraic constructions throughout the book organize around four structural mechanisms built atop that kernel: level-dropping Kummer descents and the boundary-residue Gersten complex ([Chapter 3](03-geometric-support.md)), coniveau \(\mathcal D\)-submodules and GKZ \(A\)-hypergeometric frames ([§3B.12](03b-weighted-threefolds.md#3b12-two-prime-p-curvature-simplicity-and-algebraic-formalization)), and moving matrix factorizations with their relative boundary-bulk Chern character ([§3B.13](03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent)).

The chapters below establish divisor support on several complete coefficient families. [Chapter 3A](03a-split-and-k3.md) proves full support on the \(3+3\) block-sign split family \(F(X,Y) = f(X) + g(Y)\) via Fano elliptic companions and elliptic contraction, and analyzes the block-swap splitting \(f(X+Y) + f(X-Y)\) together with its K3 double-plane remainder and an algebraic Kuga–Satake criterion for the order-three ternary family. [Chapter 3B](03b-weighted-threefolds.md) proves the two-reflection theorem by combining Fano reflection quotients with genus-four norm-contact curves on weighted Calabi–Yau threefolds, and establishes full support for every additive \(4+2\) splitting using the reflection theorems together with the binary-block Wronskians of [Chapter 2A](02a-binary-blocks.md); [§3B.11](03b-weighted-threefolds.md#3b11-moving-lines-on-a-cubic-threefold-and-global-residue-cancellation) constructs moving lines on an auxiliary cubic threefold with global residue cancellation for residual quotient sectors, [§3B.12](03b-weighted-threefolds.md#3b12-two-prime-p-curvature-simplicity-and-algebraic-formalization) develops coniveau \(\mathcal D\)-submodules, GKZ \(A\)-hypergeometric frames, two-prime \(p\)-curvature simplicity, and finite-cover algebraic Čech–de Rham cohomology, and [§3B.13](03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent) establishes the universal matrix-factorization seed theorem covering double-octic Clifford presentations and six-factor graded Koszul presentations. [Chapter 3C](03c-quadratic-nets.md) covers every smooth sextic \(F(X,Y) = G(X, Q_0(Y), Q_1(Y), Q_2(Y))\) obtained from a ternary net of quadrics (and its \(X/Y\) mirror) through point-pair incidence on a weighted Fano quotient and a family of Fano threefolds, including the three-reflection family via the diagonal net. [Chapter 3D](03d-hodge-loci.md) supports sectors with a paired sign and an order-three symmetry via Hodge loci of surface sections of threefold fibers, supports the full invariant cohomology of the paired-exchange fourfold family through split quadric sections and a second sextic fourfold, and supports the invariant sector of broken paired signs via a \(\beta\)-even Calabi–Yau Weierstrass pencil and singular-pencil specialization.

[Chapter 4](04-known-locus-and-frontier.md) compares the coefficient-space and quotient dimensions of these families, proves full support for the cyclic-six family by deck/exchange descent ([§4.2](04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients)) together with invariant-sector support for paired-sign elliptic-surface quotients and the cyclic-seven coupled Klein family ([§4.3](04-known-locus-and-frontier.md#43-cyclic-seven-symmetry)), and records the generic propagation criterion and representation-theoretic obstructions that define the remaining frontier. The general smooth even-sextic case remains open.
