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

[Chapter 1](01-certificates.md#restriction-to-the-generic-point) identifies the class tested by this equation in the function field of \(X\). When the denominator may change, [strictification](05-computation.md) reduces existence to the two identities \(q\,\mathrm{d}F(v)=A\) and \(\operatorname{div}v=0\).

A fibration breaks the calculation into two steps. [Chapter 1A](01a-generic-fiber.md) shows that only the middle cohomology of the generic fiber contributes. If the relevant part of that cohomology is itself supported, the calculation ends there. Otherwise one must also account for differentiation along the base and for poles of the primitive on the fiber. In a family of curves the latter contribution is described by moving points with closed differential forms as coefficients. [Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) gives an explicit formula, and [§4.7](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) applies the criterion to any smooth sextic fourfold by projection from a line.

The [geometric methods](03-geometric-support.md) establish support on several complete families. These include [split sextics](03a-split-and-k3.md), [two-reflection sextics and additive \(4+2\) splittings](03b-weighted-threefolds.md), [quadratic nets](03c-quadratic-nets.md), the [paired-exchange family](03d-hodge-loci.md) and the [cyclic-six family](04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients). The proofs use finite correspondences, families of curves and variation of the equation. [Chapter 4](04-known-locus-and-frontier.md) compares their ranges and explains what would suffice for the general smooth even sextic, which remains open.
