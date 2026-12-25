Let \(X=V(F)\subset\mathbb P^5\) be a smooth complex sextic fourfold. Write the coordinates in two triples and suppose \(F\) is invariant under
\[
\tau:(X_0,X_1,X_2,Y_0,Y_1,Y_2)\longmapsto(X_0,X_1,X_2,-Y_0,-Y_1,-Y_2).
\]
The involution negates the holomorphic four-form. The fixed subspace \(H=H^4(X,\mathbb Q)^\tau\) therefore has Hodge coniveau at least one. The generalized Hodge conjecture predicts that some divisor \(Z\subset X\) supports it, or equivalently that
\[
H\subseteq\ker\bigl(H^4(X,\mathbb Q)\longrightarrow H^4(X\setminus Z,\mathbb Q)\bigr).
\]

On the [geometric generic even sextic](04-known-locus-and-frontier.md#one-certificate-for-the-whole-family), supporting even one nonzero primitive invariant class would give support of the invariant part on **every smooth even sextic**. For a [very general member](04-known-locus-and-frontier.md#the-generalized-hodge-conjecture-at-a-very-general-member), \(H\) is the largest rational Hodge substructure of Hodge coniveau at least one in degree four. The same support question is then equivalent to the full rational generalized Hodge conjecture on that member.

As [Voisin](https://www.ms.u-tokyo.ac.jp/journal/abstract_e/jms220116_e.html) observes, establishing this divisor support for general smooth even \(F\) would imply [Voisin’s conjecture](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/symmetriccycles1.pdf) for K3 surfaces obtained as double covers of \(\mathbb{P}^2\) ramified along a smooth sextic curve.

[Chapter 1A](01a-generic-fiber.md) formulates the question as the vanishing of the invariant cohomology at the generic point. For a fibration, the [middle degree theorem](01a-generic-fiber.md#1a2-the-middle-degree-theorem) shows that only the middle cohomology of the generic fiber contributes. If its relevant part is itself supported, the calculation ends there. Otherwise one must account for differentiation along the base and for poles of the primitive on the fiber. On curves these poles contribute moving points with closed differential forms as coefficients. [Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) gives an explicit formula and [§4.7](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) applies the criterion to every smooth sextic fourfold by projection from a line.

Call a polynomial even or odd according to its total degree in \(Y_0,Y_1,Y_2\) modulo two. [Diamond](https://arxiv.org/abs/2603.29157) proves that the prediction is equivalent to the following assertion. For \(q=2\) and every odd monomial \(A\) of degree \(6q\), there exists a homogeneous rational vector field \(v = (v_0, \ldots, v_5)\) of degree \(6q - 5\), with common denominator \(D\) not divisible by \(F\), such that

\[
F^{q+1} \;\bigm|\; A - q \cdot \mathrm{d}F(v) + F \cdot \operatorname{div}(v)
\]

in the local ring \(\mathbb{C}[X_0, X_1, X_2, Y_0, Y_1, Y_2]_{(F)}\).

[Chapter 1B](01-certificates.md#restriction-to-the-generic-point) identifies the class tested by this equation in the function field of \(X\). When the denominator may change, [strictification](05-computation.md) reduces existence to the two identities \(q\cdot\mathrm{d}F(v)=A\) and \(\operatorname{div}v=0\).

The [geometric methods](03-geometric-support.md) establish support on several complete families. These include [split sextics](03a-split-and-k3.md), [two-reflection sextics and additive \(4+2\) splittings](03b-weighted-threefolds.md), the [dihedral family with complementary double-octic pencils](03b-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback), [quadratic nets](03c-quadratic-nets.md), the [paired-exchange family](03d-hodge-loci.md) and the [cyclic-six family](04-known-locus-and-frontier.md#a-cyclic-six-family-and-complementary-quotients). The proofs use finite correspondences, families of curves and variation of the equation. [Chapter 4](04-known-locus-and-frontier.md) compares their ranges and explains what would suffice for the general smooth even sextic, which remains open.
