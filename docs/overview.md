Let \(X=V(F)\subset\mathbb P^5\) be a smooth complex sextic fourfold. Write the coordinates in two triples and suppose \(F\) is invariant under
\[
\tau:(X_0,X_1,X_2,Y_0,Y_1,Y_2)\longmapsto(X_0,X_1,X_2,-Y_0,-Y_1,-Y_2).
\]
The involution negates the holomorphic four-form. The fixed subspace \(H=H^4(X,\mathbb Q)^\tau\) therefore has Hodge coniveau at least one. The generalized Hodge conjecture predicts that some divisor \(Z\subset X\) supports it, or equivalently that
\[
H\subseteq\ker\bigl(H^4(X,\mathbb Q)\longrightarrow H^4(X\setminus Z,\mathbb Q)\bigr).
\]

As [Voisin](https://www.ms.u-tokyo.ac.jp/journal/abstract_e/jms220116_e.html) observes, establishing this divisor support for general smooth even \(F\) would imply [Voisin’s conjecture](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/symmetriccycles1.pdf) for K3 surfaces obtained as double covers of \(\mathbb{P}^2\) ramified along a smooth sextic curve.

A class is supported on some divisor precisely when it [vanishes at the generic point](01-support-and-certificates.md#11-divisor-support-and-the-generic-image). In middle degree this is a rational integration problem: a top form representing the restricted class must have a rational primitive. For a hypersurface residue, that condition has an explicit expression in ambient coordinates.

Call a polynomial even or odd according to its total degree in \(Y_0,Y_1,Y_2\) modulo two. [Diamond](https://arxiv.org/abs/2603.29157) proves that the prediction is equivalent to the following assertion. For \(q=2\) and every odd monomial \(A\) of degree \(6q\), there exists a homogeneous rational vector field \(v = (v_0, \ldots, v_5)\) of degree \(6q - 5\), with common denominator \(D\) not divisible by \(F\), such that

\[
F^{q+1} \;\bigm|\; A - q \cdot \mathrm{d}F(v) + F \cdot \operatorname{div}(v)
\]

in the local ring \(\mathbb{C}[X_0, X_1, X_2, Y_0, Y_1, Y_2]_{(F)}\).

[Chapter 1](01-support-and-certificates.md#14-restriction-to-the-generic-point) proves the equivalence with rational exactness and explains how the denominator records a supporting divisor. [Chapter 4](04-explicit-constructions.md) develops constructions of such fields, and [Chapter 15](15-computation.md) treats their computation and exact verification.

The [geometric methods](02-geometric-support.md) establish support on several complete families. These include [split sextics](10-split-and-k3.md), [two-reflection sextics and additive \(4+2\) splittings](11-weighted-threefolds.md), the [dihedral family with complementary double-octic pencils](11-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback), [quadratic nets](12-quadratic-nets.md), the [paired-exchange family](13-hodge-families.md) and the [cyclic-six family](14-coefficient-families.md#a-cyclic-six-family-and-complementary-quotients). The proofs use finite correspondences, families of curves and variation of the equation. [Chapter 14](14-coefficient-families.md) compares their ranges. The general smooth even-sextic problem remains open.

A [fibration](03-fibrations.md#31-the-image-from-the-projective-fiber) supplies one way to organize the integration problem. The middle degree theorem relates the generic image of the total space to the middle cohomology of its generic fiber. Its consequences include fiberwise support criteria and, for curve fibers, formulas involving moving points. This method complements the direct constructions and the geometric rules for transferring support.

On the [geometric generic even sextic](05-variation.md#52-one-certificate-for-the-whole-family), supporting even one nonzero primitive invariant class would give support of the invariant part on **every smooth even sextic**. For a [very general member](05-variation.md#the-generalized-hodge-conjecture-at-a-very-general-member), \(H\) is the largest rational Hodge substructure of Hodge coniveau at least one in degree four. The same support question is then equivalent to the full rational generalized Hodge conjecture on that member.

The [reading guide](README.md) gives a route through the foundations, methods and applications.

**Acknowledgment.** This book grew out of the collaborative research at hodge.computer. Its contributors, often working with the assistance of large language models, have generalized and combined many of the original arguments. The repository’s development history records individual contributions.
