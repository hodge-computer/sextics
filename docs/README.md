# Sextic fourfolds with an involution

Let \(X\) be a smooth sextic fourfold invariant under the involution \(\tau\) changing the signs of three coordinates. Is \(H^4(X,\mathbb Q)^\tau\) supported on a divisor? The generalized Hodge conjecture predicts an affirmative answer. The general case is open.

## Reading order

A class is supported on a divisor precisely when it dies at the generic point. Over a field \(k\) of characteristic zero choose a fibration over a base of dimension \(b\) with function field \(E\). Let \(P\) be the image of the middle cohomology of the smooth projective generic fiber \(T\) in the cohomology \(M\) of its function field. [Chapter 1A](01a-generic-fiber.md#1a1-the-image-from-the-projective-fiber) studies the space
\[
I(T/E/k)=\operatorname{im}\bigl(H^b_\nabla(E,P)\longrightarrow H^b_\nabla(E,M)\bigr).
\]
The [middle degree theorem](01a-generic-fiber.md#1a2-the-middle-degree-theorem) identifies \(I\) with the image of \(H^{b+\dim T}_{\mathrm{dR}}(T/k)\) in the cohomology of the total field. For a fibration of our fourfold it contains \(H^4_\eta(X/k)\).

Two consequences guide the choice of fibration.

- **To support a whole sector**, it suffices to make its part of \(P\) vanish for a group acting along the fibers. [Chapter 3](03-geometric-support.md#32-curve-correspondences-and-fibrations) deduces the tests for rational curves, surfaces and threefolds. Passing to a finite cover or quotient can make a different fibration available.
- **To test a single class**, one must allow primitives with poles on the fiber. The [boundary criterion](01a-generic-fiber.md#testing-one-class) measures exactly what this adds to differentiation within \(P\). For a [fourfold fibered in curves](03-geometric-support.md#curve-fibrations-of-fourfolds) over \(\mathbb P^3\), it measures the difference between support over a proper subset of the base and support that may use multisections. [Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) computes it on a cubic cover and [§4.7](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) applies it to the residual plane quintic obtained by projecting a smooth sextic from one of its lines. For even equations [§4.8](04-known-locus-and-frontier.md#48-a-genus-four-projection) gives a genus-four fibration and studies the boundaries from tritangent planes.

[Chapter 1B](01-certificates.md#restriction-to-the-generic-point) computes the generic image of a hypersurface residue as a rational differential form modulo exact forms. A Diamond certificate expresses its vanishing in ambient coordinates. Prescribing the poles of the certificate gives a finer problem.

A different use of differentiation is to vary the equation. One supported class can generate an entire space of targets. The geometric version uses families of algebraic cycles and the variation of Hodge structure. The algebraic version asks which linear combinations in a finite space of pole symbols acquire rational primitives. [Chapter 3B](03b-weighted-threefolds.md#regular-frames-and-rational-primitives) uses regular differentials on parameter curves and surfaces to exhibit a nonzero combination. Opposite prime classes propagate it along a graph of monomials. The [three-deck pencil](03b-weighted-threefolds.md#3b15-a-degree-twelve-pencil-for-three-cubic-decks) and the [common quadratic form](03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) illustrate the two cases. On a fixed fourfold, [divided Frobenius](03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) bounds how much of the pole-two space a divisor must carry. [Galois spans](03-geometric-support.md#38-galois-spans-and-individual-supports) and a [test in the middle piece](03-geometric-support.md#the-middle-piece) can force a whole sector on the same divisor from any nonzero complex class in it. On an arbitrary smooth sextic fourfold the middle test also bounds the space of primitive algebraic surface classes. For the [geometric generic even sextic](04-known-locus-and-frontier.md#44-a-generic-support-criterion) the corresponding conclusion follows from multiplication in the Jacobian ring.

| Chapter | Subject |
| --- | --- |
| [1A. Divisor support and the generic fiber](01a-generic-fiber.md) | The two generic images, the middle degree theorem, relative support and moving points |
| [1B. From invariant cohomology to rational certificates](01-certificates.md) | Diamond certificates, the generic residue criterion, normalization, prescribed support, coefficient descent, pencils and specialization |
| [2. Algebraic constructions and residue transport](02-explicit-constructions.md) | Cofactor transport, cubic surfaces, double planes and bitangents, lines on index-one complete intersections, cyclic suspension, closed currents, variation of rational primitives, [integration on variable levels](02-explicit-constructions.md#210-integration-on-variable-levels) and [contact lines at the critical degree](02-explicit-constructions.md#211-contact-lines-at-the-critical-degree) |
| [2A. Binary sextics and torsion contacts](02a-binary-blocks.md) | Genus-two three-torsion, Wronskian spanning theorems and a binary-block construction |
| [3. Geometric support, finite groups and surface fibrations](03-geometric-support.md) | Gysin maps, finite correspondences, vertical support, surface and threefold fibers, normal pairings, supported projectors and divided Frobenius |
| [3A. Split sextics, elliptic contraction and the K3 remainder](03a-split-and-k3.md) | Elliptic companions, polarized splitting and the algebraic Kuga–Satake criterion |
| [3B. Weighted threefolds and two-reflection sextics](03b-weighted-threefolds.md) | Norm-contact curves, Abel–Jacobi residues, finite-jet spanning, two-reflection support, binary summands, moving lines on cubic threefolds, two-prime propagation, moving presentations, complementary dihedral pencils, three cubic decks and a common quadratic form |
| [3C. Quadratic nets and pair correspondences](03c-quadratic-nets.md) | Finite-cover incidence, discriminant conics, Fano threefolds and support without extra reflections |
| [3D. Hodge loci of surface sections](03d-hodge-loci.md) | Invariant sections, trace formulas for moving curves, a Higgs-field criterion, order-three weighted sextics, split quadric sections on a paired-exchange family, and Weierstrass pencils with singular-pencil specialization |
| [4. Families, representations and deformation](04-known-locus-and-frontier.md) | Invariant sectors, coefficient families, generic propagation, curve incidence, projection from a line and a genus-four fibration |
| [5. Computing and checking certificates](05-computation.md) | Strictification, Hessian lower-bound tests, exact coefficient systems, rational integration, cubic currents, factored Kronecker-grid checks, and algebraic residue evaluation |

For theorems on complete families, start with the [comparison of coefficient spaces](04-known-locus-and-frontier.md). The proof for additive \(4+2\) splittings, for instance, combines the Wronskians of Chapter 2A with finite Fano pullbacks, an order-three quotient and the reflection theorems. For the construction or verification of a rational field, Chapters 2 and 5 can be read directly after Chapter 1B.

## Notation

We use \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\), \(\tau(X,Y)=(X,-Y)\), and \(X=V(F)\subset\mathbb P^5\) for the fourfold. “\(Y\)-even” means even total degree in the three \(Y\) variables, unless individual coordinate reflections are stated. A residue numerator \(A\) is \(Y\)-odd because the projective volume form changes sign under \(\tau\). Chapter 1A uses \(n\) for the dimension of the total space. In the certificate equation \(n\) is the ambient projective dimension and \(d=\deg F\), so for a sextic fourfold \(n=5,d=6\). The pole parameter \(q\) is distinct from the denominator degree \(\deg D\).
