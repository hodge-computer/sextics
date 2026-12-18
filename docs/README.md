# Sextic fourfolds with an involution

Let \(X\) be a smooth sextic fourfold invariant under the involution \(\tau\) changing the signs of three coordinates. Is \(H^4(X,\mathbb Q)^\tau\) supported on a divisor? The generalized Hodge conjecture predicts an affirmative answer. The general case is open.

## Reading order

A class is supported precisely when its image at the generic point is zero. [Chapter 1](01-certificates.md#restriction-to-the-generic-point) computes that image for a hypersurface residue as a rational differential form, modulo exact forms. A Diamond certificate expresses the vanishing in ambient coordinates.

[Chapter 1A](01a-generic-fiber.md) studies what happens on choosing a fibration. First take the image of middle cohomology at the generic point of the fiber. If it vanishes in the required sector, support follows. This is how rational curves, surface quotients and pencils of threefolds enter the same argument in Chapters 3–3D. A finite correspondence can change the fibration available for the calculation.

If the fiber image survives, take derivatives along the base. A primitive may itself have poles on the fiber. In relative dimension one their residues give the missing term in the calculation. [Chapter 2](02-explicit-constructions.md#moving-point-currents-on-a-cubic-cover) constructs such primitives on a cubic cover. [Chapter 4](04-known-locus-and-frontier.md#47-plane-sections-and-moving-points) uses plane sections to give a criterion for a single class on any smooth sextic.

A different use of differentiation is to vary the equation. One supported class can generate an entire space of targets. The geometric version uses families of algebraic cycles and the variation of Hodge structure. The algebraic version asks which linear combinations in a finite space of pole symbols acquire rational primitives. [Chapter 3B](03b-weighted-threefolds.md#regular-frames-and-rational-primitives) uses regular differentials on parameter curves to exhibit a nonzero combination and reductions at two primes to propagate it.

| Chapter | Subject |
| --- | --- |
| [1. From invariant cohomology to rational certificates](01-certificates.md) | Diamond certificates, normalization, residues and prescribed support, trace and coefficient descent, pencils, twisted divergence, and singular specialization |
| [1A. Cohomology of the generic fiber](01a-generic-fiber.md) | Integration in two steps, relative support and the boundary of moving points |
| [2. Algebraic constructions and residue transport](02-explicit-constructions.md) | Cofactor transport, cyclic suspension, closed currents and variation of rational primitives |
| [2A. Binary sextics and torsion contacts](02a-binary-blocks.md) | Genus-two three-torsion, Wronskian spanning theorems and a binary-block construction |
| [3. Geometric support](03-geometric-support.md) | Gysin maps, finite correspondences, normal-bundle trace pairings, surface and threefold fibers, and supported projectors |
| [3A. Split sextics and K3 surfaces](03a-split-and-k3.md) | Elliptic companions, polarized splitting and the algebraic Kuga–Satake criterion |
| [3B. Weighted threefolds and two-reflection sextics](03b-weighted-threefolds.md) | Norm-contact curves, Abel–Jacobi residues, finite-jet spanning, two-reflection support, binary summands, moving lines on cubic threefolds, two-prime \(p\)-curvature simplicity, regular trace forms and dihedral sectors |
| [3C. Quadratic nets and pair correspondences](03c-quadratic-nets.md) | Finite-cover incidence, discriminant conics, Fano threefolds and support without extra reflections |
| [3D. Hodge loci of surface sections](03d-hodge-loci.md) | Invariant sections, trace formulas for moving curves, a Higgs-field criterion, order-three weighted sextics, split quadric sections on a paired-exchange family, and Weierstrass pencils with singular-pencil specialization |
| [4. Families, representations and deformation](04-known-locus-and-frontier.md) | Invariant sectors, coefficient families, generic propagation, curve incidence and the plane-section criterion |
| [5. Computing and checking certificates](05-computation.md) | Strictification, Hessian lower-bound tests, exact coefficient systems, rational integration, cubic currents, factored Kronecker-grid checks, and algebraic residue evaluation |

For theorems on complete families, start with the [comparison of coefficient spaces](04-known-locus-and-frontier.md). The proof for additive \(4+2\) splittings, for instance, combines the Wronskians of Chapter 2A with finite Fano pullbacks, an order-three quotient and the reflection theorems. For the construction or verification of a rational field, Chapters 2 and 5 can be read directly after Chapter 1.

## Notation

We use \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\), \(\tau(X,Y)=(X,-Y)\), and \(X=V(F)\subset\mathbb P^5\) for the fourfold. “\(Y\)-even” means even total degree in the three \(Y\) variables, unless individual coordinate reflections are stated. A residue numerator \(A\) is \(Y\)-odd because the projective volume form changes sign under \(\tau\). In the general certificate equation, \(n\) is the ambient projective dimension and \(d=\deg F\); here \(n=5,d=6\). The pole parameter \(q\) is distinct from the denominator degree \(\deg D\).
