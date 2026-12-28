# Sextic fourfolds with an involution

Let \(X\) be a smooth sextic fourfold invariant under the involution \(\tau\) changing the signs of three coordinates. Is \(H^4(X,\mathbb Q)^\tau\) supported on a divisor? The generalized Hodge conjecture predicts an affirmative answer. The general case remains open.

A divisor \(D\subset X\) supports a class when that class restricts to zero on \(X\setminus D\). The question asks for one divisor supporting the whole invariant subspace. The involution negates the holomorphic four-form, so this subspace has no \((4,0)\) or \((0,4)\) part. It therefore satisfies the necessary Hodge-theoretic condition for divisor support; the task is to establish the geometric conclusion.

There are two complementary approaches. Geometrically, one constructs supported classes using divisors, algebraic correspondences and families of cycles. Algebraically, one restricts a class to the function field of \(X\): support on some divisor is equivalent to the vanishing of that restriction. A middle degree class is then represented by a rational top form, and its vanishing means that the form has a rational primitive. For hypersurface residues, a rational certificate expresses this exactness by a condition on a rational vector field in the ambient coordinates.

## Reading order

For the shortest route from the geometric question to a calculation, start with the certificate equation ([@diamond-certificate]) and the generic residue criterion ([@generic-residue]). The reduction to \(q=2\) is [@pole-three-reduction]. To check a proposed field, use [@polynomial-check].

For an example of how a construction proves support for a whole family, follow the exchange of two coordinates in [§4.9](04-explicit-constructions.md#selecting-a-source-by-trace). Weighted integration ([@weighted-integration]) and two complementary quotients ([@even-polynomial-quotients]) give the primitives used in [@cyclic-six].

[Chapter 1](01-support-and-certificates.md) develops the common foundations: divisor support, rational exactness, residues and certificates. [Chapter 2](02-geometric-support.md) explains the geometric sources of supported cohomology and the rules for covers, quotients and correspondences. These chapters supply the language used throughout the book.

Chapters 3–8 develop methods with different hypotheses. A fibration separates integration on the fibers from differentiation along the base. Explicit transport constructs rational primitives. Variation and differential modules propagate relations, while Hodge loci construct moving algebraic cycles. Arithmetic tests constrain the cohomology supported on a specified divisor of a fixed variety. Each method is introduced through the problem it addresses.

The applications in Chapters 9–13 combine these tools on substantial families of sextics. [Chapter 14](14-coefficient-families.md) compares their coefficient spaces and symmetry sectors, and examines the limitations of several constructions. Its opening comparison can be read early as a survey. [Chapter 15](15-computation.md) treats construction and verification of certificates and can also be read directly after Chapter 1.

| Chapter | Subject |
| --- | --- |
| [1. Divisor support, residues and certificates](01-support-and-certificates.md) | The intrinsic problem and its rational formulation |
| [2. Geometric support and correspondences](02-geometric-support.md) | Gysin maps, covers, quotients and supported projectors |
| [3. Fibrations and moving points](03-fibrations.md) | The generic fiber, relative support and projection constructions |
| [4. Algebraic constructions and residue transport](04-explicit-constructions.md) | Rational fields, finite covers and contact constructions |
| [5. Variation and propagation of support](05-variation.md) | Generic propagation, strict growth and specialization |
| [6. Rational propagation and moving presentations](06-rational-propagation.md) | Differential modules, trace forms and rational relations |
| [7. Hodge loci and moving classes](07-hodge-loci.md) | Surface sections, moving cycles and Higgs criteria |
| [8. Arithmetic criteria for divisor support](08-arithmetic-support.md) | Divided Frobenius and Galois constraints on a fixed support |
| [9. Binary sextics and torsion contacts](09-binary-blocks.md) | Genus-two torsion and Wronskian constructions |
| [10. Split sextics, elliptic contraction and the K3 remainder](10-split-and-k3.md) | Elliptic companions and K3 correspondences |
| [11. Weighted threefolds and reflection families](11-weighted-threefolds.md) | Norm contacts, reflections and weighted constructions |
| [12. Quadratic nets and pair correspondences](12-quadratic-nets.md) | Incidence on finite covers and Fano threefolds |
| [13. Families constructed from Hodge loci](13-hodge-families.md) | Order-three, paired-exchange and Weierstrass families |
| [14. Coefficient families and symmetry sectors](14-coefficient-families.md) | Scope, dimensions, characters and limitations |
| [15. Computing and checking certificates](15-computation.md) | Coefficient systems, integration and exact verification |

## Notation

We use \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\), \(\tau(X,Y)=(X,-Y)\), and \(X=V(F)\subset\mathbb P^5\) for the fourfold. “\(Y\)-even” means even total degree in the three \(Y\) variables, unless individual coordinate reflections are stated. A residue numerator \(A\) is \(Y\)-odd because the projective volume form changes sign under \(\tau\). In the certificate equation, \(n\) is the ambient projective dimension and \(d=\deg F\), so for a sextic fourfold \(n=5,d=6\). In the fibration chapter, \(n\) is the dimension of the total space. The pole parameter \(q\) is distinct from the denominator degree \(\deg D\).
