This is a deliberately contrasting test beside the sparse, highly organized examples. The sextic contains all 236 monomials of total degree six that are even under the global \(Y\)-sign involution. The six pure sixth powers have coefficient one; every other coefficient is a small, explicitly specified rational number with denominator \(9973\). The target remains the short monomial \(X_0^3\cdot Y_0^3\).

The small coefficients have a purpose. Derivative bounds give a direct smoothness certificate for this particular rational polynomial, so the entry does not rest on the assertion that a random equation is probably smooth.

The equation is close to Fermat in its coefficients, and Fermat's targets have explicit constructions. This suggests investigating deformation methods: expand a candidate field in the perturbation parameter and study the equations at successive orders. But a formal series, or several successful finite-order corrections, does not automatically give a homogeneous rational field at the specified parameter value. Controlling that passage is part of the mathematical problem.

Density alone proves little about hidden geometry: a polynomial with many terms can arise from a simple one under a coordinate change, so this entry should not be described as generic merely because its expansion is long. For this exact polynomial, however, direct linear-algebraic invariants rule out the standard hidden structures: the \(56\times 56\) middle catalecticant has full rank \(56\) (excluding short-power presentations), the Hessian symmetrizer space is scalar (excluding linear direct-sum splittings), both \(6\times 15\) mixed bidegree contractions \(F_{2,4}\) and \(F_{4,2}\) have exact rank \(5\) (excluding both orientations of the [Chapter 3C quadratic-net theorem](../../docs/03c-quadratic-nets.md), which require rank at most \(3\), and every single-block reflection, which drops rank to at most \(4\); the drop from \(6\) to \(5\) comes from two explicit rank-two dual differential annihilators produced by the deterministic coefficient generator), and the block-linear projective symmetry group is trivial, \(\operatorname{Aut}_{\mathrm{PGL}_3(X)\times\mathrm{PGL}_3(Y)}(X)=\langle\tau\rangle\). In particular, the general extension deficits of [§4.6](../../docs/04-known-locus-and-frontier.md#46-quotient-representations-and-extension-obstructions) apply with no nontrivial block-linear symmetry sector. Its role is a concrete reproducible benchmark for methods that claim to tolerate many simultaneous couplings.

Unlike the more structured targets, this instance offers no singled-out contact configuration or favorable quotient as a starting promise. Its value is comparative: a technique developed on a sparse family can be tested here to expose which hypotheses it actually needs. [Chapter 5](../../docs/05-computation.md) discusses the distinction between a bounded computation, a formal deformation, and an exact certificate.

This fixed equation shares a rigidity property of the [geometric generic member](../../docs/04-known-locus-and-frontier.md#44-a-generic-support-criterion). **A divisor supporting any nonzero complex invariant primitive class supports all of \(H^4(X,\mathbb Q)_{\mathrm{prim}}^\tau\) on that same divisor.** This sector has dimension \(1282\) and Hodge numbers \((208,866,208)\). A single component whose Gysin image projects nontrivially to it must have at least \(208\) independent holomorphic two-forms on its resolution.

Use [divided Frobenius](../../docs/03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) with \(f=9973F\). At \(13,19,23\) the homogeneous Jacobian quotient has dimension \(5^6\) by reduction through degree \(25\), where it vanishes. Thus all three primes are good. For the matrix, form \(f^{p-1}\) modulo \(p^2\) and square by convolution just at the specified exponents. In degree six eliminate the eighteen relations from partials times opposite-block coordinates among the \(226\) odd monomials. The irreducible factor degrees on the quotient are
\[
\begin{array}{c|l}
p&\text{degrees}\\ \hline
13&1,14,193\\
19&2,4,4,7,191\\
23&1,4,6,32,165 .
\end{array}
\]
The first two rows allow dimensions \(0,15,193,208\) for a [Galois span](../../docs/03-geometric-support.md#38-galois-spans-and-individual-supports) on top. The third eliminates \(15\) and \(193\).

For the large factor test at \(13\), the ambient dimension is \(1282\) and the part of \(13^{193}-1\) supported on primes at most \(822404\) is \(12\). To check this, divide out \(12\) and test the primes congruent to \(1\) modulo \(193\) up to the bound, by the order of \(13\). A root of degree \(193\) still has degree \(193\) after taking its twelfth power. Otherwise that power would lie in the prime field, since \(193\) is prime, giving an equation of degree twelve for the root. Thus the multiplicity is one, giving the zero-or-full alternative on top.

For [the middle piece](../../docs/03-geometric-support.md#the-middle-piece) use \(p=13\). Starting with \(P=1\) modulo \(p^3\), apply \(P\mapsto P\cdot(f^p-f(Z^p))/p\) twice, losing one digit of precision each time. Multiply by \(f^{10}\) to obtain \(G_f^2\cdot f^{10}\) modulo \(13\). The \(3080\) odd and \(3108\) even monomials of degree twelve index the invariant and anti-invariant blocks respectively, by the volume sign. Take \(E_0\) in each block to be the annihilator of the degree-seven multiples of the partials. The successive dimensions are
\[
 \begin{array}{c|rrrrrr}
  \dim E_r & r=0 & 1 & 2 & 3 & 4 & 5\\ \hline
  \tau=+1 &866&658&450&242&34&0\\
  \tau=-1 &885&666&447&228&9&0
 \end{array}
\]
The first row excludes any nonzero geometric subspace of pure type \((2,2)\) in the invariant primitive sector. Together with the top test this proves the support assertion, which holds for every integral even equation congruent coefficientwise to \(9973F\) modulo \(13^2\cdot19\cdot23=73853\).

The two rows together show that **every algebraic surface class is ambient**. A surface of degree \(d\) has class \((d/6)\cdot h^2\) in rational cohomology, where \(h\) is the hyperplane class. Its self-intersection \(d^2/6\) is integral, so \(6\mid d\). Thus the group of numerical classes is \(N^2(X)=\mathbb Z\cdot h^2\). This uses only the middle test. Every sextic over \(\mathbb Q\) congruent coefficientwise to \(9973F\) modulo \(13^2\) has the same smooth reduction and the same full middle matrix, even without the involution.

At \(13\), adjoining \(X_0^3\cdot Y_0^3\) to the degree-six relations increases their rank from \(18\) to \(19\). The target is therefore nonzero. A certificate for it would imply [certificates for every odd numerator at both pole orders](../../docs/01-certificates.md#the-hypersurface-and-its-targets). The existence of such a certificate remains open.
