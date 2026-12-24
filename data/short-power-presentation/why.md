The sextic has a dense expansion but a short power presentation:

\[
F=\sum_{i=0}^{2}(X_i^6+Y_i^6)+\frac{5}{7^7}\cdot\bigl((L+M)^6+(L-M)^6\bigr),
\]

where \(L=X_0+2\cdot X_1+3\cdot X_2\) and \(M=Y_0+3\cdot Y_1+5\cdot Y_2\). The global involution exchanges the last two powers. The middle catalecticant has rank eight, so the presentation cannot be reduced to a six-power Fermat form by a linear change of coordinates.

Over \(\mathbb C\), the eight power coordinates realize the fourfold as a codimension-two linear section of the Fermat sextic sixfold in \(\mathbb P^7\). This supplies a small configuration of linear forms, an explicit diagonal ambient variety, and a controlled family of linear sections. Vanishing cycles of those sections and correspondences arising from diagonal covers are concrete objects to investigate. The coefficient expansion contains all 236 monomials allowed by the involution, but the eight-form presentation retains information that an arbitrary dense equation lacks.

The ambient geometry does not itself supply the required support. By the Lefschetz hyperplane theorem, \(H^4(Y_6)=\mathbb Q H^2\) on the ambient Fermat sixfold \(Y_6\subset\mathbb P^7\), so any correspondence induced by a family of three-cycles in \(Y_6\) annihilates all of \(H^4(X)_{\mathrm{prim}}\). Nor do the eight forms separate into independent blocks: the scalar Hessian symmetrizer rules out a nontrivial linear direct-sum presentation, and the quadratic apolar base locus recovers the eight power points, leaving only the global involution \(\langle\tau\rangle\) as a projective linear symmetry. Even though the mixed \((4,2)\) and \((2,4)\) contractions have ranks \((1,1)\), \(F\) belongs to neither orientation of the [Chapter 3C quadratic-net theorem](../../docs/03c-quadratic-nets.md), because the binary sextic restrictions \(F(X,0)|_{L=0}\) and \(F(0,Y)|_{M=0}\) both have Galois group \(S_6\) over \(\mathbb Q\) and therefore admit no nontrivial Möbius involution.

Dropping \(5Y_2\) from \(M\) gives [the section with one free coordinate](../short-power-five/solution.md). In that case [§3B.16](../../docs/03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) applies with \(T=L^2\), since the mixed powers use only the two remaining \(Y\)-variables. The proof allows the free coordinate to enter a much larger family of couplings, while retaining its reflection. Here the recovered symmetry group excludes that reflection in either block.

The six-parameter family obtained by varying the coefficients of the six coordinate powers and of \((L+M)^6+(L-M)^6\) up to common scale has **irreducible invariant primitive variation**, even over a dominant base change. Indeed the last summand contains every even monomial of degree six, so [varying the diagonal coefficients](../../docs/04-known-locus-and-frontier.md#varying-the-diagonal-coefficients) supplies every reduced even deformation at Fermat.

On the fixed fourfold, **a divisor supporting any nonzero complex invariant primitive class supports all of \(H^4(X,\mathbb Q)_{\mathrm{prim}}^\tau\)**. This sector has dimension \(1282\) and Hodge numbers \((208,866,208)\). A single component whose Gysin image projects nontrivially to this sector must have \(h^{2,0}\ge208\) on its resolution.

Apply [divided Frobenius](../../docs/03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) with \(f=F\) at \(11,29,43\). Write \(c=5/7^7\). At a singular point put \(r=X_0\), \(s=Y_0\). The gradient equations force \(X_i^5=\ell_i\cdot r^5\) and \(Y_i^5=m_i\cdot s^5\), where \(\ell,m\) are the coefficient vectors of \(L,M\). Thus \((r,s)\ne(0,0)\) and \(L=t\cdot r\), \(M=u\cdot s\) for
\[
 t=1+\alpha+\beta,\qquad u=1+\beta'+\gamma,\qquad
 \alpha^5=2^6,\quad \beta^5=(\beta')^5=3^6,\quad\gamma^5=5^6.
\]
Put \(B_\pm=(t\cdot r\pm u\cdot s)^5\). The first gradient equation in each block would give a common projective zero of \(r^5+c\cdot(B_++B_-)\) and \(s^5+c\cdot(B_+-B_-)\). The product of their homogeneous resultants over the \(25^2\) choices of \((t,u)\) with multiplicities is \(10,2,3\) modulo \(11,29,43\), respectively. All three reductions are smooth.

At \(29,43\) extract the coefficients of \(F^{2p-2}\) modulo \(p^2\) before division. Expand in \(\sum X_i^6\), \(\sum Y_i^6\) and the pair of powers. For a required exponent tuple \(E=(E_X,E_Y)\), choosing powers \(i,j\) of the two sums forces exponents \(|E_X|-6i,|E_Y|-6j\) of \(L,M\) in the third factor. This leaves two separate ternary coefficient extractions. Eliminate the eighteen odd sextic monomials containing fifth powers using the partials multiplied by opposite-block coordinates. The characteristic polynomials of \(C_p\) have irreducible factor degrees
\[
 \begin{array}{c|l}
 p&\text{degrees}\\ \hline
 29&1,53,73,81\\
 43&20,188 .
 \end{array}
\]
The only common subset sums are \(0,208\). Thus every [Galois span](../../docs/03-geometric-support.md#38-galois-spans-and-individual-supports) with positive top has full top.

For the large factor test use \(n=208+866+208=1282\). The part of \(43^{188}-1\) supported on primes at most \(822404\) is \(b=8870872363306800\). Modulo the degree-\(188\) factor, put \(w=t^b\). The constant terms of the reduced representatives of \(w,w^{43^{94}},w^{43^4}\) are \(21,34,2\), respectively. Thus \(w\) lies in neither maximal proper subfield. The degree \(188>104\) forces multiplicity one, giving the zero-or-full alternative on top.

For [the middle piece](../../docs/03-geometric-support.md#the-middle-piece) use \(p=11\). Apply the same two-block expansion modulo \(p^3\) to
\[
 F^{3p-3}-2F(Z^p)\cdot F^{2p-3}+F(Z^p)^2\cdot F^{p-3}
\]
and divide the required coefficients by \(p^2\). The last term contributes only for even columns. Indeed a contributing exponent of \(F^2\) must be bounded componentwise by the column exponent and hence equal it, since both have degree twelve. By the volume sign the \(3080\) odd monomials of degree twelve give the invariant block and the \(3108\) even ones the anti-invariant block. Starting with the annihilator of the degree-seven multiples of the partials in each block gives
\[
 \begin{array}{c|rrrrrr}
  \dim E_r & r=0 & 1 & 2 & 3 & 4 & 5\\ \hline
  \tau=+1 &866&658&450&242&34&0\\
  \tau=-1 &885&666&447&228&9&0
 \end{array}
\]
The first row excludes any nonzero geometric subspace of pure type \((2,2)\) in the invariant primitive sector. Together with the top test this proves the support assertion.

The vanishing in both rows shows that **every algebraic surface class is ambient**. A surface of degree \(d\) has class \((d/6)\cdot h^2\) in rational cohomology, where \(h\) is the hyperplane class. The self-intersection \(d^2/6\) is integral, so \(6\mid d\). Thus the group of numerical classes is \(N^2(X)=\mathbb Z\cdot h^2\). Every sextic over \(\mathbb Q\) congruent coefficientwise to \(F\) modulo \(11^2\) has the same smooth reduction and the same full middle matrix. The conclusion about surfaces therefore applies even to such sextics without the involution.

Modulo five the Jacobian ideal is generated by the coordinate fifth powers, so the residue with numerator \(X_0^3\cdot Y_0^3\) is nonzero. A certificate for it would therefore imply [certificates for every odd numerator at both pole orders](../../docs/01-certificates.md#the-hypersurface-and-its-targets). The existence of such a certificate remains open.
