The sextic has a dense expansion but a short power presentation:

\[
F=\sum_{i=0}^{2}(X_i^6+Y_i^6)+\frac{5}{7^7}\cdot\bigl((L+M)^6+(L-M)^6\bigr),
\]

where \(L=X_0+2\cdot X_1+3\cdot X_2\) and \(M=Y_0+3\cdot Y_1+5\cdot Y_2\). The global involution exchanges the last two powers. The middle catalecticant has rank eight, so the presentation cannot be reduced to a six-power Fermat form by a linear change of coordinates.

Over \(\mathbb C\), the eight power coordinates realize the fourfold as a codimension-two linear section of the Fermat sextic sixfold in \(\mathbb P^7\). This supplies a small configuration of linear forms, an explicit diagonal ambient variety, and a controlled family of linear sections. Vanishing cycles of those sections and correspondences arising from diagonal covers are concrete objects to investigate. The coefficient expansion contains all 236 monomials allowed by the involution, but the eight-form presentation retains information that an arbitrary dense equation lacks.

The ambient geometry does not itself supply the required support. By the Lefschetz hyperplane theorem, \(H^4(Y_6)=\mathbb Q H^2\) on the ambient Fermat sixfold \(Y_6\subset\mathbb P^7\), so any correspondence induced by a family of three-cycles in \(Y_6\) annihilates all of \(H^4(X)_{\mathrm{prim}}\). Nor do the eight forms separate into independent blocks: the scalar Hessian symmetrizer rules out a nontrivial linear direct-sum presentation, and the quadratic apolar base locus recovers the eight power points, leaving only the global involution \(\langle\tau\rangle\) as a projective linear symmetry. Even though the mixed \((4,2)\) and \((2,4)\) contractions have ranks \((1,1)\), \(F\) belongs to neither orientation of the [Chapter 3C quadratic-net theorem](../../docs/03c-quadratic-nets.md), because the binary sextic restrictions \(F(X,0)|_{L=0}\) and \(F(0,Y)|_{M=0}\) both have Galois group \(S_6\) over \(\mathbb Q\) and therefore admit no nontrivial Möbius involution.

Dropping \(5Y_2\) from \(M\) gives [the section with one free coordinate](../short-power-five/solution.md). In that case [§3B.16](../../docs/03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) applies with \(T=L^2\), since the mixed powers use only the two remaining \(Y\)-variables. The proof allows the free coordinate to enter a much larger family of couplings, while retaining its reflection. Here the recovered symmetry group excludes that reflection in either block.

The six-parameter family obtained by varying the coefficients of the six coordinate powers and of \((L+M)^6+(L-M)^6\) up to common scale has scalar weight-four Higgs commutant on \(H^{3,1}(X)^\tau\). Thus the invariant primitive variation splits as \(V_{\mathrm{tr}}\oplus V_{(2,2)}^{\mathrm{flat}}\), with a single irreducible transcendental variation of Hodge numbers \((208,866-d_{\mathrm{flat}},208)\), where \(0\le d_{\mathrm{flat}}\le 290\) is the rank of the flat summand.

On this fixed fourfold, any divisor supporting the residue of \(A=X_0^3\cdot Y_0^3\) supports all \(208\) invariant \((3,1)\) directions and their conjugates. In particular, resolutions of its components satisfy \(\sum_i h^{2,0}(\widetilde D_i)\ge208\), even if the support exists only on this fiber.

Apply [§3.7](../../docs/03-geometric-support.md#37-divided-frobenius-and-support-on-a-fixed-fourfold) at \(23\). To check smooth reduction, note that \(5/7^7\equiv1\). At a singular point write \(r=X_0\), \(s=Y_0\). The gradient equations force \(X_i^5=\ell_i\cdot r^5\) and \(Y_i^5=m_i\cdot s^5\), where \(\ell,m\) are the coefficient vectors of \(L,M\). Thus \((r,s)\ne(0,0)\) and \(L=t\cdot r\), \(M=u\cdot s\) for
\[
 t\in1+12\mu_5+8\mu_5,\qquad u\in1+8\mu_5+9\mu_5.
\]
Put \(B_\pm=(t\cdot r\pm u\cdot s)^5\). The first gradient equation in each block would give a common projective zero of \(r^5+B_++B_-\) and \(s^5+B_+-B_-\). Multiplying their homogeneous resultants over the \(25^2\) choices of \((t,u)\) gives \(2\) modulo \(23\). One can use the Sylvester determinants in \(\mathbb F_{23}[w]/(1+w+w^2+w^3+w^4)\), taking the five powers of \(w\) for \(\mu_5\).

To compute \(C_{23}\), extract the coefficients of \(F^{44}\) modulo \(529\) before division. Expand in \(\sum X_i^6\), \(\sum Y_i^6\) and the pair of powers. For a required exponent tuple \(E=(E_X,E_Y)\), choosing powers \(i,j\) of the two sums forces exponents \(|E_X|-6i,|E_Y|-6j\) of \(L,M\) in the third factor. This leaves two separate ternary coefficient extractions. Of the \(226\) odd sextic monomials, eliminate the eighteen containing fifth powers using the partials multiplied by coordinates from the opposite block. In increasing lexicographic order of the remaining exponent tuples, with the \(X\) variables first, one obtains
\[
 \det C_{23}\equiv11,\qquad \det[\bar A,C_{23}\bar A,\ldots,C_{23}^{207}\bar A]\equiv15\pmod{23}.
\]
Thus the single target already forces the full invariant pole-two space on the same divisor. The calculation leaves open how to construct such a divisor and what further support it supplies in type \((2,2)\).
