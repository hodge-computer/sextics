The smallest possible increase in the number of quadrics already changes the degree of the plane map from four to one. In this example one can also rule out every linear pencil confined to either coordinate block as a source of relative exactness.

Write
\[
 C=X_0\cdot X_1\cdot X_2\cdot(X_0+X_1+X_2), \qquad Q=Y_0\cdot Y_1+Y_1\cdot Y_2+Y_2\cdot Y_0.
\]
Removing just \(5C\cdot Q\) puts the equation in the diagonal quadratic net of [Chapter 12](../../docs/12-quadratic-nets.md), with support for every invariant class. Both equations reduce to Fermat modulo \(5\). This proves smoothness, and \(X_0^3\cdot Y_0^3\) survives in both Jacobian rings since it survives modulo the fifth powers and the smooth Jacobian complete intersections have constant Hilbert function.

With the fourth quadric present, the coefficients of the \(X\)-quartics now span exactly
\[
 N=\langle Y_0^2,Y_1^2,Y_2^2,Q\rangle.
\]
The opposite contraction has rank six, since the three \(Y_i^4\) supply the squares and the three \(Y_i^2\cdot Y_j^2\) supply the mixed quadrics modulo squares. Neither orientation admits a net. The first three coordinates of the plane map have four sheets. At a general point the four sign choices modulo simultaneous sign give distinct values of \(Q\), so the map through \(N\) is birational onto a quartic. There are no pairs of distinct sheets over its generic point.

The failure of the line construction in [§12.5](../../docs/12-quadratic-nets.md#125-scope-of-the-construction) is particularly narrow here. On any line where the three coordinate restrictions are pairwise independent, their squares span the binary quadrics. On \(Y_i=t\cdot Y_j\), the cross term in \(Q\) has coefficient \(1+t\), so only the three lines \(Y_i+Y_j=0\) give rank two. Thus no pencil of lines retains rank two throughout. For a general line the weighted equations have degrees \((4,6)\) in \(\mathbb P(1,1,1,2,2,2)\), with canonical sheaf \(\mathcal O(1)\). Thus the Fano argument fails even on a general line of an arbitrarily chosen pencil.

One can also control changes of coordinates. Index a matrix by the 56 monomials of degree three, with entry \((a+b)!\cdot[Z^{a+b}]F\) for exponent vectors \(a,b\) and multi-index factorial. The row for \(Y_0\cdot Y_1\cdot Y_2\) vanishes. Deleting that row and column gives determinant \(54\bmod 101\). Thus the only cubic differential operator killing \(F\), up to scale, is \(\partial_{Y_0}\partial_{Y_1}\partial_{Y_2}\). A linear additive splitting would give many mixed operators. Unique factorization forces every linear symmetry to permute the three \(Y\) axes. The common kernel of the linear forms \(\partial_{Y_i}^5 F\) recovers the \(X\) block.

The Fermat restriction to that block has Hessian determinant proportional to \((X_0\cdot X_1\cdot X_2)^4\), so both blocks act by monomial matrices. Normalize to preserve \(F\) exactly. All scales are sixth roots of unity. The distinct absolute coefficients \(5,10,15\) on \(X_j^2\cdot X_k^2\cdot Y_i^2\), for complementary indices, fix both permutations. Preserving \(C\cdot Q\) then forces equal scales within each block by comparing its monomials. The \(X_i^2\cdot Y_i^4\) terms force their ratio to be a sign. Only the imposed involution remains projectively.

The assertion about relative exactness follows from a uniform version of the [pencil test in Chapter 1](../../docs/01-support-and-certificates.md#testing-exactness-on-a-pencil).

We give the calculation for \(Y\)-pencils and repeat it with the blocks interchanged. Work modulo \(7\), with \(N=(a,b,c)^t\), \(H=N^t\cdot Y\), and \(T_i=X_i^7\cdot(\prod_{j=0}^5 Z_j)^6\) with \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). Form two matrices with indices \(0,1,2\),
\[
 M_{ij}=[T_i]\bigl(X_j\cdot F^6\cdot H^6\bigr),\qquad B_{ij}=[T_i]\bigl(Y_j\cdot A\cdot F^5\cdot H^6\bigr) .
\]
On \(c\ne0\), extracting the central \(Y\)-coefficient after multiplication by \(H^6\) equals \(c^6\) times extraction at \(Y_0^6\cdot Y_1^6\) after substituting \(Y_2=-(a\cdot Y_0+b\cdot Y_1)/c\), since \(\binom6k=(-1)^k\) in the field. The other charts follow by permuting the variables. Hence up to a common unit these are the extraction matrix on the three \(X\)'s and the initial map for the numerator \(L\cdot A\) with \(L\) linear in \(Y\). Parity excludes outputs linear in the remaining \(Y\)'s, and \(B\cdot N=0\).

Two polynomial checks suffice over \(\overline{\mathbb F}_7\).

* Put \(D=\det M\), \(P=D(z,1,0)\), \(U=-D_c(z,1,0)\), \(V=P'\). Then \(D(1,0,0)=1\) (or \(5\) with blocks interchanged) and \(\gcd(P,V)=\gcd(P,D(U,0,V))=1\). A line in \(D=0\) would have equation \(a=u\cdot b+v\cdot c\). Substituting and differentiating gives \(P(u)=0\) and \(v=U(u)/V(u)\). At \(b=0\) this contradicts the second gcd.
* The \(2\times 2\) minors of \(B(z,1,2(z+1))\) have gcd one and \(B(1,0,2)\) has rank two. Thus \(B\) has rank two everywhere on \(c=2(a+b)\), which meets every projective line.

Consequently every line of hyperplanes has a member with \(M\) invertible and \(\ker B=\langle N\rangle\), since both are open conditions. To apply this to a putative exact pencil, specialize its coefficients and primitive together to a number field, preserving independence and nonzero denominators. At a place over \(7\) take an integral basis of the saturated pencil lattice, so its reduction is still a line. After a finite extension lift a good member and an independent direction \(L\) to a basis. Changing the pencil parameter preserves relative exactness. Specialize there by the constant Laurent coefficient after solving for a coordinate with unit coefficient. The relative volume supplies \(L\) up to a nonzero scalar. The section retains the pure \(X\) Fermat terms, so its denominator has nonzero reduction.

The initial extraction is nonzero. Over a residue extension each further step uses the corresponding Frobenius twist of the matrix on the section, still invertible, because clearing a pole with denominator \(f^7\) replaces \(f\) by its coefficientwise Frobenius twist after extraction. This contradicts eventual vanishing for an exact form. The argument requires no smooth reduction of the section. It leaves open primitives using differentiation along the base and correspondences other than these pencil constructions. Mixed pencils are outside this test.

The size of a possible support can also be tested on the fixed fourfold. In fact **any divisor supporting this residue supports every odd sextic residue at pole order two**. Thus the resolutions of its components must supply at least \(208\) independent holomorphic two-forms in total.

Use [§8.1](../../docs/08-arithmetic-support.md#81-divided-frobenius-and-support-on-a-fixed-fourfold) at \(11\). The Jacobian ideal has colength \(5^6\) modulo \(11\), checked by homogeneous Gröbner reduction. Order the odd sextic monomials lexicographically by increasing exponent tuple in the displayed variable order. Eliminate the eighteen containing fifth powers using the partials multiplied by coordinates from the opposite block. In the remaining basis the determinants of \(C_{11}\) and of the columns \(A,C_{11}A,\ldots,C_{11}^{207}A\) are respectively \(2,9\) modulo \(11\).

The same calculation works with algebraically independent complex coefficients on all even monomials and the same \(A\). Indeed they can be embedded in \(\mathbb Q_{11}\) with the prescribed residues modulo \(121\), choosing each successively transcendental over the field generated by its predecessors. The test therefore has the same full rank on such a fourfold. The need to support all \(208\) directions is already present in this sparse example.
