The [block swap in Chapter 3A](../../docs/03a-split-and-k3.md#3a4-when-the-involution-swaps-the-blocks) leaves an exterior square. Here the branch sextic has an extra reflection and the double plane has **geometric Picard rank exactly nine**. This cuts the rank of the remaining problem from \(210\) in [the Picard-one example](../polarized-k3-remainder/why.md) to \(78\).

Put \(U=X+Y,\ V=X-Y,\ B(x,y,z)=x^2\cdot y^2\cdot z^2\). With \(f\) as displayed in the statement,
\[
 F=\tfrac12\cdot(f(U)+f(V)),\qquad A=\tfrac14\cdot(B(U)-B(V)).
\]
The sign of \(Y\) exchanges the blocks. The mixed contractions in the original coordinates both have rank six, and the Hessian symmetrizer has dimension two, spanned by the two block projections. Thus neither a quadratic net nor a different additive decomposition gives support here. The projector in [§3A.5](../../docs/03a-split-and-k3.md#a-polynomial-test-for-the-constructed-part) retains all of \(A\). In the ternary sextic ring, the nine linear multiples of the partials have rank nine, increasing to ten on adjoining \(B\).

On \(S=(w^2=f)\) let \(r\) negate \(z\) and fix \(w\). Its fixed curve is the genus-two double cover of \(z=0\). The two points over \([0:0:1]\) are exchanged because \(w\) has weight three. Lefschetz gives trace \(-4\) on \(H^2\), hence dimensions \(9,13\) for the two signs. The positive space is algebraic since the holomorphic form is negative. As shown below this accounts for all algebraic classes. The degree-six numerator \(B\) is even in \(z\), so with the volume sign it belongs to the negative space, just like the holomorphic form. A numerator odd in \(z\) would supply an algebraic leg instead.

Consequently the target has nonzero projection to \(\Lambda^2 T(S)\), of type \((11,56,11)\). In fact it requires that entire rational Hodge structure. By Zarhin's theorem the Hodge endomorphism field of \(T(S)\) has degree dividing the prime \(13\). Its degree is odd, excluding CM. A totally real field of degree \(13\) would leave only one dimension at the embedding carrying the period and its conjugate. Thus the field is \(\mathbb Q\), the Hodge group is \(\mathrm{SO}_{13}\), and its exterior square is the irreducible adjoint representation. Since an automorphism acts on the transcendental part through a Hodge endomorphism, the field calculation excludes a non-symplectic automorphism of order three, the unconditional case of [§3A.6](../../docs/03a-split-and-k3.md#an-unconditional-order-three-family). The reflection supplies algebraic classes without giving that correspondence.

To check the Picard rank, use two reductions. The branch curve is smooth modulo both \(3\) and \(5\), by the projective Jacobian criterion. Let \(G_p\) be geometric Frobenius on the negative space of \(H^2(1)\). For \(q=p^n\) write \(f(x,y,z)=g(x,y,z^2)\). If \(\chi_q\) is the quadratic character extended by zero, then
\[
 p^n\cdot\operatorname{Tr}(G_p^n)
 =1+\sum_{[x:y]\in\mathbb P^1(\mathbb F_q)}
       \sum_{t\in\mathbb F_q} \chi_q(t\cdot g(x,y,t)).
\]
Indeed subtract the count twisted by \(r\) from the ordinary count and divide by two. Over the line of directions this weights the square and nonsquare values of \(t\) oppositely. The two points over the remaining vertex give the initial one. The table gives the six traces before normalization.

| \(p\) | \(n=1\) | \(2\) | \(3\) | \(4\) | \(5\) | \(6\) |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 7 | −17 | 319 | 691 | −467 |
| 5 | 1 | 51 | −149 | −1949 | 2251 | 60201 |

Newton identities give the first six coefficients of \(\det(1-t\cdot G_p)\). Orthogonality leaves two reciprocal completions. After dividing out the forced factor \(1\mp t\), write the quotient as \(t^6\cdot R(t+t^{-1})\). Only the completion with factor \(1-t\) has all six roots of \(R\) in \([-2,2]\), as required by the Weil bounds. For \(p=3,5\) the remaining degree-twelve polynomial \(Q_p\) is irreducible modulo \(23,79\) respectively and has denominator \(p\), so none of its roots is a root of unity. This bounds the geometric Picard rank by ten.

Suppose it were ten. By smooth proper base change the same twelve-dimensional orthogonal complement of algebraic classes over \(\mathbb Q_{11}\) would have Frobenius polynomial \(Q_p\) at both primes. On this space the pairing with \(G_p-G_p^{-1}\) in the second argument is alternating and nonsingular. Its determinant is a square, so the discriminant of the symmetric pairing has square class
\[
 \det(G_p-G_p^{-1})=Q_p(1)\cdot Q_p(-1).
\]
The values are \(20/9\) and \(41/25\), whose ratio is a nonsquare modulo eleven. This contradiction proves the rank assertion.

The rank calculation sharply restricts constructions through a product of curves. Put \(T=T(S)_{\mathbb Q}\) and \(M=(\Lambda^2 T)(1)\). A nonzero Hodge map from \(M\) to \(H^1(C)\otimes H^1(D)\) forces **both** Jacobians to contain the same simple abelian variety of dimension \(32\) up to isogeny. A nonzero Hodge map from \(M\) to \(H^2\) of an abelian variety forces two copies there. These restrictions concern the choice of source for a correspondence. They impose no genus bound on arbitrary supporting divisors.

Indeed the product of \(r\) with the covering involution is symplectic. Its invariant lattice is \(U^3\oplus E_8(-2)\) by [van Geemen and Sarti, §1.3](https://arxiv.org/pdf/math/0602015), where \(U\) is the hyperbolic plane. Rationally this is the sum of \(T\) and the degree-two polarization. Move the polarization into one hyperbolic plane by Witt extension and scale the complement by \(1/2\). Since the rational \(E_8\) form is the ordinary dot product, this gives \(U^2\oplus\langle-1\rangle^9\). Scaling preserves the even Clifford algebra. Multiplication by a fixed negative unit vector identifies it with the full Clifford algebra of \(U^2\oplus\langle-1\rangle^8\). Each hyperbolic plane contributes a split matrix factor of size two. Pairing the eight negative generators gives alternately Hamilton and split quaternion factors, since multiplying the remaining generators by each pair's product reverses their squares. The Hamilton factors cancel, giving \(C^+(T)\simeq M_{64}(\mathbb Q)\). A minimal left ideal thus gives a rational spin module \(\Sigma=H^1(B_{\rm spin})\) by [Kuga–Satake](../../docs/03a-split-and-k3.md#3a6-an-algebraic-kugasatake-criterion). Absolute irreducibility gives simplicity.

In the joint Hodge Lie algebra the simple ideal mapping onto \(\mathfrak{so}(T)\) acts on weight-one inputs only by trivial and spin representations. Indeed the circle weights on \(T\) are \(2,0,-2\), with zero repeated. A highest weight \(\lambda\) in orthogonal coordinates has extreme weights \(\pm2\lambda_1\) before a common shift from the commuting factors. Fitting into \(\{1,-1\}\) forces \(\lambda_1\le1/2\), leaving only zero and the spin weight. Spin uses both weights, so the multiplicity space has trivial circle and every rational spin copy is a Hodge copy of \(\Sigma\). The equivalence for weight one identifies these copies with abelian factors up to isogeny.

The adjoint occurs once in \(\Sigma\otimes\Sigma\), by the even exterior powers of \(T\) in the Clifford algebra. It lies in \(\operatorname{Sym}^2\Sigma\) since the Lie algebra preserves the alternating polarization. Thus both tensor factors must supply spin, and \(\Lambda^2 H^1\) needs two distinct copies. Realizing this adjoint inclusion algebraically would suffice by restricting the two factors to ample complete-intersection curves and transposing as in §3A.6.
