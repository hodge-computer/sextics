Add a single pure \(X\) monomial to [the three cyclic links](../cycle-three/why.md). For a complex scalar \(t\), with indices modulo three, put
\[
\begin{aligned}
 F_t&=\sum_i\left(X_i^6+Y_i^6+\tfrac12\cdot X_i^3\cdot X_{i+1}\cdot Y_i\cdot Y_{i+1}\right)+t\cdot(X_0\cdot X_1\cdot X_2)^2,\\
 A&=\sum_i X_i\cdot Y_i\cdot X_{i+1}^2\cdot X_{i+2}^2 .
\end{aligned}
\]
The target uses \(t=1\). At \(t=0\), [§13.2](../../docs/13-hodge-families.md#132-sextic-fourfolds-with-a-paired-sign-and-an-order-three-symmetry) supports every odd numerator, including this one. The added term preserves the paired signs, the cyclic permutation \(\rho\) of the three pairs, and the surface presentation of [§14.2](../../docs/14-coefficient-families.md#paired-signs-and-a-surface-quotient). It removes exactly one factor of three from the diagonal group.

Smoothness follows by taking a coordinate of maximum modulus one. The pure derivative has modulus six and the remaining terms contribute at most four. In a Jacobian expression of degree six for \(A\), each coefficient of \(Y_j\cdot F_{X_i}\) would vanish by looking at \(X_i^5\cdot Y_j\). The remaining odd generators \(X_j\cdot F_{Y_i}\) contain no monomial of \(A\). Thus the target has nonzero primitive residue.

Use \(P,\tau,h\) of §14.2, where \(h\) has weights \((2,1,0,3,2,1)\) modulo six. The residue is fixed by \(P,\tau,\rho\). Its character on \(h\) is \(\zeta_6^{7+9}=\zeta_6^4\), including the volume factor. Hence the paired-sign theorem of [§11.9](../../docs/11-weighted-threefolds.md#119-paired-signs) and the invariant-sector theorem of §14.2 both miss it. At \(t=0\) each monomial is served by one of the three diagonal order-three actions of §13.2. Their common weight on the added monomial is \(2\) modulo three.

The chosen complex character has Hodge dimensions \((6,26,6)\). Indeed the \(P,\tau\)-fixed part nontrivial on \(h^2\) has dimensions \((36,156,36)\) by §13.2. At Fermat each of the two nontrivial weights occurs equally often by interchanging the blocks and reversing the cyclic order. Each orbit of reduced monomials of these weights under \(\rho\) has length three, since a fixed monomial has constant exponents on each block and hence trivial \(h^2\)-weight. Taking cyclic sums gives the claimed count, constant by equivariant deformation.

At \(t=1\) any divisor supporting the residue of \(A\) must carry **all twelve directions of type \((3,1)\)** in this pair of characters. Thus the sum of \(h^{2,0}\) over its resolved components must be at least twelve, even if the divisor exists only on this member.

Apply [§8.1](../../docs/08-arithmetic-support.md#81-divided-frobenius-and-support-on-a-fixed-fourfold) to \(f=2F_1\) at eleven. The rational projector takes \(P,\tau,\rho\) invariants and removes the \(h^2\) invariants, since \(h^2+h^4\) is Galois invariant and the cycle preserves the subgroup projectively. The numerator weights on \(h\) are one and five. In each use cyclic sums of monomials of degree six even in each pair. Eliminate the unique orbit with an exponent five by the cyclic sum of \(Y_i\cdot f_{X_i}\) or \(X_i\cdot f_{Y_i}\), respectively. The two maps of \(C_{11}\) exchanging the resulting six-dimensional spaces have rank six, and the columns \(C_{11}^{2j}(A)\) for \(0\le j<6\) have rank six in the first. Their images therefore fill the second.

To check good reduction, write \(D_i=\tfrac12\cdot X_i^3\cdot X_{i+1}\cdot Y_i\cdot Y_{i+1}\) and \(N=(X_0\cdot X_1\cdot X_2)^2\). At a singular point,
\[
6X_i^6=-3D_i-D_{i-1}-2N,\qquad 6Y_i^6=-D_i-D_{i-1}.
\]
If \(N=0\), at most one link survives. All zero forces the origin and one nonzero link forces \(64\cdot1728=1\), impossible modulo eleven. Otherwise scale to \(N=1\) and denote the right sides by \(a_i,b_i\). Substitution gives
\[
\prod_i a_i=216,\qquad
12^6\cdot D_i^6=a_i^3\cdot a_{i+1}\cdot b_i\cdot b_{i+1},\qquad
(48\cdot D_0\cdot D_1\cdot D_2)^3=\prod_i b_i .
\]
The Gröbner basis in \(D_0,D_1,D_2\) modulo eleven is \(\{1\}\).

The role of the added coefficient can also be seen on the surface fibers. Use \(u_i=X_i^2,\ Y_i=v\cdot c_i\cdot X_i,\ c_0=1,\ b=v^2\). Over \(\mathbb C(c_1,c_2)\) the surface equation on \(\mathbb P^2_u\times\mathbb P^1_{(b:r)}\) becomes
\[
\begin{aligned}
 H_t&=\sum_i (r^3+c_i^6\cdot b^3)\cdot u_i^3\\
 &\quad+\tfrac12\cdot b\cdot r^2\cdot\sum_i c_i\cdot c_{i+1}\cdot u_i^2\cdot u_{i+1}
 +t\cdot r^3\cdot M,\\
 M&=u_0\cdot u_1\cdot u_2.
\end{aligned}
\]
Write \(\Omega\) for the product of the two projective volume forms. One of the two holomorphic two-forms of [§14.4](../../docs/14-coefficient-families.md#the-transcendental-part-of-the-surface-fibers) is represented by \(b\cdot\Omega/H_t\). The target gives, up to a nonzero constant and the passive differentials,
\[
 (1+c_1+c_2)\cdot\frac{b\cdot r^3\cdot M\cdot\Omega}{H_t^2}
 =-(1+c_1+c_2)\cdot\partial_t\frac{b\cdot\Omega}{H_t}.
\]
Indeed on \(r=1\) the affine volume change contributes \(v^2/8\), the numerator becomes \(v\cdot(1+c_1+c_2)\cdot M\), and \(v^3\cdot dv=b\cdot db/2\). The two nontrivial characters of the surface quotient each contain a holomorphic form. This numerator measures variation of one of them in precisely the added coefficient.

The derivative has nonzero \((1,1)\) component on the general surface at \(t=1\). Here is a small rank check. Set \(H=H_1\). In bidegree \((3,4)\) span the columns
\[
 u_j\cdot l\cdot H_{u_i}\quad(l=b,r),\qquad
 q\cdot H_b,\ q\cdot H_r\quad(q=b^2,b\cdot r,r^2).
\]
At \((c_1,c_2)=(2,3)\) modulo eleven their rank is \(22\), rising to \(23\) on appending \(b\cdot r^3\cdot M\). Smoothness at the same specialization can be checked by setting one \(u_i\) and one of \(b,r\) equal to one in the five partials. Each of the six ideals has Gröbner basis \(\{1\}\). The rank before adjoining the column is at most \(22\) in any characteristic zero fiber by the two Euler relations multiplied by \(b,r\).

To see why this tests variation, let \(S=V(H)\) in the product \(W\). The normal sequence twisted by \(K_S=\mathcal O_S(0,1)\) sends \(b\cdot r^3\cdot M\) to the contracted Kodaira–Spencer class in \(H^1(S,\Omega_S^1)\). Its kernel consists of derivatives by restricted ambient fields. These lift to \(W\) since \(H^1(W,T_W(-3,-2))=0\) by Künneth and the Euler sequence. The displayed columns span all those derivatives and include \(b\cdot H,r\cdot H\). The rank increase proves the assertion. This calculation concerns the surface before taking cohomology in the two passive variables.

A change of coordinates cannot restore the lost order-three action. The full projective linear symmetry group is \(\langle P,h,\rho\rangle\) of order \(72\). Indeed the only directions \(w\) for which \(D_w^2 F_1\) is a nonzero fourth power up to scale are the three \(Y\)-axes. If \(w\) has a \(Y_i\)-component, the \(Y_i^4\) coefficient is nonzero and there are no terms \(Y_i^3\cdot Z\) for \(Z\ne Y_i\). Comparing the other pure fourth powers forces all other components of \(w\) to vanish. For \(w\) in the \(X\) block, the coefficients of \(X_i\cdot X_{i+1}\cdot Y_i\cdot Y_{i+1}\) force all its components to vanish, since a fourth power with no \(Y_i^4\) is independent of \(Y\).

Consequently a symmetry permutes both the \(Y\)-axes and their dual lines. The mixed coefficients \(X_i^3\cdot X_{i+1}\) then force the same cyclic permutation on the two blocks. After normalizing the diagonal multipliers to sixth roots and fixing the \(X_2\) multiplier to one, the remaining conditions on their weights are
\[
 3x_i+x_{i+1}+y_i+y_{i+1}=0,\qquad 2\sum_i x_i=0\pmod 6.
\]
They give \(24\) solutions, precisely \(\langle P,h\rangle\). Every order-three element has eigenvalue multiplicities \((2,2,2)\), excluding both order-three pencil types of Chapter 13 and the [three-deck pencil](../../docs/11-weighted-threefolds.md#1113-a-degree-twelve-pencil-for-three-cubic-decks), whose product kernel contains a rotation with multiplicities \((4,1,1)\). There are no reflections or elements of order eight. The only signs of type \(2+4\) are the paired signs. Their common centralizer in the group is diagonal, so changing the paired coordinates cannot give a different order-three subgroup for §14.2.

Finally [Chapter 12](../../docs/12-quadratic-nets.md) cannot apply in either orientation of any \(3+3\) sign. For \(\tau\) the required \(Y\)-quadrics span the three cross terms with common zeros, while the three \(X\)-quartics \(X_i^3\cdot X_{i+1}\) give a rational plane map of degree seven, the determinant on the projective torus. Such a map cannot factor through a finite quadratic net of degree four. For the other signs it suffices by cyclic symmetry to exchange \(X_0,Y_0\). The required quadrics in the new negative block are \(Y_1\cdot Y_2,X_0\cdot Y_2,X_0^2\), again with common zeros. In the other block the quartics \(X_1^3\cdot X_2,X_2^3\cdot Y_0,X_1^2\cdot X_2^2\) define a birational map, again excluding that factorization.
