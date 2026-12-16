# The Klein sextic via a moving matrix and two prime classes

One relation in a family of four-variable rational functions is enough to prove the certificate. A matrix whose square is a scalar gives the relation. At a Fermat polynomial, the action of two classes of primes spreads it to all 144 coordinates of a reduced monomial basis. We can then specialize to a singular octic and pull a rational vector field back to the six original variables.

The result is `Submission.certificate` in [`KleinCertificate.lean`](KleinCertificate.lean). Here is the argument, including how the rational functions produce a polynomial certificate.

## The target and the reduction

Write \(z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). The sextic \(F\) is exactly the polynomial of [`instance.rec`](../../../../data/klein-conjugate-invariant/instance.rec). Put \(Q=\sum_{i=0}^2 X_iY_i\). The source is \(A=Q^3\) and the pole parameter is \(q=1\). For a vector \(N\) write \(N(f)=\sum_i N_i\partial_i f\). The required identity over \(\mathbb C\) is

\[
 A D^2-DN(F)+F\bigl(D\operatorname{div}N-N(D)\bigr)=F^2B.
\]

Here \(D\) must be nonzero, homogeneous and coprime to \(F\), and the six entries of \(N\) must be homogeneous of degree \(\deg D+1\). It suffices to find a rational vector field \(b\), regular at the prime \((F)\), such that

\[
 b(F)=A,\qquad \operatorname{div} b\in F\mathcal O_{(F)}.
\]

We justify the normalization and clearing at the end. This gives an existence proof with no search through polynomials of a proposed denominator degree.

The main ingredient is the following four-variable result, `KleinOctic.first` in [`KleinOctic.lean`](KleinOctic.lean). Over any characteristic-zero field \(k\), let even and odd refer to the substitution
\(\beta(x,y,u,v)=(x,y,-u,-v)\). For every nonzero even octic \(H\) and every odd octic \(G\), there are rational functions \(w_i\in k(x,y,u,v)\) with

\[
 \mathcal D_H(w):=\sum_{i=0}^3\left(\partial_i w_i-
                 \frac{\partial_i H}{2H}w_i\right)=-\frac{G}{H}.
\]

In particular the octic may have singularities. We first describe how it arises here.

## The chart and the volume factor

Choose a root \(h\) of \(h^3+h^2-2h-1=0\). One exists between 1 and 2. Use the symmetric matrices \(R,S,M\) below, writing \([a,b,c,d,e,f]\) for the upper triangle in row order.

\[
\begin{aligned}
R={}&[h^2+3h+4,\ 2h^2-h-6,\ 2-3h^2-2h,\\
    &\quad 9-3h^2-2h,\ h^2+3h-3,\ 2h^2-h+1],\\
S={}&[5h^2+h-8,\ 3h^2+2h-2,\ 3-h^2-3h,\\
    &\quad 3-h^2+4h,\ 6-2h^2+h,\ 5-4h^2-5h],\\
M={}&[h^2-h-2,\ h-2,\ h^2-4,\ h^2+2h-1,\ -h^2-h-1,\ 3-2h^2-h].
\end{aligned}
\]

Let \(a=X^{\mathsf T}RX,\ b_0=Y^{\mathsf T}RY,\ c=X^{\mathsf T}RY\), and \(U=X^{\mathsf T}SX,\ V=Y^{\mathsf T}SY\). Put \(L=b_0-a,\ \lambda=(U-V)/L\). Our coordinates are \(s=F,\lambda\) and

\[
 p=(x,y,u,v)=\frac1{14}\bigl(-2(a+b_0),\ U+V,\ 4c,\ 14Q-c\bigr).
\]

Thus \(Q=T=v+u/4\). Write \(J\) for the Jacobian matrix of the six new coordinates with respect to \(z\), and \(j=\det J\). The key identity is

\[
 j^2=d\bigl((256s-P)^2+E\bigr)
\]

for even forms \(d,P,E\) of degrees \(2,3,6\) in \(p\) over \(k=\mathbb C(\lambda)\). In detail, put \(r=x^2-u^2\), and use

\[
\begin{aligned}
d&=v^2-y^2/2+\lambda^2r/8, \qquad \kappa=7(3\lambda+5),\\
a_2&=20yu+(5x-2y)v,\qquad c_1=20\lambda u-(19\lambda+5)v,\\
b_2&=20\lambda(xy+8uv)+(20+68\lambda)y^2-320(1+\lambda)v^2
      -\kappa\lambda^2 r,\\
E&=7\bigl(rb_2^2+256d(\kappa rv c_1-a_2^2)\bigr),\\
P&=8x^3-200x^2y+540xy^2+520y^3-26xu^2+320xuv-1600xv^2\\
 &\quad+180yu^2-320yuv-640yv^2+r\lambda(60x+220y-\lambda(225x+90y)).
\end{aligned}
\]

### Checking the identity

Let \(m=Y^{\mathsf T}MX\) and let \(\omega\) be the derivative of \(F\) in direction \((MX,-MY)\). One computes \(ab_0=c^2\), so \(14^2r=4L^2\). The intermediate map to \((F,a,b_0,U,V,14Q)\) has determinant \(-4\cdot14^3 c m\omega\). Indeed the six signed minors complementary to the first row are the entries of \(-4\cdot14^3 c m(MX,-MY)\). Differentiating \(ab_0=c^2\) gives the change from these coordinates to \((s,\lambda,p)\) with determinant \(-8/(14^4 c)\). It follows that \(j=16m\omega/7\).

The two remaining identities are

\[
 m^2=28d,\qquad 7\bigl((256F-P)^2+E\bigr)=1024\omega^2.
\]

These are polynomial checks of degrees four and twelve after using \(14^2 r=4L^2\). The matrix entries and the sextic are in [`KleinAngular.lean`](KleinAngular.lean). [`KleinMinor.lean`](KleinMinor.lean) proves the six degree-five minor identities. [`KleinEnergy.lean`](KleinEnergy.lean) checks the degree-twelve relation. The kernel reduces coefficients modulo the cubic and uses homogeneity to set \(Y_2=1\). In degree twelve, interpolation at thirteen integers in one variable and positional encoding in the other four suffice. The [`PolynomialEncoding`](../../../../formal/lean/HodgeComputer/Constructions/PolynomialEncoding/README.md) machinery checks the degree and coefficient bounds that make this exact. [`KleinDiscriminant.lean`](KleinDiscriminant.lean) and [`KleinMatch.lean`](KleinMatch.lean) combine the formulas.

### Primality and regularity

On the plane \(X_0=1,\ Y=0\), with \(X_1=t,\ X_2=v_0\), the sextic becomes
\(t^5-5v_0^2t^2+v_0^5t+v_0\). This is Eisenstein in \(t\) at \(v_0\). The further substitution \(t=v_0\) preserves total degree six. Since degrees add on nonzero products and this substitution cannot increase degree, neither factor of a hypothetical factorization can lose degree on the line. A factor becoming a unit on the plane is therefore constant already. This proves primality in [`KleinPlane.lean`](KleinPlane.lean).

At \((0,0,1,0,0,2)\) the sextic vanishes, \(\partial_{X_1}F=1\), and

\[
 L=3(2h^2-h+1),\quad c=2(2h^2-h+1),\quad
 m=2(3-2h^2-h),\quad \omega=63(h^2+h+1).
\]

Bézout identities with the cubic show that none of these four values is zero. Hence the chart and \(j^{-1}\) are regular at \((F)\). The point calculation also supplies the normal derivative needed for homogenization. See [`KleinPoint.lean`](KleinPoint.lean) and [`KleinOpen.lean`](KleinOpen.lean).

The inverse Jacobian gives derivations in the new coordinates. They preserve the local ring since the ordinary partials preserve it and all entries of \(J^{-1}\) are regular. Each direction other than \(s\) kills \(F\), hence preserves the ideal generated by \(F\). A polynomial in the five base coordinates that vanishes modulo \(F\) therefore has all its partials vanishing modulo \(F\). Induction on degree forces it to be constant, and a nonzero constant is a unit. [`KleinTower.lean`](KleinTower.lean) applies this argument first to \(\lambda\), then to the four entries of \(p\) over \(k\). Thus the whole field \(k(p)\) embeds in the local ring. The spatial derivatives agree with the usual ones on this field, and the normal derivative kills it.

In particular \(H=d(P^2+E)\) is nonzero, since its image modulo \(F\) is \(j^2\). It is even of degree eight, while \(G=256dT^3P\) is odd of degree eight. These are the two inputs in [`KleinBranch.lean`](KleinBranch.lean).

## A relation from a moving presentation

Return to four variables \(\mathbf x=(x,y,u,v)\), with the involution \(\beta\) above. Use independent parameters \(t_e\) for the 85 even monomials of degree eight. Our generic octic and gradient ideal are

\[
 f=\frac18\sum_i x_i^8+\sum_e t_e\mathbf x^e,\qquad
 I=(\partial_0 f,\ldots,\partial_3 f).
\]

At the Fermat point \(t=0\) the generators of \(I\) are \(x_i^7\). In each degree, replace the powers \(x_i^{7m_i}\) in a monomial by \((\partial_i f)^{m_i}\), leaving exponents below seven alone. The resulting linear map specializes to the identity. Hence it gives a basis over the generic field, intertwining multiplication by the seventh powers with multiplication by the corresponding partials. In particular these partials form a regular sequence, and the quotient by \(I\) has basis the monomials with all exponents below seven. See [`KleinNormal.lean`](KleinNormal.lean) and [`KleinRegular.lean`](KleinRegular.lean).

### Keeping one free direction

Write \(S_m^\pm\) for the two parity spaces of forms of degree \(m\). Consider

\[
 Y=(a,b,c,h,k)^{\mathsf T}\in
 S_4^-\times S_4^+\times S_4^+\times S_2^+\times S_6^+,\qquad
 f=-a^2+bc+hk .
\]

Here \(h,k\) denote forms local to this construction. Take the 104 coefficients of \(Y\) algebraically independent over the rationals, with function field \(L\). The differential \(Z\mapsto gZ\), where \(g=(-2a,c,b,k,h)\), surjects onto the 85-dimensional space of even octics. For this it suffices to specialize to

\[
 (y^3v,\ u^4,\ y^4+v^4,\ x^2,\ u^2v^4+y^2uv^3+xyu^3v).
\]

Modulo \((a,b,c,h)\) one has \(v^5=0\) and \(y^4=-v^4\). A reduced term with \(y^3\) has no \(v\) and degree at most seven. The remaining even monomials of degree eight are \(xyu^2v^4,y^2u^2v^4,y^2u^3v^3,xyu^3v^3\). They are the reductions of \(k\) times \(xy,y^2,u^2,v^2\) in order. This gives the rank in [`KleinSample.lean`](KleinSample.lean).

The kernel has dimension 19. The skew relations among the entries of \(g\) span at most 18 dimensions in this grading. The pairs \((b,c),(k,h)\) take constants and \((a,h),(b,h),(c,h)\) take respectively 4, 6 and 6 quadratic coefficients. Choose 18 coordinate projections independent on the kernel so that their common kernel there is a line outside the skew relations. Indeed one can select 19 coordinate projections giving a basis of the dual kernel and omit one whose dual vector is outside the skew span.

The 85 coefficients of \(f\) and the 18 selected coefficients of \(Y\) have independent differentials. They are algebraically independent in characteristic zero, by differentiating a polynomial relation of least degree. Take their rational function field as \(K\), identifying the first 85 with the Fermat coefficients plus the \(t_e\). The 18 extra independent parameters stay fixed in the octic. A velocity in the remaining line gives a \(K\)-derivation \(\partial\) of \(L\), with \(\operatorname{trdeg}_K L=1\). See [`KleinSlice.lean`](KleinSlice.lean) and [`KleinFamily.lean`](KleinFamily.lean).

Now form the odd degree-sixteen determinant

\[
 R=\det(\partial_0Y,\ldots,\partial_3Y,\partial Y).
\]

It is nonzero modulo \(I\). Indeed, let \(d\) be contraction by \(g\) on the exterior algebra on five generators. The vector \(\partial Y\) is a cycle and the boundaries in its grading are the skew relations just counted. At each step set \(A_i=\partial_iY\), so \(dA_i=\partial_i f\). Work modulo the preceding partials. If wedging a cycle \(Z\) with \(A_i\) gives \(dB+(\partial_i f)C\), applying \(d\) yields \((\partial_i f)Z=(\partial_i f)dC\). Regularity permits cancellation. Thus the new cycle modulo \(\partial_i f\) is still a nonboundary. Four steps give the assertion in top exterior degree. This is [`KleinKoszul.lean`](KleinKoszul.lean).

### Why the relation survives descent

For a column \(Y\) put

\[
 B(Y)=\begin{pmatrix}
 a&0&b&h\\0&a&-k&c\\-c&h&-a&0\\-k&-b&0&-a
 \end{pmatrix}.
\]

Direct expansion gives \(B^2=-fI_4\) and
\(\operatorname{tr}(B(Y_1)\cdots B(Y_5))=\det(Y_1,\ldots,Y_5)\).
In particular \(R=\operatorname{tr}(B_{x_0}\cdots B_{x_3}\partial B)\). See [`KleinMatrix.lean`](KleinMatrix.lean).

No nonzero coordinate of this trace modulo the gradient ideal, in a basis defined over \(K\), can equal \(\partial g_0\) with \(g_0\in L\). Here are the details of the obstruction proved in [`KleinNonexact.lean`](KleinNonexact.lean).

* Modulo the gradient ideal each differentiated factor anticommutes with \(B\), by differentiation of the square. Adding a commutator with \(B\) to one factor leaves the trace unchanged, since the other four together commute with \(B\). This proves invariance under change of basis. The trace also adds on block upper triangular matrices.
* Suppose the coordinate equals \(\partial g_0\ne0\). Then \(g_0\) is transcendental and \(L/K(g_0)\) has finite degree \(r\). Replace the last derivation by \(\delta=(g_0/\partial g_0)\partial\) and restrict scalars to \(K(g_0)\). The coordinate becomes \(r g_0\) by the field trace. Differentiating the chosen basis contributes just a commutator. Write \(w=1/g_0\), so \(\delta=-w\,d/dw\).
* Set \(A_0=K[w,\mathbf x]_{(w,\mathbf x)}\), \(A_1=K(w)[\mathbf x]_{(\mathbf x)}\), and \(E_0=A_0[z]/(z^2+f)\). For the restricted matrix \(M\) of size \(n\), take \(N_0=A_0^n+M A_0^n\) in \(A_1^n\), with \(z\) acting by \(M\). Take five successive finite free covers over \(E_0\) and let \(N_{i+1}\) be the kernel of the cover of \(N_i\). Over \(A_1\) the sequences split as module sequences, starting with the free module \(A_1^n\). The action on each covering module has zero trace invariant because its companion matrix is independent of \(w\). Hence passing to a kernel negates the invariant.
* Each kernel gains a regular parameter from \(w,x_0,x_1,x_2,x_3\). Indeed the first embeds into a free \(A_0\)-module. Reduce the subsequent exact sequences modulo the first parameter and repeat. Thus \(N_5\) is free over \(A_0\), by lifting a basis through the regular parameters using Nakayama's lemma. Its matrix entries and their derivatives are regular. This is the lattice argument of [`KleinLattice.lean`](KleinLattice.lean).
* Consequently the original trace class comes from \(A_0/I\). The spatial variables are nilpotent modulo \(I\), so its coordinates are regular at \(w=0\). The proposed coordinate \(r/w\) has a pole there, a contradiction.

Choose a \(K\)-linear functional \(\ell\) on \(L\) which kills \(\partial L\) and retains one nonzero coordinate of \(R\) modulo \(I\). Then \(P_0=\ell(R)\) is outside \(I\). See [`KleinSeparation.lean`](KleinSeparation.lean).

### Turning the determinant into a divergence

Work in \(L\otimes_K K(\mathbf x)\), so that \(\ell\) extends by \(K(\mathbf x)\)-linearity. There are \(U_0,V_0\) with \(U_0h+V_0b=1\). Indeed \(h,b\) are coprime by genericity. A prime containing both in \(L[\mathbf x]\) would give a fraction field of transcendence degree at most two over \(L\), hence at most three over \(K\). Such a prime meets the nonzero polynomials in \(K[\mathbf x]\).

The deformation
\[
 Y_s=(sa,b,c+(s^2-1)a^2V_0,h,k+(s^2-1)a^2U_0)^{\mathsf T}
\]
keeps \(f\) fixed. Write \(D=(\partial_0,\ldots,\partial_3,\partial)\). In the determinant \(R_s=\det(D_jY_s)_j\), replace column \(j\) by \(\partial_sY_s\) to obtain \(C_j\). Alternation cancels the mixed derivatives. The adjugate identity paired with the differential of the quadratic form gives the second equality below.

\[
 \partial_s R_s=\sum_{j=0}^4 D_j C_j,\qquad
 \sum_{j=0}^3 C_j\partial_j f=0 .
\]

At zero the first row of the determinant vanishes, and at one the determinant is \(R\). Integrate the polynomials in \(s\) from zero to one and apply \(\ell\). The fifth term disappears. The first four integrated cofactors give a vector \(T_0\) with \(\operatorname{div}T_0=P_0\) and \(T_0(f)=0\). Thus

\[
 \mathcal D_f(T_0/f^2)=P_0/f^2,\qquad P_0\notin I.
\]

This completes the first relation in [`KleinSeed.lean`](KleinSeed.lean).

## How one relation gives every odd numerator

For an odd form \(P\) of degree \(8j\), take the class

\[
 [P,j]=(1/2)_j P/f^j\pmod{\operatorname{im}\mathcal D_f}
\]

using the rising factorial. The product rule gives

\[
 [B\partial_i f,j+1]=[\partial_i B,j],\qquad
 \nabla_e[P,j]=[\partial_{t_e}P,j]-[\mathbf x^eP,j+1].
\]

The first formula lowers the pole order. The second represents the operator \(\partial_{t_e}-\mathbf x^e/(2f)\), which commutes with every twisted spatial derivative and hence preserves relations. Differentiation in any of the 18 extra parameters has zero shift term. See [`KleinTwist.lean`](KleinTwist.lean).

Reduction by the basis above and the first formula expresses all classes in the 144 positions

\[
 I_j=\{a\in\{0,\ldots,6\}^4:\ |a|=8j,\ a_2+a_3\text{ odd}\},\qquad j=1,2 .
\]

There are 72 positions in the lower level, and complementation in six gives the upper level. Zero and degree 24 give no odd positions. The relation from \(P_0\) still has a nonzero upper part, since only terms in \(I\) lower the pole order.

Let \(W\) be the rational space of values at the parameter origin of polynomial vectors giving relations over \(K\). The minors used in all reductions are nonzero at zero, so one can clear their denominators with a polynomial of value one. Thus one may apply an arbitrary list of connection derivatives to a polynomial relation, evaluate its coefficients at zero, then reduce the shifted exponents at Fermat to get a vector of \(W\). To see that \(W\ne0\), clear the denominators of our nonzero relation and choose a shortest list of coefficient derivatives giving a nonzero value. Every term using an exponent shift differentiates the coefficients fewer times, so only this nonzero value remains. See [`KleinJets.lean`](KleinJets.lean) and [`KleinValue.lean`](KleinValue.lean).

### The two directions of an edge

Order positions by \(\sum_i 7^i a_i\). A pivot is the first nonzero position of a vector of \(W\). If \(b\) is missing, there is a rational functional vanishing on \(W\) with last nonzero entry at \(b\). Indeed the \(b\)-coordinate on \(W\) then factors through earlier coordinates. Extend that linear map and subtract it from the \(b\)-coordinate. See [`KleinPivots.lean`](KleinPivots.lean).

Suppose \(a\) is a pivot and \(b=a+e\) is a position. Lift the vector starting at \(a\) to a polynomial relation, apply \(\nabla_e\) exactly \(p\) times and evaluate as above. Pair with the functional for a missing \(b\). The result must be zero. Choose a prime \(p\equiv1\pmod 8\) above eight and above the coefficient degrees, avoiding all fixed denominators and the nonzero pivot and functional entries. Work modulo \(p\) in this scalar identity.

Differentiating coefficients commutes with shifting exponents. By the binomial theorem only the pure derivative and the pure shift survive modulo \(p\). The derivative vanishes by degree. The shift sends \(a\) to \(a+pe\) with sign minus before reduction. At the normalized Fermat point, exponent \(n\ge8\) drops by eight with factor \(n-7\). Remainder seven kills the term. In one coordinate, a multiple of \(p\) occurs among these factors exactly when

\[
 a_i+1+ph\equiv0\pmod 8\quad\text{for some }0\le h<e_i.
\]

Indeed the factors are the positive integers below \(a_i+pe_i+1\) congruent to it modulo eight. The endpoint \(h=e_i\) accounts for remainder seven. Thus for \(p\equiv1\) the shift survives precisely when \(a+e\) stays in the box, and it lands there with nonzero weight. For \(p\equiv7\) the identical test gives \(a-e\). This arithmetic is in [`KleinShifts.lean`](KleinShifts.lean). Arbitrarily large primes of the first class follow from the theorem on primes congruent to one. For the second, choose an odd \(n>2\) congruent to one at every small prime. Any prime dividing \(n^2-2\) is large and has two as a quadratic residue, so it is one or seven modulo eight. Their product with multiplicity is seven modulo eight. See [`KleinPrimes.lean`](KleinPrimes.lean).

For \(p\equiv1\), later positions either vanish or land after \(b\). The pairing has exactly one nonzero term, a contradiction. Hence \(b\) is a pivot. The second prime class proves the reverse implication. The comparability graph between the levels is connected. Every low position lies under a high one with all entries at least three, and \((1,2,2,3)\) lies under all such highs. Complementation gives every high position a low neighbor. Thus every position is a pivot and \(W\) is full.

Lift the standard basis to polynomial relations. Their determinant is one at zero, hence nonzero over \(K\). This makes every class vanish generically, as proved in [`KleinUniversal.lean`](KleinUniversal.lean).

### Specializing through a pole

For each numerator monomial clear one common denominator over the parameters and spatial variables. Take a line from the desired coefficients at \(s=0\) to any point where a nonzero coefficient of that denominator stays nonzero. Such a point exists over any characteristic-zero field. Write \(H_s\) for the octic on the line. The resulting rational solution may have a pole at zero.

Multiply by \(s^m\) so that every component is regular at zero. The right side is now \(s^m y\) with \(y\) regular, since \(H_0\ne0\). The operator \(T_s=\partial_s-(\partial_s H_s)/(2H_s)\) commutes with the spatial twisted derivatives and preserves regularity. For \(m>0\),

\[
 T_s(s^m y)=s^{m-1}(m y+s T_s y).
\]

Apply it \(m\) times and evaluate at zero. Dividing by \(m!\) recovers the desired right side. Linearity in the numerator proves the four-variable result for every nonzero even octic. See [`KleinRemoval.lean`](KleinRemoval.lean) and [`KleinOctic.lean`](KleinOctic.lean).

## Returning to the sextic

Use the embedded solution for \(H,G\) from the chart. In coordinates \(\mathcal U=(s,\lambda,p)\) put \(V_0=(T^3,0,w)\), and set \(b=J^{-1}V_0\). Then \(b(F)=A\). The squared Jacobian satisfies

\[
 j^2=H+Fr_0,\qquad Ar_0+2G=Fs_0,\qquad
 r_0=d(65536F-512P),\quad s_0=65536dT^3 .
\]

The Piola formula gives \(2j^2\operatorname{div}_z b=2j^2\operatorname{div}_{\mathcal U}V_0-V_0(j^2)\). Substitute the last identities and \(2H\operatorname{div}w-w(H)=-2G\) to obtain

\[
 2j^2\operatorname{div}_z b
   =F\bigl(2r_0\operatorname{div}_{\mathcal U}V_0-V_0(r_0)-s_0\bigr).
\]

Every entry is regular at \((F)\), and \(j\) is a unit there. Hence \(\operatorname{div} b=F\rho\) with \(\rho\) regular. In [`KleinLegal.lean`](KleinLegal.lean) clear \(b,\rho\) with a common denominator \(D\) outside \((F)\), writing \(N=Db\) and \(C=D\rho\). This gives

\[
 N(F)=AD,\qquad D\operatorname{div}N-N(D)=FDC .
\]

In particular the cleared defect is \(F^2 DC\). The denominator is coprime to the prime \(F\). The normalization theorem in [`HomogeneousCertificate.lean`](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/HomogeneousCertificate.lean) uses the partial \(\partial_{X_1}F\) to arrange a legal lowest homogeneous part of the denominator and extract homogeneous data. The resulting denominator has some degree \(m\), the numerators have degree \(m+1\), and the quotient in the certificate has degree \(2m-6\) if nonzero. This supplies every condition of [`Verify.lean`](../../../../formal/lean/HodgeComputer/Verify.lean). The proof establishes existence over the complex numbers without selecting a particular polynomial tuple.

## Credits

The [motivation](../../../../data/klein-conjugate-invariant/why.md) describes the invariant pencil. The strategy of generating a relation and propagating it arithmetically builds on [cycle-q2](../../../../data/cycle-q2/solution.md) by `fqlx` and [four-plus-two-residual](../../../../data/four-plus-two-residual/solution.md) by `benediamond`. The Klein computations and the work of `kejace` in the instance discussion motivated the moving presentation. The proof uses the shared [`ResidueCalculus`](../../../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) library for the change of variables and normalization. Prepared with OpenAI Codex, with Lean Beam used for prototyping.
