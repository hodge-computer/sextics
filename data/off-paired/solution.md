# A certificate from a Weierstrass pencil and a moving quadratic presentation

The theorem `Submission.certificate` in [`Solution.lean`](Solution.lean) proves `HodgeComputer.HasCertificate` for the fixed [`off-paired` input](instance.rec), at pole order one. It proves existence without enumerating denominators or producing a displayed witness.

The starting point is the [Weierstrass pencil in Chapter 3D, section 9](../../docs/03d-hodge-loci.md#3d9-weierstrass-pencils-moving-curves-and-singular-pencil-specialization). We follow unordered pairs of roots to a plane cubic, then use a rational covariant to reach a Weierstrass equation. The main algebraic step proves a rational divergence identity for **every** nonzero even equation of the relevant bidegree. It uses a moving quadratic presentation to get one relation, then propagates that relation by differentiating in the coefficients. Specialization works even if the target pencil is everywhere singular.

## What has to vanish

Write \((x,r,z,u,y,v)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). The input is
\[
\begin{aligned}
 F&=x^6+r^6+z^6+u^6+y^6+v^6+
 \tfrac12 x^3ruy+\tfrac12 r^3zyv+\tfrac13 x^2rzuv,\\
 A&=x^3u^3.
\end{aligned}
\]
Treat \(F\) as monic in \(x\) and specialize \((r,z,u,y,v)=(0,0,T+1,0,i)\), where \(i^2=-1\). The result \(x^6+(T+1)^6-1\) is Eisenstein at \(T\). Monicity preserves the degrees in any monic factorization, proving primality as in [`Input.lean`](Input.lean). In the residue field \(K=\operatorname{Frac}(\mathbb C[x,r,z,u,y,v]/(F))\), write \(f=F_r\). Both \(f\) and \(h=rF_r-uF_u\) are nonzero, as is \(r\), by evaluation at \((i,1,0,0,0,0)\).

For the five coordinates \(y,x,v,z,u\), take the commuting derivatives
\[
 D_w=\partial_w-(F_w/f)\partial_r .
\]
Call a density exact if it is a sum \(\sum_w D_w V_w\) in the indicated field. Our goal in this chart is exactness of
\[
 -\frac{A F_{rr}}{f^3}.
\]
The last section explains how this gives polynomial data. Two rules from [`Charts.lean`](Charts.lean) will be used repeatedly.

* When one coordinate \(x_j\) is replaced by \(z\), with \(J=D_jz\ne0\), the new derivatives are \(E_i=D_i+(\delta_{ij}-D_i z)D_j/J\). They commute. Indeed their commutator is a multiple of \(D_j\) and kills \(z\). The identity \(J E_i b=D_i(Jb)+D_j((\delta_{ij}-D_i z)b)\) pulls back an exact density with its Jacobian.
* In a finite extension the derivatives extend uniquely and still commute. Normalized trace commutes with the extensions, so an exact density from the base descends by tracing the vector components. All fields here have characteristic zero.

## From one sheet to a pair

Put \(L=r\partial_r-u\partial_u\), \(h=LF\), and \(e=L^2F\). Since \(LA=-3A\), switching the normal gives the identity
\[
 -\frac{AF_{rr}}{f^3}
 =\frac hf\frac{A(-3h-e)}{h^3}
   + D_u\!\left(\frac{Au}{hf}\right).
\]
In particular the second term is already exact. This calculation in [`Normal.lean`](Normal.lean) accounts for the variation of the volume as well as that of the numerator.

Keep \(y\) and set
\[
 a=x/y,\qquad p=ru/y^2,\qquad Q=zv/y^2,\qquad
 q=(z/v)^3,\qquad R=r^3/y^3 .
\]
Here \(q\) denotes a coordinate. The pole order stays equal to one. Write \(b=q+1/q,\ A_0=1+a^6,\ D=a^3/2,\ E=a^2/3\). Then
\[
 d=A_0+Dp+EpQ+bQ^3,\qquad
 P(Z)=Z^4+\tfrac12 QZ^3+dZ^2+p^6,\qquad P(R)=0.
\]
The Jacobian from \((y,x,v,z,u)\) to \((y,a,q,Q,p)\) is \(-6qh/(y^5 f)\). In fact \(D_u(ru)=h/f\), and the derivative of \(q\) in \(v\) at fixed \(Q\) is \(-6q/v\). On a root put
\[
 B(Z)=2Z^3+\tfrac12 QZ^2-2p^6/Z=P'(Z),\qquad
 S(Z)=\frac{Z^2(6Z^2+QZ+2p^6/Z^2)}{B(Z)^3}.
\]
The first term on the right of the normal identity above is the pullback of \(a^3p^3 S(R)/(yq)\) times \(1/18\). This follows from \(h=3y^6 B(R)/R\) and \(3h+e=9y^6 B'(R)\), with \(B'\) taken on the displayed rational expression. See [`Sextic.lean`](Sextic.lean).

In a splitting field every root is nonzero since \(p\ne0\). Let \(\partial\) denote differentiation in \(a\). We have \(d_a\ne0\) because \(\partial_Q d_a=2ap/3\ne0\). Differentiating \(P(Z)=0\) gives \(P'(Z)\partial Z=-d_a Z^2\), so all roots are simple. Consequently
\[
 \partial(1/Z)=d_a/B(Z),\qquad
 \partial(1/B(Z))=d_a S(Z).
\]
For two distinct roots \(R_1,R_2\) set \(t=R_1R_2/p^3,\ k=t+1/t,\ j=t-1/t\). Subtracting their equations divided by \(R_i^2\) and cancelling \(R_1-R_2\) gives \(p^3j(1/R_1+1/R_2)=-Q/2\). In particular \(j\ne0\). Substitution gives
\[
 j^2=k^2-4,\qquad H=\frac1{4j^2},\qquad
 C=d-kp^3+HQ^2=0 .
\]
Use primes for differentiation in \(k\) at fixed \(a,q,Q,p\), so \(j'=k/j\). Write \(n=C_k=-p^3+H'Q^2,\ T=k/j^3\). The relation \(n\partial k=-d_a\) proves both \(n\ne0\) and \(k\ne0\). Applying the two derivative formulas successively to the reciprocal sum gives
\[
 p^3\sum_{i=1}^2\frac1{B(R_i)}=-\frac{QT}{2n},\qquad
 p^3\sum_{i=1}^2 S(R_i)=\frac12\,\frac{QT'n-QTn'}{n^3}.
\]
Thus we need exactness of \(a^3/(yq)\) times the last fraction. For three distinct roots, the pairs \(12\) and \(13\) minus the pair \(23\) give twice the first density. Normalized trace returns it to the original field. These steps are [`Sheets.lean`](Sheets.lean), [`Pairs.lean`](Pairs.lean) and [`Incidence.lean`](Incidence.lean).

## From the plane cubic to a quartic

Use \(C_p,C_Q\) for partial derivatives with \(k\) held fixed. We have \(C_p=D+EQ-3kp^2\ne0\). Indeed \(nD_q k=-Q^3(1-1/q^2)\ne0\), so \(D_q C_p=-3p^2D_q k\ne0\). Over a finite extension choose \(m\) with
\[
 km^3=b,\qquad W=C_Q+m C_p\ne0 .
\]
There are three distinct choices of cube root since \(b\ne0\), and at most one is excluded. Put
\[
\begin{aligned}
 U&=p-mQ, & F_0&=A_0+DU-kU^3,\\
 g&=mD+EU-3kmU^2, & r_0&=mE-3km^2U+H.
\end{aligned}
\]
The cubic term in \(Q\) cancels. Thus \(F_0+gQ+r_0Q^2=0\), \(W=g+2r_0Q\) and \(W^2=\Phi(U)=g^2-4r_0F_0\). Replacing \(p\) by \(k\), then \(Q\) by \(U\), gives Jacobians \(-C_p/n\) and \(-W/C_p\).

The normal changes too. With \(z_0=QT/(nW)\) the needed correction is
\[
 \frac{QT'n-QTn'}{n^3}+D_Q z_0+D_p(m z_0)
 =\frac Wn\,T\frac{g}{W^3}.
\]
For a check, put \(L=D_Q+mD_p\) and \(\alpha=2H'Q-3mp^2\). Then \(Lk=-W/n,\ Ln=\alpha+n'Lk,\ LW=2r_0+\alpha Lk+(D_p m)W\). The last term uses \(km^3=b\) and cancels the derivative of the factor \(m\) in the divergence. Since \(D_p,D_Q\) kill \(a^3/(yq)\), we are reduced to exactness of
\[
 \frac{a^3 k}{yqj^3}\frac{g}{W^3}
 \quad\text{in the chart }(y,a,q,U,k).
\]
See [`Plane.lean`](Plane.lean), [`Completion.lean`](Completion.lean), [`Correction.lean`](Correction.lean) and [`Splitting.lean`](Splitting.lean).

## A rational map and its first variation

Write \(t_i\) for the coefficient of \(Z^i\) in \(\Phi(U+Z)\). In this section primes mean \(U\)-derivatives. Put \(J=j^2\) and
\[
\begin{aligned}
 I&=12t_4\Phi-3t_3t_1+t_2^2,\\
 K_0&=t_2^3+\tfrac{27}2(t_4t_1^2+t_3^2\Phi)
           -36t_4t_2\Phi-\tfrac92 t_3t_2t_1,\\
 \bar X&=3t_1^2/\Phi-8t_2,\\
 \ell(I,K_0;\xi)&=-432J^2 I\xi+3456J^3 K_0 .
\end{aligned}
\]
Expansion gives \(\bar X^3-48I\bar X+128K_0=3\Phi(\bar X')^2\). Also \(\bar X'\ne0\). Its numerator after multiplication by \(\Phi^2/3\) is \(4t_1t_2\Phi-t_1^3-8t_3\Phi^2\). As a polynomial in \(a,U\) over their common constants it has constant term \(-(12km^2)^3-512kH^3\). The \(q\)-derivative of this term is nonzero since \(km^3=b\) and \(k,H\) are now fixed. The coordinate derivatives prove algebraic independence over those constants, so polynomial evaluation is injective.

It follows that
\[
 \xi=3J\bar X,\qquad \eta=9j^3W\bar X',\qquad
 \eta^2=\xi^3+\ell(I,K_0;\xi),\qquad
 \frac{\xi'}{2\eta}=\frac1{6jW}.
\]
Vary \(g\) by adding a constant infinitesimal, with \(F_0,r_0\) fixed. Dots denote this variation, so \(\dot\Phi=2g,\ \dot W=g/W\). Differentiate the last two identities, keeping track of the motion of \(\xi\), to obtain
\[
 \frac{g}{W^3}+\partial_U\!\left(\frac{6j\dot\xi}{2\eta}\right)
 =\frac{\ell(\dot I,\dot K_0;\xi)}{2\eta^2 W}.
\]
The multiplier \(a^3 k/(yqj^3)\) is constant for \(\partial_U\). This is the use of `moving_weierstrass_jet` in [`Covariant.lean`](Covariant.lean), with the quartic identities and nonvanishing in [`Taylor.lean`](Taylor.lean) and [`Projection.lean`](Projection.lean).

## The pencil and the required exactness theorem

Choose the last coordinates by
\[
 s=\frac{q+i}{q-i},\quad
 \lambda=\frac{sk-2}{s^2-1},\quad X=y^4s^2\xi,\quad Y=y^6s^3\eta .
\]
The Jacobian to \((y,ya,s,X,\lambda)\) is \(-y^5s^3\xi'/(2q)\), using \(ds/dq=-(s^2-1)/(2q)\). All factors are nonzero since \(q\) is a coordinate and \(\xi'\ne0\). We obtain
\[
 \mathcal H=y^{12}s^6\big(\xi^3+\ell(I,K_0;\xi)\big)=Y^2,
 \qquad
 \mathcal G=y^{12}s^6\frac{a^3 k}{J}\ell(\dot I,\dot K_0;\xi).
\]
Multiplying \(\mathcal G/Y^3\) by this Jacobian and by \(-3\) gives the right hand side of the variation formula times \(a^3 k/(yqj^3)\).

Use five variables in the order \(x_0,x_1,s_1,X,s_0\). The two \(x\)'s have bidegree \((1,0)\), the two \(s\)'s have bidegree \((0,1)\), and \(X\) has bidegree \((4,4)\). Parity refers to simultaneous negation of \(x_1,s_1\). At \((y,ya,s,X,1)\), the two displayed expressions are values of forms of bidegree \((12,12)\), respectively even and odd. To see the cancellation, expand the invariants using \(km^3=b\) to get
\[
\begin{aligned}
 I&=216A_0Ebk+48DH^2k+E^4,\\
 K_0&=-5832A_0^2b^2k^2-540A_0E^3bk-864A_0H^3k^2\\
 &\quad +864D^3b^2k-864D^2EHbk+72DE^2H^2k+E^6,\\
 \dot I&=-24k(6Db+EH),\\
 \dot K_0&=36k(108A_0Hbk+18DE^2b-E^3H).
\end{aligned}
\]
Now \(sk=\lambda s^2+2-\lambda,\ b=4is/(s^2-1)\) and \(s^2J=(s^2-1)(\lambda^2s^2-(2-\lambda)^2)\). Thus \(sk,s^2J,s^2Jb,s^2Jbk\) are polynomials in \(s\) of degrees at most \(2,4,3,4\), with only the third odd. For example,
\[
 s^4J^2 I=216A_0E(s^2Jbk)(s^2J)+3Ds^3(sk)+E^4(s^2J)^2 .
\]
The other terms work the same way, with \(x_0,s_0\) filling out the two degrees. See [`BiForms.lean`](BiForms.lean), [`Invariants.lean`](Invariants.lean) and [`Substitution.lean`](Substitution.lean).

**Exactness theorem.** Over any field of characteristic zero, take any such even and odd forms with \(\mathcal H\ne0\). Write \(h,g_*\) for their restrictions at \(s_0=1\). There are four rational functions \(w_i\) in the remaining four variables satisfying
\[
 \sum_{i=0}^3 \nabla_i w_i=-\frac{g_*}{h},
 \qquad \nabla_i w=\partial_iw-\frac{\partial_i h}{2h}w.
\]
This is `OffPaired.Weierstrass.exactness` in [`Specialization.lean`](Specialization.lean). For our application use the field of constants for the first four chart derivatives, containing \(i,\lambda\). Their coordinate identities embed the rational function field, so denominators stay nonzero. By \(Y^2=h\), the components \(-w_i/Y\) and a zero fifth component have ordinary divergence \(\mathcal G/Y^3\). This is [`Absorb.lean`](Absorb.lean). It remains to prove the exactness theorem.

## One relation in the universal family

For the rest of the argument write \(R\) for the diagonal subring, spanned by the monomials whose two degrees agree. Call their common degree the weight. Take the universal even polynomial \(\mathcal H=\sum_j t_j M_j\) of weight twelve over \(K=\mathbb Q(t_j)\). There are \(85,41,13,1\) columns \(M_j\) with \(X\)-exponent \(0,1,2,3\), respectively. We allow the quadratic term in \(X\) and a variable leading coefficient. Write \(D_i\) for the five logarithmic derivatives, each variable times its partial derivative. Let \(\mathfrak j\) be the ideal generated by the first four \(D_i\mathcal H\).

We will construct an odd diagonal polynomial \(G\) of weight thirty outside \(\mathfrak j\) for which
\[
 \frac{G|_{s_0=1}}{v h^2}\ \text{is a sum of twisted derivatives},\qquad
 v=x_0x_1s_1X .
\]
The two properties serve different purposes. The divergence gives a relation between rational differential forms. Nonmembership will give a scalar test detecting the same combination of monomials.

### The logarithmic gradient

At a closed point of the ambient affine space where the four generators vanish, \(D_4\mathcal H\) and \(\mathcal H\) vanish by the two degree identities. Extend the derivative in \(t_j\) to the finite residue field of this point and differentiate \(\mathcal H=0\). Each term due to motion of a coordinate vanishes. Either the coordinate is zero and has zero derivative, or the corresponding partial of \(\mathcal H\) vanishes. Thus \(M_j\) vanishes there. This works over any coefficient field allowing independent variations of the \(t_j\).

It follows that the radical contains \(X\) and all four \(x_i s_j\). Projecting representations to degree difference zero gives membership in the diagonal ideal for sufficiently high powers. For some common \(d>0\) the ideal therefore contains the regular sequence
\[
 X^d,\quad (x_0s_0)^d,\quad (x_1s_1)^d,\quad
 (x_0s_1)^d+(x_1s_0)^d .
\]
For the last step, each diagonal monomial surviving the first three powers has at least one product with the last two summands that survives and cannot be cancelled by the other summand. This follows by comparing the four base exponents using equality of their two sums. See [`Diagonal.lean`](Diagonal.lean), [`Rectangle.lean`](Rectangle.lean) and [`LogGradient.lean`](LogGradient.lean).

We use two consequences in [`Detection.lean`](Detection.lean). First, relations among the four generators are Koszul relations, given by skew matrices. Second, suppose five rows of length five contract against a linear form to give the four generators and zero. If the last row is not a Koszul boundary, the determinant survives modulo the ideal. For the second assertion, take combinations of the first four rows realizing the regular sequence. Successive exterior products with those rows preserve nonvanishing of the last row's class modulo the successive parameters by regularity. At the top exterior power this gives the determinant. The adjugate identity takes the conclusion back to the original rows, since the determinant of the change matrix times each old generator lies in the parameter ideal. The first assertion follows by using the four coordinate rows, padding the relation by a zero fifth entry, and observing that the determinant then vanishes.

### A presentation with one parameter of motion

Consider
\[
 \mathbf Y=(c,e,f_0,X+h_0,B),\qquad
 \mathcal H=-c^2+ef_0+(X+h_0)B.
\]
The first three entries and \(h_0\) are independent of \(X\) with weights \(6,6,6,4\). The last form has weight eight and includes powers of \(X\). Only \(c\) is odd. Fix the \(a^6\) coefficient of \(e\) at one in the chart \(x_0=s_0=1,\ x_1=a,\ s_1=s\). This leaves \(24+24+25+13+55=141\) parameters. Reserve the constant coefficient of \(h_0\).

With that coefficient withheld, the differential to the 140 coefficients of \(\mathcal H\) is invertible at
\[
 (s,\ a^6+s^6,\ 1+a^6s^6,\ X,\ 1+as^7).
\]
Indeed the variations of \(B\) cover the 55 monomials divisible by \(X\). Among the remaining grid points \((u,v')\) for \(a^u s^{v'}\) of even parity, varying \(c\) covers \(u\le6,\ 1\le v'\le7\). Each binomial variation gives one point if the other is known. The moves are
\[
\begin{aligned}
 (u,v')&\longleftrightarrow (u+6,v'+6) &&(u,v'\le6,\ (u,v')\ne(6,0)),\\
 (u+6,v')&\longleftrightarrow (u,v'+6) &&(u,v'\le6),\\
 (u,v')&\longleftrightarrow (u+1,v'+7) &&(u,v'\le4,\ (u,v')\ne(0,0)).
\end{aligned}
\]
They fill the bottom edge through \(u=6\), then the upper right, upper left and lower right rectangles. This triangular elimination is `Moving.cover` in [`Grid.lean`](Grid.lean), with the parameter spaces in [`Sections.lean`](Sections.lean) and [`Presentation.lean`](Presentation.lean).

Hence the 140 coefficients are algebraically independent in the rational function field \(L\) of the 141 parameters. We can prescribe their derivatives as well as the derivative of the reserved parameter. In particular there is a \(K\)-derivation \(\delta\) of \(L\) giving the reserved coefficient velocity one. Form the determinant \(R_0\) of the five rows \(D_0\mathbf Y,\ldots,D_3\mathbf Y,\delta\mathbf Y\). It is odd of weight thirty. Contraction against the gradient of the quadratic presentation gives the four logarithmic derivatives and zero. A skew boundary would express \(\delta h_0\) in weight four as a constant multiple of \(X+h_0\), since the diagonal entry of the skew matrix vanishes and the other forms have higher weight. Comparing the coefficient of \(X\) forces that constant to be zero, contradicting the reserved velocity. Thus \(R_0\) survives by the determinant criterion. See [`Shapes.lean`](Shapes.lean) and [`Motion.lean`](Motion.lean).

### Projection to the coefficient field

We need a \(K\)-linear functional \(m:L\to K\) killing \(\delta L\) for which \(G=m(R_0)\), applied coefficientwise, still survives. In the ambient polynomial ring enlarge \(\mathfrak j\) by the 61st powers of all variables. This cuts out a quotient supported at the origin and preserves nonmembership, by projection to total bidegree sixty in [`Origin.lean`](Origin.lean).

Here we use the trace argument of [Chapter 3B, section 13](../../docs/03b-weighted-threefolds.md#3b13-double-octic-threefolds-matrix-factorizations-and-deck-involution-descent), with four logarithmic derivatives on five variables. The Clifford matrix of \(\mathbf Y\) squares to \(-\mathcal H I_4\), and the trace of the ordered product of its five derivatives is \(R_0\). In the local quotient these derivatives anticommute with the matrix. This makes the trace invariant under change of basis and additive on block triangular presentations.

If a nonzero coordinate of this class were \(\delta b_0\), put \(u=1/b_0\) and rescale \(\delta\) by \(b_0/\delta b_0\). On \(K(u)\) the new direction is \(-u\,d/du\). Since \(L\) has transcendence degree one over \(K\), restriction of scalars gives a trace coordinate \([L:K(u)]/u\). The local regularity lemma rules out this pole. Briefly, over the regular local ring at \(u=0\) and the spatial origin, take the lattice generated by a basis and its matrix images. Resolve it by free modules over the quadratic extension with \(z^2=-\mathcal H\). The companion matrices on the free covers have zero logarithmic time derivative, so each syzygy negates the trace after inverting the parameter. After as many steps as the dimension of the regular local ring the syzygy is free over that ring, giving a regular trace. This contradiction lets us separate the coordinate from \(\delta L\) by linear algebra. The shared theorem is `DoubleOctic.Separation.separate_fields`.

On setting \(s_0=1\), the logarithmic determinant is \(v\) times the ordinary determinant for the four partials and \(\delta\). The forms \(X+h_0,e\) are coprime since the former is monic linear in \(X\) and the latter is nonzero and independent of \(X\). After inverting nonzero spatial polynomials over \(K\) we have \(U_0(X+h_0)+V_0 e=1\) by the relative transcendence degree bound. Indeed a common zero over the generic spatial point would have four algebraically independent coordinates over \(K\). The two coprime equations leave transcendence degree at most two over \(L\), hence at most three over \(K\). The path
\[
 \big(\tau c,\ e,\ f_0+(\tau^2-1)c^2V_0,\ X+h_0,\ B+(\tau^2-1)c^2U_0\big)
\]
preserves the quadratic form. The determinant is zero at \(\tau=0\). Its derivative is the divergence of the vector of determinants obtained by replacing one derivative column by the velocity. The vector is tangent to \(h\) by the adjugate identity. Integrate the polynomial in \(\tau\) from zero to one and apply \(m\). The fifth derivative disappears and the other four commute with projection. Dividing the resulting vector by \(h^2\) yields the claimed twisted divergence since the vector is tangent. This proves `Moving.first_relation` in [`FirstRelation.lean`](FirstRelation.lean).

## From one relation to every odd numerator

Pass to the \(K\)-vector space of rational functions in the four remaining variables modulo sums of the \(\nabla_i\). Denote the four variables collectively by \(\mathbf x\). For \(e\in\mathbb Z^4\) put
\[
 \chi(e)=(e_0,e_1,e_2,e_3,e_0+e_1-e_2),\qquad
 w(e)=e_0+e_1+4e_3 .
\]
The last entry of \(\chi\) recovers the missing exponent of \(s_0\). Write \(a_j\) for the first four exponents of \(M_j\). Work with all \(e\) such that \(w(e)=12p+6\) for an integer \(p\) and \(e_1+e_2\) is odd. These conditions are preserved by adding or subtracting any \(a_j\). Define
\[
 m_e=[c_p\mathbf x^{e-\mathbf1}h^{-p}],\qquad
 c_0=1,\qquad c_{p+1}=-(p+\tfrac12)c_p.
\]
The factors exist and are nonzero in both directions. The twisted parameter derivative \(\nabla_{t_j}=\partial_{t_j}-(\partial_{t_j}h)/(2h)\) commutes with the spatial ones and sends \(m_e\) to \(m_{e+a_j}\). Applying a spatial twisted derivative to the corresponding coordinate times the representative gives the Euler equations
\[
 \chi_i(e)m_e+\sum_j\chi_i(a_j)t_j m_{e+a_j}=0 .
\]
The fifth is a linear combination of the first four. Our weight-thirty relation gives \(\sum_e G_{\chi(e)}m_e=0\) with \(p=2\). See [`Symbol.lean`](Symbol.lean) and [`RationalSystem.lean`](RationalSystem.lean).

### A scalar family that detects the relation

On polynomials consider the commuting operators \(T_i P=D_iP+(D_i\mathcal H)P\) for \(i<4\). The polynomial \(G\) is outside the sum of their images. Otherwise project to the diagonal part of a representation \(G=\sum_i T_i P_i\). If the highest input weight \(r\) exceeds eighteen, the terms of weight \(r+12\) cancel. The top parts of the \(P_i\) therefore form a Koszul relation. Write them as \(\sum_j(D_j\mathcal H)C_{ij}\) with \(C\) skew of weight \(r-12\). Subtracting \(\sum_j T_j C_{ij}\) from each \(P_i\) lowers \(r\) without changing the output. At weight at most eighteen the weight-thirty output lies in \(\mathfrak j\), a contradiction.

Choose a linear functional killing these images and nonzero on \(G\). Its values \(l_e\) on the monomials of exponent \(\chi(e)\ge0\) satisfy the Euler equations. Extend to Laurent exponents by solving the equation of the first negative facet \(\chi_i(e)\). Every contributing shift decreases \(\sum_i\max(0,-\chi_i(e))\). All the equations still hold. Indeed the Euler operators on arrays commute, and shifts keeping that deficit unchanged preserve the first negative facet. Applying the chosen Euler operator to the residual of any other equation thus gives \(\chi_i(e)\) times that residual by induction, and applying them in the reverse order gives zero. See [`Obstruction.lean`](Obstruction.lean), [`ConeTest.lean`](ConeTest.lean) and [`Laurent.lean`](Laurent.lean).

### Why a moment has to vanish

Suppose all \(m_e\) are nonzero. Use the four columns
\[
 (12,0,0,0),\quad(10,2,0,0),\quad(11,1,1,0),\quad(8,0,0,1)
\]
as pivots. Every family column is an integral combination of them by the weight and parity conditions. The argument in [`Moments.lean`](Moments.lean) first proves independence of the \(m_e\) over polynomials in the nonpivot parameters. For a relation with constant coefficients, the parameter Euler operators have the distinct joint eigenvalues \(-e\), proving independence. For polynomial coefficients, write \(a_j+U=V\) with \(U,V\) sums of pivots. Translate the relation by \(U\) using pivot derivatives, then apply \(\nabla_{t_j}\) and subtract the translate by \(V\). Only the derivatives of its coefficients remain, on a common translate of the original exponents. Induction on polynomial degree shows all coefficient derivatives vanish, reducing to the constant case.

Now take the pairs \((m_e,l_e)\). Their span over nonpivot polynomials is stable under multiplication by each pivot parameter. To multiply by the parameter for a pivot \(a\), use the Euler equation at \(e-a\) in the direction dual to \(a\) in the pivot basis. This eliminates the desired product using only nonpivot coefficients. Consequently, after clearing denominators, every \(K\)-linear relation among the \(m_e\) must hold among the \(l_e\) too. Indeed a pair in this span with first entry zero has second entry zero by independence. This is `Moments.System.test` in [`Elimination.lean`](Elimination.lean). It contradicts the functional's nonzero value on \(G\).

Let \(m_b=0\). Applying parameter derivatives gives zero for all admissible exponents with \(\chi(e)\ge\chi(b)\). To see that all such shifts occur, peel columns off the difference. Weight twelve is itself a column. At higher weight take \(X^3\) if possible. Otherwise the base degree is at least sixteen and one can take an even rectangle of degree twelve, rounding the available \(x_1,s_1\) exponents down to even numbers capped at twelve. This is [`Lattice.lean`](Lattice.lean).

For any interior index \(\chi(e)>0\), induct on \(\sum_i\max(0,\chi_i(b)-\chi_i(e))\). In a deficient facet the Euler equation has nonzero coefficient \(\chi_i(e)\) and every other contributing term has smaller deficit. Hence \(m_e=0\) throughout the interior by [`Propagation.lean`](Propagation.lean). For an odd monomial of weight twelve take its first four exponents plus \(\mathbf1\). All five facets are positive and \(p=1\), giving the required generic exactness.

## Specialization through a possible pole

Clear the generic primitive's denominators over the polynomial coefficient ring. Choose a line from the desired coefficients to a point where the common denominator is nonzero as a spatial polynomial. Such an endpoint exists over any characteristic-zero field since it is infinite. In the rational function field of the spatial variables the primitive along the line can have a pole at the target \(\tau=0\). Multiply by \(\tau^n\) to make every component regular. The operator
\[
 \nabla_\tau=\partial_\tau-\frac{\partial_\tau h}{2h}
\]
preserves regularity there because \(h(0)\ne0\) in that field. It commutes with each spatial twisted derivative. Applying it \(n\) times and evaluating at zero gives \(n!\) times the required source, which we can divide out. This proves the exactness theorem by linearity in the odd numerator. The discriminant of the cubic plays no role. In particular no smooth member of the fixed pencil is needed.

## Clearing the residue and extracting a certificate

Trace and the coordinate changes now give \(\sum_w D_w V_w=-AF_{rr}/f^3\) in the original residue field. Set \(W_w=-fV_w\). Since \(A_r=0\), [`Residue.lean`](Residue.lean) gives
\[
 \frac{A_r f-AF_{rr}}{f^2}
 +\sum_w\left(D_wW_w-W_w\frac{D_w f}{f}\right)=0 .
\]
Represent \(W_w=n_w/d\) modulo \(F\) with one common polynomial denominator \(d\) nonzero modulo \(F\). In the ambient ring put
\[
 D=f d,\qquad N_r=A d-\sum_w F_w n_w,\qquad N_w=f n_w .
\]
Here \(w\) runs through \(y,x,v,z,u\), and the six components are restored to input order in `assembleVector`. Then \(N\cdot\nabla F=AD\) identically. Expanding the weighted equation and using the equality of mixed partials shows \(D\operatorname{div}N-N\cdot\nabla D=FQ_0\) for some polynomial \(Q_0\). The prime \(F\) divides neither \(f\) nor \(d\), so \(D\) is nonzero and relatively prime to \(F\).

Finally `hasCertificate_of_normalized` performs homogeneous extraction. One can first change \(D\) by a multiple of \(F\) until its lowest nonzero homogeneous part is no longer divisible by \(F\). For \(D\mapsto D+FU\), multiply the denominator and numerators by \(F_x\) and add \(AFU\) to the scaled \(x\)-component. This preserves the normal identity and divisibility, and \(F_x\ne0\) modulo \(F\) by the point \((1,0,0,i,0,0)\). Homogeneous extraction yields a nonzero homogeneous denominator of some degree \(d_0\), relatively prime to \(F\), and six homogeneous numerators of degree \(d_0+1\). Renaming these data \(D,N\), the cleared identity is
\[
 AD^2-D(N\cdot\nabla F)+F(D\operatorname{div}N-N\cdot\nabla D)=F^2Q_* .
\]
The quotient \(Q_*\) may be nonzero. Both \(F\) and \(A\) are homogeneous of degree six. These are the pole-one conditions discharged in [`Solution.lean`](Solution.lean). The theorem concerns the specified source and makes no claim about a degree bound or the full invariant cohomology.

## Credits

Prepared by `fqlx` with OpenAI Codex assistance in the mathematics, writing and Lean proofs, using Lean Beam for prototyping and checking. The quotient and pencil build on [`benediamond`'s symmetry analysis](https://github.com/hodge-computer/sextics/discussions/57#discussioncomment-19866074), [`kejace`'s pencil analysis](https://github.com/hodge-computer/sextics/discussions/57#discussioncomment-20425578) and `fqlx`'s Weierstrass argument in [Chapter 3D, section 9](../../docs/03d-hodge-loci.md#3d9-weierstrass-pencils-moving-curves-and-singular-pencil-specialization). The formal proof uses the algebraic determinant and Laurent argument above in place of the geometric monodromy and projector steps.

The shared [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) construction comes from `fqlx`'s [`klein-conjugate-invariant`](../klein-conjugate-invariant/solution.md) proof. Here the trace lemma is extended to polynomial vector fields and the specialization argument to general coefficient families. The moving-map calculation uses [`ResidueTransport`](../../formal/lean/HodgeComputer/Constructions/ResidueTransport/README.md) from `hodgepodgeconjecture`'s [`cycle-three`](../cycle-three/solution.md) proof. The trace, clearing and homogeneous extraction steps use [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) by the Hodge Computer contributors.
