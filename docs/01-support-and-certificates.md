# 1. Divisor support, residues and certificates

[Previous: reading guide](README.md) · [Contents](README.md) · [Next: geometric support](02-geometric-support.md)

Divisor support can be tested by rational integration. We first explain the intrinsic criterion and then express it for hypersurface residues as an identity in ambient coordinates. The poles of a primitive record a supporting divisor.

## 1.1 Divisor support and the generic image

Let \(T\) be smooth, integral and projective over a field \(k\) of characteristic zero. Write \(L=k(T)\). We use algebraic de Rham cohomology, with \(H^i_{\mathrm{dR}}(L/k)\) computed by the complex of Kähler differentials of the field.

::: definition generic-image

The **generic image** is the image of projective cohomology at the generic point,
\[
H^i_\eta(T/k)=\operatorname{im}\bigl(H^i_{\mathrm{dR}}(T/k)\longrightarrow H^i_{\mathrm{dR}}(L/k)\bigr).
\]

:::

Over \(\mathbb C\) we use the two coniveau filtrations of Lewis, *A Survey of the Hodge Conjecture*, Lecture 7.

- The **arithmetic** (or **geometric**) filtration \(N^p_{\text{a}}H^i(T,\mathbb Q)\) consists of classes vanishing off a closed subset of codimension at least \(p\).
- The **Hodge coniveau** filtration \(N^p_{\text{h}}H^i(T,\mathbb Q)\) is the largest rational Hodge substructure whose complexification lies in \(F^pH^i(T,\mathbb C)\).

In particular \(N^1_{\text{a}}H^i(T,\mathbb Q)\) consists of classes supported on a divisor. A finite collection of such classes is supported on the union of their divisors. Put
\[
 H^i_\eta(T,\mathbb Q)=H^i(T,\mathbb Q)/N^1_{\text{a}}H^i(T,\mathbb Q).
\]

::: proposition rational-exactness Divisor support and rational exactness

The complexification of \(H^i_\eta(T,\mathbb Q)\) is \(H^i_\eta(T/\mathbb C)\). For \(k=\mathbb C\) and \(m=\dim T\), let \(\rho\) represent the restriction of a middle degree class to \(L\). Then
\[
\text{the class is supported on a divisor}
\quad\Longleftrightarrow\quad
\rho=d\sigma,\qquad \sigma\in\Omega^{m-1}_{L/k}.
\]

:::

*Proof.* The complex of field differentials is the filtered direct limit of the complexes of regular forms on nonempty affine opens. Taking cohomology commutes with this limit. By [de Rham comparison](https://www.numdam.org/item/PMIHES_1966__29__95_0/), on each such open the kernel of restriction is the complexification of the rational kernel. A finite set of classes vanishing on possibly different opens vanishes on their intersection. In degree \(m\) every rational top form is closed, so its class vanishes precisely when it is exact. ∎

We often omit the ground field. The distinction between the image and the whole field cohomology matters even for a line. One has \(H^1_\eta(\mathbb P^1)=0\), whereas \(dt/t\) has nonzero class in the function field, as its residue at zero is one.

For an even sextic fourfold \(X\) with sign involution \(\tau\), we ask whether \(H^4_\eta(X,\mathbb Q)^\tau=0\). For hypersurface residues we will express this condition by rational certificates.

## 1.2 The key equation

Let \(k\) be a field of characteristic zero and \(X\subset\mathbb P^n_k\) a smooth hypersurface, \(n\ge2\). Over \(\mathbb C\), [@rational-exactness] reduces the test for divisor support of a middle degree class to integrating a rational \((n-1)\)-form on \(X\). Write \(\rho_A\) for the generic representative of a hypersurface residue. The intrinsic equation is
\[
\rho_A=d\sigma,\qquad \sigma\in\Omega^{n-2}_{k(X)/k}.
\]
One can express the existence of \(\sigma\) by one divisibility condition in ambient coordinates. This is [Diamond's certificate](https://arxiv.org/html/2603.29157v3#S2.SS3).

Put \(P=\mathbb P^n_k\), \(Z=(Z_0,\ldots,Z_n)\), \(\epsilon=\sum_i Z_i\cdot \partial_i\) and \(\Omega=\iota_\epsilon(dZ_0\wedge\cdots\wedge dZ_n)\). For a nonzero homogeneous \(F\) of degree \(d>0\), an integer \(q\ge0\) and a homogeneous \(A\) of degree \(d\cdot (q+1)-(n+1)\), put
\[
\omega_A=\frac{A\cdot \Omega}{F^{q+1}}.
\]
A negative polynomial degree means that the polynomial is zero.

::: definition diamond-certificate Diamond certificate

A certificate for \((F,q,A)\) is a rational field \(v=(v_0,\ldots,v_n)\) with components homogeneous of degree \(d\cdot q-n\), denominators coprime to \(F\), and
\[
\boxed{F^{q+1}\;\bigm|\; A-q\cdot\mathrm dF(v)+F\cdot\operatorname{div}(v)}
\]
Here \(\mathrm dF(v)=v(F)=\sum_i v_i\cdot \partial_i F\) and \(\operatorname{div}(v)=\sum_i\partial_i v_i\). Divisibility is taken after inverting all polynomials coprime to \(F\), hence in \(k[Z]_{(F)}\) when \(F\) is irreducible. The certificate is **strict** if the expression on the right vanishes identically.

:::

The corresponding projective \((n-1)\)-form is
\[
\beta=-\frac{\iota_v\Omega}{F^q},\qquad
\omega_A-d\beta=\bigl(A-q\cdot v(F)+F\cdot\operatorname{div}(v)\bigr)\cdot\frac{\Omega}{F^{q+1}}.
\qquad\text{(1)}
\]
Indeed \(\beta\) has weight zero and \(\iota_\epsilon\beta=0\). On the cone write \(\mathrm{vol}=dZ_0\wedge\cdots\wedge dZ_n\). Cartan's formula gives
\[
\mathrm d\iota_v\Omega=(\operatorname{div}v)\cdot\Omega-d\cdot q\cdot\iota_v\mathrm{vol},\qquad
\mathrm dF\wedge\iota_v\Omega=v(F)\cdot\Omega-d\cdot F\cdot\iota_v\mathrm{vol}.
\]
The last terms cancel in the quotient rule. Thus a certificate integrates the principal part of \(\omega_A\) along \(X=V(F)\). The modulus \(F^{q+1}\) discards exactly the forms regular there.

::: remark two-support-problems The choice of supporting divisor

When the supporting divisor is free to vary, partial fractions in one variable suffice to pass between a primitive of \(\rho_A\) and one of \(\omega_A\) ([@generic-residue]). Prescribing the support requires control of regularity on its whole complement ([@prescribed-support]).

:::

## 1.3 Integration on the projective line

Let \(E/k\) be a finitely generated field extension in characteristic zero, of transcendence degree \(b\ge1\), and let \(y\) be an indeterminate. On \(C=\mathbb P^1_E\), relative field cohomology is determined by residue data since \(H^1_{\mathrm{dR}}(C/E)=0\). Partial fractions also give an explicit way to lift primitives of absolute residues. Take a finite closed point \(p\) of the affine \(y\)-line and put \(E_p=E(\theta)\), where \(\theta=y(p)\). Write logarithmic differentials last. The map
\[
s_p(\lambda)=\operatorname{Tr}_{E_p(y)/E(y)}
   \bigl(\lambda\wedge d\log(y-\theta)\bigr),
\qquad \lambda\in\Omega^j_{E_p/k},
\]
commutes with \(d\), has residue \(\lambda\) at \(p\) and has no other finite poles. Indeed, over a splitting field only the summand for the chosen root has a pole there. The residue of \(s_p(\lambda)\) at infinity is \(-\operatorname{Tr}_{E_p/E}\lambda\). It is essential to differentiate the moving root in \(d\log(y-\theta)\).

::: lemma lifting-primitive Lifting a primitive on the projective line

Let \(\omega\in\Omega^{b+1}_{E(y)/k}\). At each finite pole \(p\) let \(\rho_p\in\Omega^b_{E_p/k}\) be its residue, computed with \(y-\theta\) as parameter. Then
\[
\omega=d\gamma+\sum_p s_p(\rho_p).
\]
At a finite pole of order \(m\), \(\gamma\) has order at most \(m-1\), and it has no other finite poles. Thus \(\omega\) is exact if and only if every \(\rho_p\) is exact. Given \(d\sigma_p=\rho_p\), a primitive is \(\gamma+\sum_p s_p(\sigma_p)\).

:::

*Proof.* Write \(\omega=R(y)\cdot \eta\wedge dy\) for a base volume form \(\eta\). Expand \(R\) in partial fractions over a splitting field. The simple fractions give the displayed sum since \(\eta\wedge d\theta=0\). Integrate the polynomial and higher fractions in \(y\), taking zero integration constants. The result \(H\) is invariant under permutation of the conjugate roots and \(\gamma=(-1)^b\cdot H\cdot \eta\) has the asserted bounds. Conversely, in a Laurent expansion with \(u=y-\theta\), the coefficient of \(du/u\) in an exterior derivative is the derivative of that coefficient in the primitive. The \(u\)-derivative of a Laurent series has zero residue. ∎

For instance over \(E=k(u)\) consider \(du\wedge dy/(y^2-u)\). At the closed point \(y^2=u\) the residue is \(du/(2\cdot \theta)=d\theta\). The lift gives
\[
\operatorname{Tr}\bigl(\theta\,d\log(y-\theta)\bigr)
   =\frac{2\cdot u\,dy-y\,du}{y^2-u},\qquad
d\left(\frac{2\cdot u\,dy-y\,du}{y^2-u}\right)
   =\frac{du\wedge dy}{y^2-u}.
\]
The term \(-y\,du\) comes from differentiating \(\theta\). The nonzero relative residue rules out integration in \(y\) alone.

In general, if \(\omega\) has just one finite pole \(p\) and is regular at infinity, the residue theorem puts \(\rho_p\) in the kernel of trace. In testing its exactness one may restrict the primitive to that kernel by subtracting its normalized trace.

## 1.4 Restriction to the generic point

Suppose \(X\) is smooth, \(n\ge2\), \(d\ge2\) and \(q\ge1\). Then \(X\) is geometrically integral, since any two hypersurface components would meet. On \(Z_0=1\) write \(x_i=Z_i/Z_0\), \(y=x_n\) and
\[
E=k(x_1,\ldots,x_{n-1}),\qquad
\eta=dx_1\wedge\cdots\wedge dx_{n-1},\qquad
\omega_A=\frac{A}{F^{q+1}}\cdot \eta\wedge dy .
\]
We use the same letters for dehomogenizations. Choose coordinates with \(G=\partial_yF\) nonzero at the generic point of \(X\). The polynomial \(F\in E[y]\) is irreducible and separable, and \(L=k(X)=E(\theta)\) for its root \(\theta=y|_X\). Put
\[
\rho_A=\left(\operatorname{Res}_{y=\theta}
       \frac{A}{F^{q+1}}\,dy\right)\cdot \eta\in\Omega^{n-1}_{L/k}.
\]
This is an ordinary one-variable residue. Only its class modulo exact forms is intrinsic.

::: theorem generic-residue Generic residue criterion

The following are equivalent.

1. The form \(\rho_A\) has a rational primitive on \(X\).
2. There is a certificate for \((F,q,A)\).

Over \(\mathbb C\), for \(1\le q\le n-1\), they are equivalent to divisor support of \(\operatorname{Res}_X(\omega_A)\).

:::

*Proof.* Apply [@lifting-primitive] to the ambient space over \(E\). There is at most one finite pole as a closed point of that line. If \(d\sigma=\rho_A\), the lemma gives
\[
\beta=\gamma+
\operatorname{Tr}_{L(y)/E(y)}
       \bigl(\sigma\wedge d\log(y-\theta)\bigr),\qquad
d\beta=\omega_A .
\]
The higher fractions contribute \(\gamma\) of pole order at most \(q\) along \(X\). The trace term has at most a simple pole there. Define \(w\) by \(\iota_w(\eta\wedge dy)=-F^q\cdot \beta\). Its components are regular at the generic point of \(X\). Take \(v_0=0\) and homogenize the components of \(w\) to degree \(d\cdot q-n\) using \(Z_0\). Equation (1) gives a strict certificate.

Conversely, given any certificate, take the Laurent residue of (1) at \(y=\theta\). The right side has no pole there. Since residue commutes with differentiation, \(\rho_A=d\operatorname{res}_{y=\theta}\beta\).

To identify the class, reduce to a simple pole by setting
\[
a_q=A,\qquad a_{h-1}=\partial_y\left(\frac{a_h}{h\cdot G}\right)
\quad(h=q,\ldots,1).
\]
Indeed \(a_h/F^{h+1}=a_{h-1}/F^h-\partial_y(a_h/(h\cdot G\cdot F^h))\). The last term times \(\eta\wedge dy\) is exact where \(G\ne0\), allowing poles along \(X\). Thus
\[
\rho_A=\left.\frac{a_0}{G}\right|_X\cdot \eta .
\qquad\text{(2)}
\]
This is the Poincaré residue of the remaining simple pole, with the normal differential last. For \(1\le q\le n-1\) it represents the restriction of the cohomological residue ([@higher-residue]) to \(L\). The assertion over \(\mathbb C\) follows from the definition of the generic image. ∎

In (2) differentiate **before** restricting to \(X\). For instance, at \(q=1\) the coefficient is \((\partial_y A)/G^2-A\cdot (\partial_yG)/G^3\) on \(X\).

::: remark free-strictness Strictness with varying support

The proof constructs a strict certificate, so strictness can be assumed when the supporting divisor is free to vary. The construction may introduce new poles away from \(X\). [@homogeneous-strictification] gives a polynomial construction that also applies to singular equations.

:::

## 1.5 The hypersurface and its targets

For a smooth sextic fourfold write \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and \(\tau(X,Y)=(X,-Y)\). Assume \(F\) is even in the total \(Y\)-degree. Here \(\deg A=6\cdot q\) and \(\deg v_i=6\cdot q-5\). Since \(\tau^*\Omega=-\Omega\), odd numerators give invariant forms. For odd \(A\), averaging \(v\) with \(-\tau v(\tau Z)\) makes \(v_0,v_1,v_2\) odd and \(v_3,v_4,v_5\) even.

::: corollary pole-three-reduction Reduction to pole order three

One has \(H^4_\eta(X,\mathbb Q)^\tau=0\) if and only if every odd monomial of degree twelve has a certificate at \(q=2\) over \(\mathbb C\).

:::

*Proof.* The ambient class is the square of the hyperplane class, hence supported. By Griffiths’s residue theorem ([@griffiths-residues]) and projection onto invariants, the indicated residues span the invariant part of \(F^2H^4(X,\mathbb C)_{\mathrm{prim}}\). If they die at the generic point, so do their conjugates since the kernel is defined over \(\mathbb Q\). Together \(F^2\) and \(\overline{F^2}\) exhaust the invariant primitive part. The converse is [@generic-residue]. ∎

### The invariant Hodge numbers

Write \(S=\mathbb C[X_{0},X_{1},X_{2},Y_{0},Y_{1},Y_{2}]\) and let \(\pm \) indicate total \(Y\)-parity. Counting by \(Y\)-degree gives

\[
\begin{gathered}
\operatorname{dim} S_{6}^{+} = 28+90+90+28 = 236,\\
\operatorname{dim} S_{6}^{-} = 63+100+63 = 226.
\end{gathered}
\]

Indeed, the summand of \(Y\)-degree \(j\) has dimension \(\binom{8-j}{2}\cdot \binom{j+2}{2}\). Hence the parameter space of even sextics is \(\mathbb P^{235}\). For smooth \(F\) its six quintic partial derivatives form a regular sequence: their affine common zero is only the origin, and a homogeneous system of parameters in a polynomial ring is regular. The Koszul resolution, with three even and three odd generators, gives the Hilbert and trace series

\[
\begin{gathered}
H(t) = (1+t+t^{2}+t^{3}+t^{4})^{6},\\
\Theta (t) = (1+t^{2}+t^{4}+t^{6}+t^{8})^{3},\\
\operatorname{dim} (R_F)_m^\pm  = ([t^{m}]H \pm  [t^{m}]\Theta )/2,\\
R_F = S/J(F).
\end{gathered}
\]

Here \(J(F)\) is the ideal generated by the six partial derivatives of \(F\), and \(h\) denotes the hyperplane class. For example, the trace follows by dividing \((1-t^{5})^{3}\cdot (1+t^{5})^{3}\) by \((1-t)^{3}\cdot (1+t)^{3}\). The graded residue isomorphism in [@graded-residues] therefore gives primitive invariant Hodge numbers \((208,866,208)\), in types \((3,1),(2,2),(1,3)\). In degree six, the same calculation is \(226-18=208\): the odd Jacobian directions are \(Y_{j}\cdot F_{X_{i}}\) and \(X_{i}\cdot F_{Y_{j}}\), and there are no linear syzygies among the quintic partials. The ambient \(h^{2}\) adds one algebraic middle direction.

### The cubic cover

There is a two-dimensional coefficient space for the integration problem on every smooth even sextic. Write
\[
X=(1,x_1,x_2),\qquad Y=t\cdot (1,y_1,y_2),\qquad s=t^2,\qquad
E=k(x_1,x_2,y_1,y_2).
\]
Then \(F=g(s)\) is cubic and \(A=t\cdot a(s)\) for odd \(A\). If the pure \(Y\) term vanished, \(F\) would vanish to order at least two on the \(Y\)-plane by parity. Thus \(g(t^2)\) has degree six in \(t\). It is irreducible over \(E\) since this chart of \(X\) is integral. The fixed field is the cubic field \(L_0=k(X)^\tau=E(\theta)\) with \(\theta=t^2|_X\). Put \(V=\ker(\operatorname{Tr}_{L_0/E})\).

::: corollary cubic-trace-zero Integration in the trace-zero plane

For \(q\ge1\) put
\[
c=\operatorname{Res}_{s=\theta}\frac{s\cdot a(s)}{2\cdot g(s)^{q+1}}\,ds .
\]
Then \(c\in V\), and a certificate exists if and only if
\[
c=\sum_{i=1}^4\partial_{z_i}b_i,\qquad
b_i\in V,\qquad z=(x_1,x_2,y_1,y_2).
\]
The coordinate derivatives extend uniquely to \(L_0\), with \(\partial_{z_i}\theta=-(\partial_{z_i}g)(\theta)/g'(\theta)\). Equivalently the obstruction is the class of \(c\,dz_1\wedge\cdots\wedge dz_4\) in \(H^4_\nabla(E,V)\).

:::

*Proof.* With \(\eta=dz_1\wedge\cdots\wedge dz_4\), the chart Jacobian gives
\[
\omega_A=\frac{t^3\cdot a(t^2)}{g(t^2)^{q+1}}\cdot \eta\wedge dt
        =\frac{s\cdot a(s)}{2\cdot g(s)^{q+1}}\cdot \eta\wedge ds .
\]
The last differential has no pole at infinity since \(\deg a\le3\cdot q-1\). Hence \(\operatorname{Tr}c=0\). The substitution \(s=t^2\) is étale at the generic point of \(X\), so the generic residue is the pullback of \(c\cdot \eta\). Exactness descends by normalized trace from \(k(X)\) to \(L_0\). Subtracting the normalized trace to \(E\) then gives a primitive with coefficients in \(V\). Writing it as \(\sum_i b_i\cdot \iota_{\partial_{z_i}}\eta\) gives the equation. Conversely [@lifting-primitive] in \(s\), followed by pullback to \(t\), gives a primitive of \(\omega_A\) and hence a strict certificate. ∎

::: remark cubic-trace-monodromy Monodromy of the cubic cover

Over the étale locus, \(V\) corresponds to the trace-zero part of the permutation representation on the three sheets. For a general even sextic this is the standard representation of \(S_3\). [@cubic-averaging] explains what this implies for support by intermediate quotients.

:::

Depress the cubic to
\[
T^3+P\cdot T+Q=0,\qquad V=ET\oplus E\left(T^2+\frac{2\cdot P}{3}\right).
\]
Put \(D=Q^2/4+P^3/27\). If \(D\) is nonsquare in \(E\), set
\[
E'=E(\delta),\qquad \delta^2=D,\qquad H=-\frac Q2+\delta.
\]
The discriminant of the monic cubic is \(-108\cdot D\), so \(E'\) agrees with the discriminant field when \(\sqrt{-3}\in E\). Over a general field of characteristic zero the two extensions can differ.

::: proposition cardano-reduction Cardano reduction

Assume \(D\) is nonsquare. For \(\kappa\in E^\times\), the map
\[
\begin{aligned}
V&\longrightarrow E',\\
c=c_1\cdot T+c_2\cdot \left(T^2+\frac{2\cdot P}{3}\right)&\longmapsto
c_+=c_1+\frac{P^2}{9\cdot H}\cdot c_2
\end{aligned}
\]
is an \(E\)-linear isomorphism intertwining the connections
\[
d-\frac12\cdot d\log\kappa
\qquad\text{and}\qquad
d+\frac13\cdot d\log H-\frac12\cdot d\log\kappa
=d-\frac16\cdot d\log(\kappa^3/H^2).
\]
In particular, the equation
\[
c=\sum_i\left(\partial_i-\frac{\partial_i\kappa}{2\cdot \kappa}\right)b_i,
\qquad b_i\in V,
\]
is equivalent to the single scalar equation
\[
c_+=\sum_i\left(\partial_i+\frac{\partial_iH}{3\cdot H}
                        -\frac{\partial_i\kappa}{2\cdot \kappa}\right)u_i,
\qquad u_i\in E'.
\]
Taking \(\kappa=1\) recovers [@cubic-trace-zero]. In general the first equation tests exactness of \(c\,dz_1\wedge\cdots\wedge dz_4/u\) in the quadratic étale algebra \(u^2=\kappa\) over \(L_0\). Indeed the quadratic character and cubic trace-zero projectors commute with differentiation.

:::

*Proof.* The irreducible cubic remains irreducible over the quadratic field \(E'\). Since \(D\) is nonsquare, \(P\ne0\) and \(H\ne0\). Choose \(R^3=H\) and identify \(L_0\otimes_E E'\) with \(E'(R)\) by Cardano's identities
\[
T=R-\frac{P}{3\cdot R},\qquad
T^2+\frac{2\cdot P}{3}=\frac{P^2}{9\cdot H}\cdot R+H\cdot R^{-1}.
\]
The two lines \(E'R\) and \(E'R^{-1}\) span \(V\otimes_E E'\) and are preserved by differentiation. The conjugation \(\sigma\) of \(E'/E\) extends by fixing \(T\), with
\[
\sigma(H)=-\frac{P^3}{27\cdot H},\qquad \sigma(R)=-\frac{P}{3\cdot R}.
\]
Thus taking the coefficient of \(R\) on \(V\) has inverse
\[
u_i\longmapsto R\cdot u_i-\frac{P}{3\cdot R}\cdot \sigma(u_i).
\]
Since \(dR/R=\tfrac13\cdot d\log H\), projection intertwines the stated connections. In the inverse formula differentiation of the factor \(P\) accounts for the term \(d\log P\) in \(\tfrac13\cdot d\log\sigma(H)=d\log P-\tfrac13\cdot d\log H\). ∎

If \(D\) is a nonzero square and \(P\ne0\), the same formulas split \(V\) over \(E\) and both scalar equations are required, with opposite signs on \(\tfrac13\cdot d\log H\). For \(P=0\) the lines \(ET\) and \(ET^2\) are already preserved by differentiation. Neither construction requires cube roots of unity in \(E\).

## 1.6 Residues of forms with higher poles

For a smooth sextic fourfold and a homogeneous \(D\) of positive degree coprime to \(F\), put \(U=\mathbb P^5\setminus V(D)\) and \(X^\circ=X\cap U\). At pole order three write \(c_A=\operatorname{Res}_X(A\cdot \Omega/F^3)\). Consider the maps
\[
\mathbb C[Z]_{12}
 \xrightarrow{\ A\mapsto c_A\ } F^2H^4(X,\mathbb C)_{\mathrm{prim}}
 \xrightarrow{\ \mathrm{restriction}\ } H^4(X^\circ,\mathbb C).
\]
[@griffiths-residues] makes the first map surjective. The second kills \(c_A\) exactly when \(c_A\) is supported on \(X\cap V(D)\). By [@fixed-open], the kernel of the composite consists of the numerators admitting certificates with poles confined to \(V(D)\). Allowing \(D\) to vary gives the test at the generic point.

Both maps can be computed with the same complex. We begin with a smooth divisor \(X\) in a smooth \(n\)-fold \(P\), using algebraic or holomorphic forms.

For a local equation \(f\) of \(X\), a logarithmic form is
\[
\alpha=\lambda\wedge df/f+\mu,\qquad
\operatorname{res}\alpha=\lambda|_X ,
\]
with \(\lambda,\mu\) regular. Equivalently, \(\alpha\) and \(d\alpha\) have at most simple poles. With the normal differential last, residue commutes with \(d\) and identifies \(\Omega_P^j(\log X)/\Omega_P^j\) with \(\Omega_X^{j-1}\) supported on \(X\).

For \(0\le q\le n-1\) put \(p=n-q\). Allow higher poles in the last \(q+1\) degrees and form the complex of principal parts
\[
\mathcal C_q^j=
\begin{cases}
\Omega_P^j(\log X)&j<p,\\
\Omega_P^j((j-p+1)\cdot X)&j\ge p,
\end{cases}
\qquad
\mathcal B_q^\bullet=\mathcal C_q^\bullet/\Omega_P^\bullet.
\]
The differential raises the pole order by at most one. In particular \(\mathcal C_0^\bullet=\Omega_P^\bullet(\log X)\).

::: lemma pole-order Comparison of pole orders

The inclusions
\[
\mathcal C_0^\bullet\hookrightarrow\mathcal C_q^\bullet,\qquad
\mathcal B_0^\bullet\hookrightarrow\mathcal B_q^\bullet
\]
are quasi-isomorphisms. They remain so upon keeping only degrees \(\ge p\) on both sides. For the first inclusion this truncation is the smooth-divisor case of [Deligne, Théorie de Hodge II, Proposition 3.1.11](https://www.numdam.org/item/PMIHES_1971__40__5_0/),
\[
\sigma_{\ge p}\Omega_P^\bullet(\log X)
\longrightarrow P^p\Omega_P^\bullet(*X),
\qquad P^p\Omega_P^\bullet(*X)=\sigma_{\ge p}\mathcal C_q^\bullet .
\]

:::

*Proof.* Compare \(\mathcal C_h\) to \(\mathcal C_{h-1}\) for \(1\le h\le q\). Their quotient starts in degree \(i=n-h\) with \(\Omega_P^i(X)/\Omega_P^i(\log X)\). In degree \(i+m-1\), \(m\ge2\), it keeps just the coefficient of the pole of order \(m\). The differential on leading terms is
\[
\frac{\gamma}{f^m}\longmapsto
   -m\cdot \frac{df\wedge\gamma}{f^{m+1}}.
\]
For \(m=1\) the kernel before quotienting is exactly the logarithmic forms. Thereafter exactness follows from exactness of exterior multiplication by \(df\) on \(\Omega_P^\bullet|_X\), since \(df\) is nowhere zero there. These same successive quotients occur for \(\mathcal B_h\) and survive the truncation intact. ∎

::: definition higher-residue Residue of a higher pole

On any open \(W\subset P\), project a section \(\omega\) of \(\Omega_P^n((q+1)\cdot X)\) to its principal part. [@pole-order] and simple residue give
\[
\mathbb H^n(W,\mathcal B_q^\bullet)
\ \xleftarrow{\ \sim\ }\ \mathbb H^n(W,\mathcal B_0^\bullet)
\ \xrightarrow{\ \sim\ }\ H^{n-1}_{\mathrm{dR}}(X\cap W).
\qquad\text{(3)}
\]
The resulting class is \(\operatorname{Res}_X(\omega)\). It commutes with restriction and is unchanged on increasing \(q\). Truncating in degree \(p\) gives a lift to \(\mathbb H^{n-1}(X\cap W,\sigma_{\ge p-1}\Omega_X^\bullet)\). More generally a closed form of any degree in \(P^p\Omega_P^\bullet(*X)\) has such a residue one degree lower.

:::

### Projective residues and the Hodge filtration

::: theorem griffiths-residues Griffiths’s residue theorem

For \(X\subset P=\mathbb P^n_\mathbb C\) smooth and \(0\le q\le n-1\), the residues of global sections of \(\Omega_P^n((q+1)\cdot X)\) fill
\[
F^{n-1-q}H^{n-1}(X,\mathbb C)_{\mathrm{prim}}.
\]

:::

*Proof.* Put \(p=n-q\). The terms of \(P^p\Omega_P^\bullet(*X)\) have positive twists and hence no higher cohomology by [Bott vanishing](https://people.math.harvard.edu/~mpopa/papers/SI.pdf#page=66). Thus global top forms represent all degree \(n\) classes. By the truncated comparison in [@pole-order] their residues fill the kernel of the connecting map
\[
\mathbb H^{n-1}(X,\sigma_{\ge p-1}\Omega_X^\bullet)
\longrightarrow \mathbb H^{n+1}(P,\sigma_{\ge p}\Omega_P^\bullet)
\]
of the logarithmic residue sequence. The target injects into \(H^{n+1}(P,\mathbb C)\) since \(H^i(P,\Omega_P^j)=0\) for \(i\ne j\). The source maps onto \(F^{p-1}\) by definition. The untruncated connecting map is Gysin up to a nonzero scalar, with kernel the primitive cohomology [Voisin, II, §6.1.1 and Remark 6.8](https://doi.org/10.1017/CBO9780511615177). This proves the assertion. ∎

For the sextic at \(q=2\), the complex to which Bott vanishing applies is
\[
\Omega_P^3(X)\xrightarrow{d}\Omega_P^4(2\cdot X)
 \xrightarrow{d}\Omega_P^5(3\cdot X).
\]
Thus every class in its fifth hypercohomology has a representative \(A\cdot \Omega/F^3\). In [Diamond, §1.1](https://arxiv.org/html/2603.29157v3#S1.SS1), Bott vanishing makes the first connecting map in the pole reduction surjective and the subsequent ones isomorphisms. The last Čech component then gives the leading Hodge piece. [Theorem 2.3](https://arxiv.org/html/2603.29157v3#S2.SS1) recovers the filtered space by induction and adjoins the ambient summand. The truncated complex treats the Hodge pieces together. The nesting of the residue spaces follows from \(A\cdot \Omega/F^{q+1}=A\cdot F\cdot \Omega/F^{q+2}\).

### Principal parts on an affine open

::: theorem fixed-open Certificates on a fixed open

Let \(X=V(F)\subset P=\mathbb P^n_\mathbb C\) be smooth and \(1\le q\le n-1\). Fix \(U=P\setminus V(D)\) with \(D\) nonconstant, homogeneous and coprime to \(F\). Write \(X^\circ=X\cap U\). Then
\[
\operatorname{Res}_X(\omega_A)|_{X^\circ}=0
\quad\Longleftrightarrow\quad
\text{a certificate exists with poles confined to }V(D).
\]

:::

*Proof.* Work with algebraic forms. Both \(U\) and \(X^\circ\) are affine. Put
\[
B_m^j(U)=\Gamma(U,\Omega_U^j(m\cdot X^\circ))/\Gamma(U,\Omega_U^j).
\]
Affineness makes every term of \(\mathcal B_q^\bullet\) acyclic on \(U\) and makes taking sections commute with the quotients. Applying (3) first on \(P\) and then on \(U\) computes the restriction of the projective residue. On \(U\) we obtain
\[
\boxed{\operatorname{coker}\bigl(d:B_q^{n-1}(U)\longrightarrow B_{q+1}^n(U)\bigr)
       \ \xrightarrow[\ \operatorname{Res}\ ]{\sim}\ H^{n-1}_{\mathrm{dR}}(X^\circ).}
\qquad\text{(4)}
\]
By [de Rham comparison](https://www.numdam.org/item/PMIHES_1966__29__95_0/) the right side is singular cohomology. Vanishing on the left means precisely that \(\omega_A-d\beta\) is regular on \(U\) for some \(\beta\in\Gamma(U,\Omega_U^{n-1}(q\cdot X^\circ))\).

To see the primitive explicitly, [@pole-order] on \(U\) gives
\[
\omega_A=d\psi+\omega_1,\qquad
\psi\in\Gamma(U,\Omega_U^{n-1}(q\cdot X^\circ)),\qquad
\omega_1\in\Gamma(U,\Omega_U^n(X^\circ)).
\]
Put \(\rho=\operatorname{res}\omega_1\). By compatibility with restriction,
\[
\operatorname{Res}_X(\omega_A)|_{X^\circ}
 =[\rho]\in H^{n-1}_{\mathrm{dR}}(X^\circ)
 =\frac{\Gamma(X^\circ,\Omega_{X^\circ}^{n-1})}
 {d\Gamma(X^\circ,\Omega_{X^\circ}^{n-2})}.
\]
Thus vanishing gives an algebraic \(\kappa\) on \(X^\circ\) with \(d\kappa=\rho\). Lift \(\kappa\) to a logarithmic form \(\gamma_0\) on \(U\) by the residue sequence. Then
\[
\beta=\psi+\gamma_0,\qquad
\omega_A-d\beta=\omega_1-d\gamma_0 .
\]
The last form is logarithmic with zero residue, hence regular.

Finally, \(\beta\) extends to \(P\) with denominator \(B=D^m\) for some \(m\). For any homogeneous \(B\) of degree \(e\), put \(\ell=q\cdot d+e-n\). The twisted Euler sequence
\[
0\longrightarrow\mathcal O_P(\ell-1)
\longrightarrow\mathcal O_P(\ell)^{n+1}
\longrightarrow\Omega_P^{n-1}(q\cdot X+V(B))
\longrightarrow0
\]
is exact on global sections since \(n\ge2\). Here \(V(B)\) includes multiplicities. Thus \(\beta=-\iota_N\Omega/(F^q\cdot B)\) for a polynomial tuple \(N\) of degree \(\ell\). By (1) regularity of the error is exactly the certificate condition on \(v=N/B\). ∎

As \(U\) shrinks, the right side of (4) passes to the cohomology of \(k(X)\). On the chart where \(G\ne0\), using the reduction in (2) for \(\psi\) gives \(\rho=\rho_A\). The trace construction goes further by making the regular error zero, possibly after another restriction.

::: remark two-pole-bounds The two pole bounds

The construction bounds the pole of the primitive along \(X\) by \(q\). The bound along \(V(D)\) in [@prescribed-support] requires a separate argument.

:::

### The Čech description

::: remark cech-representatives Comparison of Čech representatives

Adjoin \(U_*=U\) to the affine cover \(\{U_i\}\) of \(P\) in [Diamond, Construction 2.1](https://arxiv.org/html/2603.29157v3#S2.SS1). Keep the original choices on all old intersections. On \(U_*\) choose the \(q\) steps of pole reduction giving \(\psi\) above. Complete the construction on the new intersections as usual. With \(d_{\mathrm{tot}}=\delta+(-1)^i\cdot d\) in Čech degree \(i\), the construction gives a logarithmic cocycle
\[
s=\omega_A-d_{\mathrm{tot}}\Theta,\qquad
\Theta^{(i)}=(-1)^i\cdot \vartheta^{(i)}\quad(0\le i<q),
\qquad \Theta_*^{(0)}=\psi .
\]
Here \(\Theta^{(i)}=0\) for \(i\ge q\). In particular \(s_*^{(0)}=\omega_1\). Write \(r=\operatorname{res}s\), so \(r_*^{(0)}=\rho\).

After restriction to \(U\), the distinguished member covers the whole space. On this cover and the induced cover of \(X^\circ\), let \(H\) vanish in Čech degree zero and act on alternating cochains of positive Čech degree by inserting the distinguished index first, so that
\[
(Ha)^{(i)}_{j_0\ldots j_i}=a^{(i+1)}_{*j_0\ldots j_i}.
\]
Expanding the Čech differential gives \(\delta H+H\delta=1-\iota e_*\), where \(e_*a=a_*^{(0)}\) and \(\iota\) restricts a single form to the cover in degree zero. Since \(H\) commutes with \(d\) and lowers Čech degree by one, the two signed de Rham terms cancel. Hence the same identity holds for \(d_{\mathrm{tot}}\). Applying it on \(X^\circ\) gives
\[
\boxed{r|_{X^\circ}-\iota\rho=d_{\mathrm{tot}}Hr.}
\]
For \(q=2\) the primitive of the difference on the original restricted cover is \((r^{(1)}_{*i},r^{(2)}_{*ij})\), the residues on double and triple intersections involving \(U_*\). Thus all the overlap terms are accounted for, leaving the single equation \(d\kappa=\rho\) on \(X^\circ\).

The same identity compares the primitives. Suppress restriction and \(\iota\). Given \(d\kappa=\rho\) and a logarithmic lift \(\gamma_0\) of \(\kappa\), put \(\widetilde s=Hs+\gamma_0\). Then \(s-d_{\mathrm{tot}}\widetilde s=\omega_1-d\gamma_0\) is regular. Applying the identity to \(\Theta\) gives
\[
\Theta+\widetilde s=\underbrace{\psi+\gamma_0}_{\beta}+d_{\mathrm{tot}}H\Theta.
\]
Conversely, for any logarithmic \(\widetilde s\) with regular error, \(\operatorname{res}\widetilde s-Hr\) is a total primitive of \(\rho\).

:::

### Which steps can be omitted?

The proof via principal parts and the Čech proof use the same local calculation. The successive quotients in the pole-order lemma are the sequences of [Diamond, §1.1](https://arxiv.org/html/2603.29157v3#S1.SS1) with the logarithmic kernel divided out. The sheaves \(\mathcal K_\ell\) introduced before [Construction 2.10](https://arxiv.org/html/2603.29157v3#S2.SS2) are \(\mathcal C_q^{n-\ell}\). Deligne's filtered comparison expresses this exactness for the whole complex. On \(U\) one can compute with global sections throughout. The analytic version of (4) holds there as well, by Cartan's theorem B.

- **From a primitive to a Čech coboundary.** Given \(\beta\), [Construction 2.8](https://arxiv.org/html/2603.29157v3#S2.SS2) subtracts a total differential from \(\beta-\Theta\) to make it logarithmic. This exhibits a primitive for the chosen \(s\). In (4) the principal part of \(\beta\) already witnesses vanishing.
- **From a Čech coboundary to a primitive.** Starting with \(\Theta+\widetilde s\), the first descent in [Construction 2.10](https://arxiv.org/html/2603.29157v3#S2.SS2) adjusts holomorphic errors so that the differential has no positive Čech degrees. The second removes the positive Čech degrees of the primitive itself. In (4) one takes principal parts at the outset and computes cohomology by global sections. These two operations replace the two descents.
- **From holomorphic to algebraic forms.** [Construction 2.14](https://arxiv.org/html/2603.29157v3#S2.SS3) reduces \(\omega_A\) algebraically by \(\alpha_1=\psi\). Starting from a holomorphic solution \(\beta_{\mathrm{hol}}\), its corrections \(\mu_h\) make \(\beta_{\mathrm{hol}}-\psi-d\mu_1\) logarithmic, proving that \(\rho\) is exact. It then constructs \(\kappa,\gamma_0\) and returns \(\psi+\gamma_0\). When the starting hypothesis is vanishing of the residue class, the cochain identity already gives \([\rho]=0\). One can pass directly from \(\alpha_1\) to the algebraic \(\kappa\) by de Rham comparison.

[Theorem 2.7](https://arxiv.org/html/2603.29157v3#S2.SS2) constructs a holomorphic ambient primitive from a total one, and the middle of Construction 2.14 uses it to recover exactness on \(X^\circ\). Formula (4) gives this exactness directly. The initial pole reduction and final logarithmic lift of Construction 2.14 suffice. Neither proof of the fixed-open criterion uses logarithmic \(E_1\)-degeneration, the result singled out in [Remark 2.5](https://arxiv.org/html/2603.29157v3#S2.SS1).

::: remark essential-singularities Holomorphic primitives with essential singularities

Even an unrestricted holomorphic primitive on \(U\setminus X\) modulo a holomorphic error on \(U\) suffices. Indeed if \(\omega_A=d\beta+h\) there, the integral over a small normal circle bundle above any \((n-1)\)-cycle in \(X^\circ\) vanishes by Stokes, since the tube bounds in \(U\) and \(dh=0\). By [Leray's residue formula](https://www.numdam.org/item/BSMF_1959__87__81_0/) applied after reduction to a simple pole, all periods of the residue vanish. Thus (4) supplies an algebraic primitive modulo regular forms even if the original \(\beta\) has essential singularities.

:::

## 1.7 Jacobian reduction and exact verification

::: theorem graded-residues Griffiths’s graded residue isomorphism

Let \(X=V(F)\subset\mathbb P^n_\mathbb C\) be smooth of degree \(d\), and put \(J(F)=(\partial_i F)_i\). For \(0\le q\le n-1\), taking residues induces an isomorphism ([Voisin, II, Theorem 6.10 and Corollary 6.12](https://doi.org/10.1017/CBO9780511615177))
\[
\bigl(\mathbb C[Z]/J(F)\bigr)_{d\cdot (q+1)-(n+1)}
\xrightarrow{\sim} \operatorname{Gr}_F^{n-1-q}H^{n-1}(X,\mathbb C)_{\mathrm{prim}}.
\]

:::

For \(q\ge1\) the reduction is explicit. If \(A=G(F)\) for a homogeneous polynomial field \(G\) of degree \(d\cdot q-n\), (1) with \(v=G/q\) leaves
\[
\omega_A-d\beta=\frac{\operatorname{div}G}{q}\cdot \frac{\Omega}{F^q}.
\]
On the principal open \(U=\mathbb P^n\setminus V(D)\) the same identity computes the reduction in (4) for every numerator. Indeed, by smoothness the partials have no common projective zero, so \(D^m\in J(F)\) for \(m\) large. Express \(A\cdot D^m\) in the ideal and divide the coefficients by \(D^m\). Iterating gives a simple pole.

Globally, membership in \(J(F)\) kills the leading Hodge piece. For an odd sextic numerator at \(q=1\), the remainder also vanishes because after averaging \(\operatorname{div}G\) is an odd constant.

::: example jacobian-remainder A nonzero remainder after Jacobian reduction

At \(q=2\) take the Fermat sextic and
\[
A=6\cdot X_0^6X_1^3X_2^2Y_0,\qquad
G=X_0X_1^3X_2^2Y_0\cdot \partial_{X_0}.
\]
The reduced numerator \(X_1^3X_2^2Y_0/2\) is nonzero modulo \((Z_0^5,\ldots,Z_5^5)\). Thus the original residue has a nonzero \((3,1)\) component.

:::

At \(q=0\) the key equation forces \(F\mid A\), hence \(A=0\) by degree. Geometrically a nonzero holomorphic top form cannot be supported on a divisor, since it remains nonzero as a logarithmic top form on a resolution of the support and logarithmic Hodge theory injects these forms into the cohomology of the complement. For the sextic the only odd constant target is zero.

## 1.8 One denominator and the normalized equations

Return to \(P=\mathbb P^n\) and abbreviate the numerator in (1) by
\[
K_q(F,A;v)=A-q\cdot v(F)+F\cdot \operatorname{div}(v).
\]

::: proposition normalized-equations Normalization over one denominator

Write \(v=N/D\) with \(D\) homogeneous, coprime to \(F\), and \(\deg N_i=\deg D+d\cdot q-n\). For \(q\ge1\) a certificate over \(D\) exists exactly when one can solve
\[
\begin{aligned}
E_1&:\quad q\cdot N(F)=A\cdot D,\\
E_2&:\quad B_D(N):=D\cdot \operatorname{div}N-N(D)\in(F^q).
\end{aligned}
\]

:::

*Proof.* We have
\[
D^2\cdot K_q(F,A;N/D)=D\cdot \bigl(A\cdot D-q\cdot N(F)\bigr)+F\cdot B_D(N).
\qquad\text{(5)}
\]
Divisibility by \(F\) first gives \(A\cdot D-q\cdot N(F)=F\cdot H\). Replacing \(N\) by \(N+H\cdot \epsilon/(d\cdot q)\) enforces \(E_1\) and leaves \(K_q\) unchanged since \(\iota_\epsilon\Omega=0\). Equation (5) now gives \(E_2\). Conversely the two equations imply the key equation, with strictness exactly when \(B_D(N)=0\). ∎

::: remark fixed-quotient The quotient in the linear system

For fixed \(D\), the quotient \(B_D(N)/F^q\) must be allowed to vary. [Section 15.1](15-computation.md#151-fixing-a-denominator-makes-the-problem-linear) uses its coefficients as unknowns in the linear system.

:::

### From a rational divergence to a certificate

::: proposition cone-pole-reduction Pole reduction on the cone

Suppose \(F\) is prime and \(q\ge1\). A rational identity \(\operatorname{div}W=A/F^{q+1}\) gives a certificate with no smoothness assumption on the projective hypersurface. No bound on the poles of \(W\) is needed.

:::

*Proof.* Work at \((F)\). A nonzero partial of \(F\) has smaller degree and hence is a unit there. Dividing its coordinate field by this partial gives a regular field \(u\) with \(u(F)=1\). If \(v=F^m\cdot W\) is regular and \(m>q\), then
\[
 m\cdot v(F)=F\cdot\operatorname{div}v-F^{m-q}\cdot A.
\]
In particular \(F\mid v(F)\). Add to \(W_i\) the correction
\[
 \frac{1}{m-1}\cdot \sum_j\partial_j
 \left(\frac{v_i\cdot u_j-u_i\cdot v_j}{F^{m-1}}\right).
\]
The corrections have zero divergence by skew symmetry. Their numerators at pole order \(m\) are \(-v_i+u_i\cdot v(F)\), so the pole drops. Iteration gives \(b=-F^q\cdot W\) regular at \((F)\) with \(q\cdot b(F)-F\cdot\operatorname{div}b=A\).

To recover homogeneity, write \(b=N/D\) and delete from \(D\) the homogeneous summands divisible by \(F\), obtaining \(D'\). Replace \(1/D\) by
\[
 \frac1{D'}\cdot \sum_{j=0}^q\left(\frac{D'-D}{D'}\right)^j.
\]
This changes \(b\) by an element of \(F^{q+1}\mathcal O_{(F)}^{n+1}\) and hence preserves the key equation modulo \(F^{q+1}\). The lowest nonzero homogeneous part of \(D'\) is a unit at \((F)\). Thus Laurent expansion under \(Z\mapsto t\cdot Z\) has regular coefficients there, also for the error divided by \(F^{q+1}\) since its polynomial numerator is divisible by that power. Taking the component of \(b\) of degree \(d\cdot q-n\) gives the required certificate. The Euler correction above then gives the normalized equations. ∎

::: remark normalization-before-homogenization Normalization before homogenizing

For \(q=1\) one can normalize before homogenizing. Once \(F\cdot W\) is regular, set \(e=\operatorname{div}(F\cdot W)\) and \(b=F\cdot(e\cdot u-W)\). Then \(b(F)=A\) and \(\operatorname{div}b=F\cdot\operatorname{div}(e\cdot u)\). For a sextic fourfold the construction in [@homogeneous-extraction] preserves both conditions under homogenization.

:::

### Euler freedom and denominator gauges

Any Euler shift \(v\mapsto v+\phi\cdot \epsilon\) of the correct degree leaves \(\beta\) unchanged. One must still require \(\phi\) to be regular along \(F=0\). For example the formally invisible field \((A/F)\cdot \epsilon\) is inadmissible if \(F\) is irreducible and \(F\nmid A\).

For a sextic denominator on a sextic fourfold at \(q=1\), there is a further freedom
\[
(D,N)\longmapsto (D+t\cdot F,N+t\cdot A\cdot \epsilon/6).
\]
It preserves \(E_1\), coprimality and the support on \(X\). Under \(E_1\), Euler's identity gives
\[
B_{D+t\cdot F}(N+t\cdot A\cdot \epsilon/6)=B_D(N)+t\cdot F\cdot (\operatorname{div}N+t\cdot A).
\]
This preserves \(E_2\) modulo \(F\) but can change the rational form and its strictness.

## 1.9 Prescribed support and pole multiplicity

Let \(X\subset P=\mathbb P^n\) be smooth, \(n\ge2\), \(1\le q\le n-1\), and let \(D\) be nonconstant, homogeneous and coprime to \(F\). Write \(D_{\mathrm{red}}\) for its squarefree part, \(R=V(D_{\mathrm{red}})\), \(U=P\setminus R\) and \(T=R|_X\). We allow singular \(R\) and nonreduced \(T\).

::: theorem prescribed-support The denominator \(D_{\mathrm{red}}^q\)

Over \(\mathbb C\) the following are equivalent.

1. \(\operatorname{Res}_X(\omega_A)\) vanishes on \(X\setminus T\).
2. There is a certificate with poles confined to \(R\).
3. There is a certificate with denominator \(D_{\mathrm{red}}^q\).

Thus \(D^q\) also suffices. The numerator can be taken over the field of definition of \(F,A,D\). On the even sextic, for odd \(A\) and even \(D\), one may impose the component parities on the field.

:::

[@fixed-open] proves \(1\Leftrightarrow2\). For \(1\Rightarrow3\) we must bound the pole order on \(R\) by \(q\).

### Bounding the order along the support

We use the pole-order complex on a possibly singular divisor \(T\) on a smooth projective variety \(X\),
\[
P^p\Omega_X^j(*T)=
\begin{cases}
\Omega_X^j((j-p+1)\cdot T)&j\ge p,\\
0&j<p .
\end{cases}
\]
The smooth-divisor comparison need not hold for \(T\). We need only the following implication.

::: lemma pole-bound Pole bound along a singular divisor

If \(c\in\mathbb H^m(X,\sigma_{\ge p}\Omega_X^\bullet)\) restricts to zero in \(H^m(X\setminus T,\mathbb C)\), its image in \(\mathbb H^m(X,P^p\Omega_X^\bullet(*T))\) is zero.

:::

*Proof.* Take a projective log resolution \(\pi:\widetilde X\to X\) that is an isomorphism off \(T\), and set \(E=(\pi^*T)_{\mathrm{red}}\). The pullback of \(c\) maps to zero in
\[
\mathbb H^m(\widetilde X,\sigma_{\ge p}\Omega_{\widetilde X}^\bullet(\log E)).
\]
Indeed this group injects into the cohomology of the complement by logarithmic \(E_1\)-degeneration [Deligne, Proposition 3.1.8 and Corollaire 3.2.13](https://www.numdam.org/item/PMIHES_1971__40__5_0/). Hence it also maps to zero in the pole-order complex for \(\pi^*T\), which contains the truncated logarithmic complex.

It remains to check that the pullback from the pole-order complex of \(T\) to that of \(\pi^*T\) is injective on hypercohomology. Use smooth Dolbeault resolutions on both spaces. Push smooth forms on \(\widetilde X\) down as currents on \(X\). Currents give a second fine resolution of each twisted sheaf on \(X\) by the [Dolbeault lemma for currents](https://arxiv.org/abs/alg-geom/9410022) (Demailly, §1.C). Explicitly, in column \(j\) put \(a=j-p+1\) and take a local equation \(g\) of \(T\). The pushforward and the horizontal differential downstairs are
\[
\begin{aligned}
S\otimes(\pi^*g)^{-a}&\longmapsto\pi_*S\otimes g^{-a},\\
L\otimes g^{-a}&\longmapsto
  (g\cdot \partial L-a\cdot \partial g\wedge L)\otimes g^{-a-1}.
\end{aligned}
\]
The powers here denote frames of line bundles. The projection formula makes the first map independent of the frame and intertwines the two horizontal differentials. Pushforward also commutes with \(\bar\partial\). Since \(\pi\) has degree one, \(\pi_*\pi^*\) on smooth forms is their inclusion into currents. This gives the required left inverse on hypercohomology. ∎

*Proof of [@prescribed-support], \(1\Rightarrow3\).* Work with holomorphic forms on \(P\). Put \(p=n-q\) and \(a_j=j-p+1\). Impose both pole bounds by taking principal parts along \(X\) in the complex
\[
\mathcal K^j=
\Omega_P^j(a_j\cdot (X+R))/\Omega_P^j(a_j\cdot R)
\quad (j\ge p),\qquad \mathcal K^j=0\quad(j<p).
\]
The differential raises each order by at most one. The subcomplex of forms logarithmic along \(X\) after clearing the allowed poles on \(R\) is
\[
\Omega_P^j(\log X)(a_j\cdot R)/\Omega_P^j(a_j\cdot R)
 \ \xrightarrow[\ \operatorname{res}\ ]{\sim}\ \Omega_X^{j-1}(a_j\cdot T).
\]
This is \(P^{p-1}\Omega_X^\bullet(*T)\) placed one degree higher. Indeed for a local equation \(g\) of \(R\) and \(\lambda\) logarithmic along \(X\), the residue of \(g^{-a_j}\cdot \lambda\) is \((g|_X)^{-a_j}\cdot \operatorname{res}\lambda\). Differentiating by the product rule on both sides gives the same result.

By [@pole-order], \(\omega_A\) is represented in \(P^p\Omega_P^\bullet(*X)\) by a logarithmic cocycle. Its image in \(\mathbb H^n(P,\mathcal K^\bullet)\) therefore comes from the image of its truncated residue
\[
c\in\mathbb H^{n-1}(X,\sigma_{\ge p-1}\Omega_X^\bullet)
\]
in the subcomplex just displayed. By hypothesis and [@pole-bound] this image vanishes.

Both twists in the definition of \(\mathcal K^j\) are positive, so Bott vanishing makes every term acyclic and the quotient surjective on global sections. Thus the vanishing class gives a global primitive in \(\mathcal K^{n-1}\), which lifts to
\[
\beta\in H^0(P,\Omega_P^{n-1}(q\cdot X+q\cdot R)).
\]
This section is algebraic by projectivity. We have \(\omega_A-d\beta\) regular off \(R\), so the Euler sequence in the proof of [@fixed-open] gives the desired field over \(D_{\mathrm{red}}^q\). The exponent \(q\) is exactly \(a_{n-1}\), the twist in the degree of the primitive.

The implication \(3\Rightarrow2\) is immediate. Averaging preserves the denominator \(D_{\mathrm{red}}^q\) for even \(D\), since \(\tau^*D_{\mathrm{red}}=\pm D_{\mathrm{red}}\). With denominator \(D^q\) the numerator has the field's parities. Finally the fixed-denominator system is linear over the field of definition, so consistency descends by elimination. ∎

::: remark fixed-strictness Strictness on the prescribed open

On this fixed \(U\), the regular error \(h=\omega_A-d\beta\) has a class in \(H^n_{\mathrm{dR}}(U)\). Its vanishing is exactly what permits a correction of \(\beta\) by a regular form on \(U\) to obtain a strict primitive. The construction in [@generic-residue] can shrink \(U\). See [§15.3](15-computation.md#the-regular-error-and-its-cohomological-obstruction) for the effect on denominators.

:::

Every effective divisor on the sextic fourfold is cut out by an ambient polynomial, by Lefschetz for the Picard group and \(H^1(\mathbb P^5,\mathcal O(e-6))=0\). A stable support admits an even equation by replacing \(D\) by \(D\cdot \tau^*D\). The theorem bounds multiplicities on that support. It gives no bound on its degree.

For \(1\le q<n-1\), the pairs \((A,q)\) and \((F\cdot A,q+1)\) define the same form and have the same possible supports. Explicitly \(K_{q+1}(F,F\cdot A;F\cdot v)=F\cdot K_q(F,A;v)\). The reverse implication with support fixed follows from (4).

::: remark smooth-support-obstruction Smooth components

On a smooth sextic fourfold, [@singular-supports] rules out every power of \(D\) for a nonzero primitive residue if each irreducible component of \(T_{\mathrm{red}}\) is smooth.

:::

### Why the square can be necessary

For \(q=1\), failure of the full linear system over \(D\) excludes every power of \(D\). For \(q=2\) the test uses \(D^2\).

::: example necessary-square The Fermat sextic at \(q=2\)

Take
\[
D=\sum_i X_i^6,\qquad E=\sum_i Y_i^6,\qquad F=D+E,\qquad
A=X_0^3X_1^3X_2^3Y_0Y_1Y_2 .
\]
The class has nonzero \((2,2)\) component since \(A\notin J(F)\). With \(\epsilon_X,\epsilon_Y\) the block Euler fields, \(N_2=A\cdot (F\cdot \epsilon_X-D\cdot \epsilon_Y)/12\) gives a strict certificate over \(D^2\). Indeed
\[
2\cdot N_2(F)=A\cdot D^2,\qquad \operatorname{div}N_2=A\cdot F,\qquad N_2(D^2)=A\cdot F\cdot D^2.
\]
Over \(D\), normalize and project onto the character of \(A\) under the six independent sixth-root scalings. This preserves the equations since \(D,F\) are invariant. The exponents in \(N_i\) must be congruent modulo six to \((3,3,3,1,1,1)+e_i\). These least residues already sum to the required degree thirteen. Hence \(N_i=c_i\cdot A\cdot Z_i\), and \(E_1\) forces \(N=A\cdot \epsilon_X/12\). But \(B_D(N)=A\cdot D/2\) is not divisible even by \(F\).

:::

## 1.10 Combining certificates and descending coefficients

For fixed \(F,q\) the equation is linear in \((A,v)\). If \(D^2\cdot K_q(F,A;N/D)=F^{q+1}\cdot Q\), write the cleared certificate as \((D,N,Q)\). For targets \(A,B\) addition takes the form
\[
(D,N,Q),\ (E,M,R)\longmapsto
(D\cdot E,E\cdot N+D\cdot M,E^2\cdot Q+D^2\cdot R).
\]
Thus one can use different supporting divisors for different summands.

::: proposition coefficient-descent Coefficient descent

A complex certificate for data over \(k\subseteq\mathbb C\) gives a certificate over \(k\), possibly with a different denominator.

:::

*Proof.* For a finite extension \(K/k\), take \(\operatorname{Tr}_{K/k}(v)/[K:k]\). Differentiation commutes with each embedding over \(k\), and the norm of the denominator clears the trace and remains coprime to \(F\). Its degree before cancellation is \([K:k]\cdot \deg D\).

In general fix the denominator degree. The cleared identity is a finite polynomial system in the coefficients of \(D,N,Q\). Coprimality is open. Indeed pairs of nonzero forms of fixed degrees sharing a factor of a given positive degree form a closed locus in the product of projective spaces, by properness of the multiplication maps. A nonempty locally closed set over \(k\) has a point over a finite extension. Apply the trace argument. ∎

More generally, for a finite extension \(K/k\), if \(c_j\in K\) are linearly independent over \(k\) and \(v\) serves \(\sum_j c_j\cdot A_j\) with \(A_j\) over \(k\), choose \(p_i\in K\) with \(\operatorname{Tr}_{K/k}(p_i\cdot c_j)=\delta_{ij}\) by nondegeneracy of the trace pairing. Then \(\operatorname{Tr}_{K/k}(p_i\cdot v)\) serves \(A_i\).

::: lemma diagonal-symmetry Averaging under diagonal symmetries

Let a finite group act by \(\gamma:Z_i\mapsto\gamma_i\cdot Z_i\) with \(F\circ\gamma=\mu_\gamma\cdot F\) and \(A\circ\gamma=\nu_\gamma\cdot A\). The chain rule gives
\[
(T_\gamma v)_i=\frac{\mu_\gamma}{\nu_\gamma\cdot \gamma_i}\cdot v_i\circ\gamma,\qquad
K_q(F,A;T_\gamma v)=\frac{K_q(F,A;v)\circ\gamma}{\nu_\gamma}.
\]
Averaging projects onto the desired character. The product of the conjugate denominators clears the average, so the degree may grow. In each nonzero averaged component the coprime numerator and denominator are eigenvectors, since the transformed reduced fraction is unique up to a common scalar. Their characters have ratio \(\nu_\gamma\cdot \gamma_i/\mu_\gamma\).

:::

For a sextic containing all six pure powers let \(L(F)\subset\mathbb Z^6\) be generated by differences of exponents of its monomials. Over \(\mathbb C\) the diagonal substitutions preserving \(F\) up to scalar are exactly the characters of \(\mathbb Z^6/L(F)\). Modulo scalars they form a finite group, since the six \(\gamma_i^6\) agree. Within one degree two monomials have the same character exactly when their exponents differ by \(L(F)\). For a full-support even sextic this lattice consists of all vectors of total sum zero and even \(Y\)-sum. Indeed one may transfer a unit within either block and two units between blocks, and these differences generate the stated lattice. All odd targets of a fixed degree then lie in a single coset.

## 1.11 Pencils and specialization

Assume \(X=V(F)\subset\mathbb P^n_k\) is smooth with \(n\ge2\), \(d\ge2\). A certificate on a generic hyperplane section lifts to the original hypersurface. In a family of equations a generic certificate specializes to any smooth member.

### Certificates on a pencil

Write \(Z=(x,s,t)\) with \(x=(x_0,\ldots,x_{n-2})\) and put \(F_\lambda=F(x,s,\lambda\cdot s)\), \(A_\lambda=A(x,s,\lambda\cdot s)\). On \(x_0=1\) we have \(ds\wedge dt=s\,ds\wedge d\lambda\). Thus the volume form supplies a factor \(s\) in the numerator of the section.

::: lemma pencil-lift Lifting a certificate from a pencil

Given a certificate \(w\) for \((F_\lambda,q,s\cdot A_\lambda)\) over \(k(\lambda)\), substitute \(\lambda=t/s\) and put
\[
v=\frac1s\cdot \bigl(w_0,\ldots,w_{n-1},(t/s)\cdot w_{n-1}\bigr).
\]
Then \(v\) is a certificate for \((F,q,A)\), with
\[
K_q(F,A;v)=s^{-1}\cdot K_q(F_\lambda,s\cdot A_\lambda;w)
\]
after substitution.

:::

*Proof.* The field \(V=s\cdot v\) annihilates \(t/s\). Hence \(V(F)=w(F_\lambda)\) and \(\operatorname{div}V=\operatorname{div}w+w_{n-1}/s\) by the chain rule. Dividing by \(s\) cancels the extra divergence term and lowers the component degree from \(d\cdot q-n+1\) to \(d\cdot q-n\).

For coprimality, identify
\[
k[x,s,t,1/s]=k[x,s,\lambda,1/s].
\]
The prime \((F)\) survives inversion of \(s\) and all nonzero polynomials in \(\lambda\). Indeed the absolutely irreducible \(F\) of degree at least two divides no nonzero binary form in \(s,t\). After these inversions its ideal is \((F_\lambda)\). Thus substitution sends every denominator coprime to \(F_\lambda\) to a unit in \(k[x,s,t]_{(F)}\). This applies also to the quotient by \(F_\lambda^{q+1}\). ∎

::: corollary pencil-residue One residue on a pencil

Suppose \(n\ge3\), \(1\le q\le n-2\) and \(\lambda_0\in\mathbb C\) is transcendental over \(k\). If the section \(V(F_{\lambda_0})\) is smooth and its residue with numerator \(s\cdot A_{\lambda_0}\) at \(q\) is supported on a divisor, then \((F,q,A)\) has a certificate.

:::

*Proof.* Apply [@generic-residue] to the section and use [@coefficient-descent] to descend coefficients to \(k(\lambda_0)\). Transport the certificate by \(\lambda_0\mapsto\lambda\) and apply [@pencil-lift]. ∎

::: remark pencil-derivative Relative exactness

For a smooth geometrically integral generic section, this realizes the case \([\omega]=0\) of [@fibration-certificates]. A nonzero relative class can still be a derivative in \(\lambda\).

:::

### Testing exactness on a pencil

[@pencil-lift] asks for exactness with the parameter held fixed. There are two useful tests for this hypothesis. The first uses coefficient extraction after reduction at a prime. The second uses the variation of the projective residue. Both allow arbitrary poles in the primitive.

Let \(K\) be a number field with a place over a prime \(p\). Normalize the valuation by \(v(p)=1\) and use its Gauss extension to rational functions. A list of coefficient parameters may be adjoined to \(K\). For independent variables \(z=(z_1,\ldots,z_r)\) and \(N=p^n\), write
\[
 g(z)=\sum_{0\le a_i<N} z^a\cdot g_a(z^N),\qquad
 \Lambda_N(g)=g_{(N-1,\ldots,N-1)} .
\]
Only the spatial variables are replaced by their powers. The coefficient functions are written in the original variable names after extraction.

Every coefficient projection is valuation nondecreasing. Indeed, scale the coefficients to minimum valuation zero. The residue monomials are still linearly independent over the rational functions in \(z^N\), as one sees by clearing denominators. Thus integral elements project to integral elements, and the projections commute with reduction. The identity \(\Lambda_{M\cdot N}=\Lambda_M\Lambda_N\) follows by expanding each coefficient again.

::: lemma coefficient-extraction Coefficient extraction

If \(g=\sum_i\partial_i W_i\), then
\[
 v(\Lambda_{p^n}g)\ge n+\min_i v(W_i).
\]

:::

*Proof.* For \(\partial_i W_i\) only the term with \(a_i=0\) and \(a_j=N-1\) for \(j\ne i\) contributes. Its contribution is \(N\cdot \partial_i(W_i)_a\). Differentiation preserves the valuation ring by the quotient rule. ∎

In particular, if \(g\) is integral and \(g\,dz_1\wedge\cdots\wedge dz_r\) is rationally exact, the reduction of \(g\) is killed by some iterate of \(\mathcal C=\Lambda_p\). The primitive need not have good reduction. For data over \(K\) this applies also to primitives over complex constants. Clear the finitely many coefficient identities, keeping one coefficient of each denominator nonzero, and specialize to a finite extension of \(K\). Extend the chosen place to this field. A single extraction would not suffice, as \(z^{p-1}\,dz=d(z^p/p)\) illustrates.

On polynomials in characteristic \(p\), \(\mathcal C\) retains the terms with all exponents \(p-1\bmod p\) and replaces each exponent by its integer quotient by \(p\). We keep coefficients fixed, so this is the coefficient form of Cartier extraction, before undoing Frobenius on constants. In particular \(\mathcal C(B^p\cdot A)=B\cdot \mathcal C(A)\) for \(B\) over \(\mathbb F_p\).

::: proposition hypersurface-pencils A finite test on hypersurface pencils

Let \(m\ge1\), and let \(f,S\) be homogeneous of degrees \(d,m\cdot d-r-1\) in \(r+1\) variables. Consider the relative form \(S\cdot \Omega/f^m\) on \(\mathbb P^r\). Suppose the coefficients are integral at the chosen place with reductions in \(\mathbb F_p\), \(f\ne0\) there, and \(p\ge m\). Put \(e=d-r-1\). Assume \(e\ge0\). Take the vector space of degree-\(e\) forms and define, using the reduced polynomials,
\[
 b=\mathcal C(S\cdot f^{p-m}),\qquad M(B)=\mathcal C(B\cdot f^{p-1}).
\]
If \(M^{\binom{e+r}{r}}b\ne0\), rational exactness in characteristic zero is impossible.

:::

*Proof.* Extraction can be made in all homogeneous variables. Total degree forces the missing congruence on any affine chart, and the resulting degree is \(e\). The successive extracted coefficients on that chart have denominator \(f\) and numerators \(b,Mb,M^2b,\ldots\). By [@coefficient-extraction], exactness would force one of these numerators to vanish. The kernels of the powers of \(M\) stabilize by step \(\binom{e+r}{r}\), the dimension of the space of degree-\(e\) forms. ∎

For \(e=0\) the test requires just two nonzero coefficients at \(z_0^{p-1}\cdots z_r^{p-1}\).

For a parameter \(s\), one may first specialize in characteristic zero wherever the displayed rational form is regular in \(s\) as a function-field element. Indeed, take the constant Laurent coefficient of a putative relative primitive in \(s-s_0\). The relative derivatives act coefficientwise. Apply the test when the specialized data admit a reduction as above. When the generic equation is integral, [@lifting-primitive] identifies this question with exactness of the generic residue. Nonvanishing in the fiber still permits the relative class to be a derivative along the base.

::: proposition all-pencils Obstruction for all pencils through a hyperplane

Take \(e=1\), \(n=r+1\) and \(m=q+1\). Let \(F,A\) be defined over a number field. Fix a hyperplane \(H\) over the same field and write each pencil through it as \(z_{r+1}=h(z)+s\cdot L(z)\), with \(H\) the member at zero and \(L\ne0\). Here \(h,L\) are linear forms in \(z_0,\ldots,z_r\). Put \(f=F|_H\), \(A_0=A|_H\). The volume factor gives numerator \(L\cdot A_0\) at zero. In addition to \(M\), form the linear map
\[
 B(L)=\mathcal C(L\cdot A_0\cdot f^{p-m}).
\]
Assume the reduction hypotheses of [@hypersurface-pencils] for \(f,A_0\). If \(M\) and \(B\) are invertible, the relative ambient form on every pencil through \(H\) is nonexact, even with complex coefficients.

:::

*Proof.* Specialize at zero. Descend the primitive and \(L\) together to a finite extension of the field of definition, keeping \(L\ne0\). Scale them by the same constant to give \(L\) minimum coefficient valuation zero. The successive numerators \(M^{j-1}B(\bar L)\) for \(j\ge1\) are all nonzero, contradicting [@coefficient-extraction]. ∎

If one hyperplane passes this test, the conclusion holds for every pencil through a very general hyperplane. Indeed, take the coefficients of \(h\) algebraically independent over the field of definition. A relation modulo exact forms between the forms with numerators \(z_i\cdot A_0\) descends to the rational function field in these coefficients. Normalize one coefficient of the relation to 1, descend to a finite extension and take normalized trace. Specialize the coefficients of \(h\) one at a time to the tested values. At each step give the relation minimum order zero by scaling it and its primitive by the same parameter power. Constant Laurent coefficients then give a nonzero relation on the tested hyperplane, a contradiction.

::: proposition sextic-valuations Valuations for even sextics

On the chart \(X_0=1\), take \(F\) of degree at most six, even in the three \(Y\)'s, and \(A\) of degree at most \(6\cdot (m-1)\), odd in the \(Y\)'s, with \(m\ge2\). Take \(p\)-integral rational coefficients with \(v(F)=0\). Then
\[
 v(\Lambda_{p^n}(A/F^m))\ \ge\
 \begin{cases}
 n-m+2 & p\text{ odd},\\
 n-m+1 & p=2.
 \end{cases}
\]
Thus the necessary linear growth of valuations holds on the original chart independently of exactness.

:::

*Proof.* Set \(L=\lceil m/p\rceil\), \(G=(F(z)^p-F(z^p))/p\), and expand in the completion for the Gauss valuation. One extraction gives
\[
 \Lambda_p(A/F^m)=
 \sum_{j\ge0}(-p)^j\cdot \binom{L+j-1}{j}
 \frac{\Lambda_p(A\cdot F^{p\cdot L-m}\cdot G^j)}{F^{L+j}}.
\]
The numerator before projection has degree at most \(6\cdot p\cdot (L+j)-6\). Extraction in five variables leaves degree at most \(6\cdot (L+j-1)\). For odd \(p\), odd \(Y\)-parity survives, so no pole-one term occurs. For \(p=2\) a pole-one numerator is constant and its next extraction vanishes exactly, since \(1/F\) is even under simultaneous negation of the three \(Y\)'s while the selected basis monomial is odd.

Along a nonzero path of \(n\) extractions let \(m_0=m\) and \(m_{i+1}=\lceil m_i/p\rceil+j_i\). Every input \(m_i\) is at least two. Its contribution to the valuation is at least \(j_i\ge1+m_{i+1}-m_i\). Summing gives \(n+m_n-m\), with \(m_n\ge2\) at odd primes and \(m_n\ge1\) at two. The projections are continuous, and truncation at any fixed valuation makes the expansions finite. ∎

A complementary test uses the bottom Hodge component.

::: proposition relative-residue-test Differentiating the relative residue

Let \(f_s\) define a one-parameter family of degree-\(d\) hypersurfaces in \(\mathbb P^r\) with smooth generic member, \(r\ge2\) and \(d\ge2\). Let \(\deg S_s=m\cdot d-r-1\) with \(1\le m\le r\). If the residue of \(S_s\cdot \Omega/f_s^m\) is exact at the generic point over the parameter field, then
\[
 S_s\cdot (\partial_s f_s)^{r-m}=0
 \quad\text{in the Jacobian ring of } f_s .
\]

:::

*Proof.* Lift \(\partial_s\) to the function field of the family. Lie differentiation along this lift commutes with exterior differentiation on relative forms and computes the Gauss–Manin derivative on their classes. Changing the lift adds a vertical Lie derivative, which is exact on closed forms by Cartan’s formula. Thus restriction to the generic point is horizontal. The \((r-m)\)-th derivative must therefore vanish there too. Spread the rational primitive of the derivative over an open set of the parameter line. On a general complex member the resulting projective class is supported on a divisor and so has zero component of type \((0,r-1)\). By [@graded-residues], the last graded piece of primitive cohomology is represented by the pole of order \(r\) modulo Jacobian numerators. Only the derivatives falling on the denominator at every step reach this order. Their numerator is the stated product times \((-1)^{r-m}\cdot m\cdot (m+1)\cdots(r-1)\). ∎

### Specialization

The issue in specializing an exact form is that its primitive may have a pole in the parameter. The following observation applies to both ordinary and twisted differentiation.

::: lemma specialize-operators Specialization of commuting operators

Let \(\mathcal O\) be a discrete valuation ring containing \(\mathbb Q\), with uniformizer \(\pi\) and fraction field \(L\). Suppose \(\nabla_i\) and \(\nabla_\pi\) are additive operators on \(L\) preserving \(\mathcal O\), with \(\nabla_i\nabla_\pi=\nabla_\pi\nabla_i\) and
\[
\nabla_i(\pi\cdot f)=\pi\cdot \nabla_i f,\qquad
\nabla_\pi(\pi\cdot f)=f+\pi\cdot \nabla_\pi f.
\]
If \(y\in\mathcal O\) equals \(\sum_i\nabla_i w_i\) over \(L\), then its reduction equals \(\sum_i\bar\nabla_i b_i\) over the residue field.

:::

*Proof.* Choose \(m\ge0\) so that \(\pi^m\cdot w_i\) are regular. Then
\[
\sum_i\nabla_i\left(\frac{\nabla_\pi^m(\pi^m\cdot w_i)}{m!}\right)
=\frac{\nabla_\pi^m(\pi^m\cdot y)}{m!}\equiv y\pmod\pi .
\]
The last congruence follows by iterating the two-term rule. Reduce the expressions in parentheses to obtain the \(b_i\). ∎

::: proposition specialize-forms Specialization of top forms

Let an integral variety \(\mathcal X\) dominate a smooth curve \(C/k\), with \(c\in C(k)\) and local parameter \(\pi\). Suppose the local ring at the generic point of a fiber component \(X_c\) is a discrete valuation ring with uniformizer \(\pi\). Choose \(x_1,\ldots,x_r\) regular there reducing to a transcendence basis of \(k(X_c)/k\). If \(y\,dx_1\wedge\cdots\wedge dx_r\) with \(y\) regular there is exact over \(k(C)\) on the generic fiber, its restriction is exact over \(k\) on \(X_c\).

:::

*Proof.* The local ring is essentially smooth over \(k\) by regularity in characteristic zero. The cotangent sequence at its closed point shows that \(d\pi,dx_1,\ldots,dx_r\) generate its differentials over \(k\). They form a basis since the rank is \(r+1\). The dual derivations preserve the ring and commute, as their commutators vanish on the transcendence basis. The \(\partial_{x_i}\) kill \(k(C)\), which is algebraic over \(k(\pi)\), and reduce to the coordinate derivations of \(k(X_c)\). Relative exactness says \(y=\sum_i\partial_{x_i}w_i\). Apply the lemma with \(\partial_\pi\). ∎

::: theorem certificate-specialization Specialization of certificates over a curve

Let \(c\in C(k)\) on a smooth integral curve \(C/k\). Suppose the coefficients of \(F,A\) are regular on \(C\), with \(1\le q\le n-1\) and \(V(F_c)\) smooth. A certificate over \(k(C)\) gives a certificate for \((F_c,q,A_c)\) over \(k\).

:::

*Proof.* Choose coordinates with \(\partial_nF_c\) nonzero at the generic point of \(V(F_c)\). The hypersurface family is smooth near this fiber, and the remaining affine coordinates supply the transcendence basis above. Formula (2) is regular at that point and specializes to the generic residue formula for \(F_c,A_c\). The generic certificate makes the form exact. Apply [@specialize-forms] and then [@generic-residue] on the special fiber. ∎

::: corollary family-specialization Specialization over an integral base

For coefficients regular on an integral variety \(B/k\), a certificate over \(k(B)\) gives a certificate over \(k\) at every \(b\in B(k)\) with \(V(F_b)\) smooth. A certificate at a complex point lying on no proper closed subvariety defined over \(k\) suffices.

:::

*Proof.* The generic certificate spreads out over a dense open, by clearing denominators and openness of coprimality. Over an algebraic closure choose a component through \(b\) and an integral curve through \(b\) meeting that open, unless \(b\) is already in it. Apply [@certificate-specialization] on the normalization and descend coefficients. For the last assertion, evaluation embeds \(k(B)\) in \(\mathbb C\), so [@coefficient-descent] applies to the given point. ∎

### Specialization of invariant support

::: corollary invariant-specialization Support for a finite group of symmetries

Let \(B\) be geometrically integral over \(k\subset\mathbb C\). Suppose a finite group \(G\subset\mathrm{GL}_6(k)\) fixes a family of sextic equations \(F_b\) with coefficients regular on \(B\), and each \(X_b=V(F_b)\) is smooth. If \(H^4(X_b,\mathbb Q)^G\) is divisor-supported at a complex point \(b\) generic over \(k\), it is divisor-supported at every complex member.

:::

*Proof.* In [@pole-three-reduction], replace the odd monomials by the averages
\[
 A_G(Z)=\frac{1}{|G|}\cdot \sum_{g\in G}\det(g)\cdot A(gZ)
\]
of all degree-twelve monomials \(A\). Indeed \(g^*\Omega=\det(g)\cdot\Omega\), so these residues span the invariant primitive part of \(F^2\), and the same conjugation argument applies. Each \(A_G\) is defined over \(k\) independently of the member. By [@coefficient-descent], the certificate at \(b\) for each target descends to \(k(B)\). Extend to \(\mathbb C(B)\) and apply [@family-specialization] to each target. ∎

### Twisted divergence and singular specialization

A rational top form on a cyclic cover can be integrated one character at a time. Let \(M\) be a finite extension of \(K(z_1,\ldots,z_r)\), with the extended coordinate derivations, and choose \(H\in M^\times\) and \(\alpha=a/m\in\mathbb Q\) with \(m>0\). In the finite étale \(M\)-algebra \(u^m=H\), the summand \(u^{-a}M\) is preserved by differentiation. Indeed
\[
d(u^{-a}\cdot f)=u^{-a}\cdot \nabla_{H,\alpha} f,\qquad
\nabla_{H,\alpha}=d-\alpha\cdot d\log H\wedge .
\]
The direct sum over a complete set of exponents modulo \(m\) holds for differentials in every degree, even if the algebra is disconnected. Thus \(u^{-a}\cdot y\,dz_1\wedge\cdots\wedge dz_r\) is exact over \(K\) if and only if \(y\) is a **twisted divergence**
\[
\mathcal D_{H,\alpha}(W)=\sum_i\nabla_{H,\alpha,\partial_i}W_i
=\operatorname{div} W-\frac{\alpha}{H}\cdot W(H).
\]
Here \(\nabla_{H,\alpha,D}f=Df-\alpha\cdot D(H)\cdot f/H\). Flatness follows from \(d(d\log H)=0\). In particular coefficient derivations fixing the coordinates act on the quotient \(M/\operatorname{im}\mathcal D_{H,\alpha}\) by these operators. Multiplication by \(H^s\) intertwines twists \(\alpha-s\) and \(\alpha\) for every integer \(s\). For \(b\in M^\times\), changing \(H\) by an \(m\)-th power gives \(\nabla_{H\cdot b^m,a/m}(b^a\cdot f)=b^a\cdot \nabla_{H,a/m}f\). For the strict ambient equation the twist is the integer \(q\) and \(y=-A/F\). The homogeneity and regularity of \(W\) along \(F=0\) are additional requirements there.

::: definition pole-symbols Pole symbols

For polynomial \(H\) over a ring \(R\), let \(\mathcal S(R,H)\) be generated by symbols \(\langle P,j\rangle\), linear in \(P\in R[z]\), \(j\ge0\), subject to
\[
\langle Q\cdot \partial_iH,j+1\rangle=\langle\partial_iQ,j\rangle .
\]

:::

A coefficient derivation acts by \(\langle DP,j\rangle-\langle P\cdot D(H),j+1\rangle\). Applying this rule to a relation gives the relation for \(DQ\) at \(j\) minus that for \(Q\cdot D(H)\) at \(j+1\). Over a field \(K\) of characteristic zero with \(H\ne0\), choose the normalization \(s\in\mathbb Z\) and put \(\lambda=\alpha-s\). The map
\[
\rho_{\alpha,s}:\mathcal S(K,H)\longrightarrow M/\operatorname{im}\mathcal D_{H,\alpha},
\qquad
\langle P,j\rangle\longmapsto [(\lambda)_j\cdot P\cdot H^{s-j}],
\quad (\lambda)_j=\prod_{i=0}^{j-1}(\lambda+i)
\]
respects the relations and commutes with coefficient differentiation. Both assertions follow by applying \(\nabla_{H,\alpha,D}\) to the displayed representative, first with a spatial derivative, then with a coefficient derivative. The octic normalization is \((\alpha,s)=(1/2,0)\), and the cubic-cover normalization is \((5/3,1)\).

For a finite-dimensional space of symbols stable under the coefficient connection, the kernel of this map on that space is a differential submodule. It measures which of the chosen symbols admit rational primitives. To identify such a kernel with geometric coniveau one needs a comparison with a projective cohomology space and its restriction to the generic point. In particular a relation already present in a presentation of cohomology supplies no nonzero supported class.

::: theorem singular-specialization Singular specialization of twisted divergences

Let \(B\) be a field of characteristic zero with commuting derivations \(D_1,\ldots,D_r\), let \(L=\operatorname{Frac}(B[s])\) carry the coefficientwise derivations \(D_i\) and \(\partial_s\), and fix \(\alpha\in\mathbb Q\). Suppose \(H(s)\in B[s]\) and \(y(s)\in L\) are regular at \(s=0\) with \(H(0)=h\ne0\) and \(y(0)=b\). If \(y(s)\in\operatorname{im}\mathcal D_{H(s),\alpha}\) over \(L\), then \(b\in\operatorname{im}\mathcal D_{h,\alpha}\) over \(B\), with no smoothness or squarefreeness assumption on \(h\).

:::

*Proof.* Use [@specialize-operators] in \(B[s]_{(s)}\) with \(\pi=s\) and
\[
\nabla_i=D_i-\alpha\cdot \frac{D_iH}{H},\qquad
\nabla_s=\partial_s-\alpha\cdot \frac{\partial_s H}{H}.
\]
The operators preserve the local ring since \(H\) is a unit. Flatness gives commutation, and the product rules in the lemma hold since \(D_i s=0\). The reductions of the \(\nabla_i\) are the operators for \(h\). ∎
