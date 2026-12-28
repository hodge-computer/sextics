# 4. Algebraic constructions and residue transport

[Previous: fibrations](03-fibrations.md) · [Contents](README.md) · [Next: variation of support](05-variation.md)

A transport identity relates rational primitives on different equations. A change of variables converts \(F\) into an equation with accessible geometry; a rational field on that equation is pulled back by cofactors. Its Jacobian determines the target. Algebraic cycle classes can then prove that the resulting targets span the required space.

The basic operation is cofactor transport ([@cofactor-transport]). We first work at \(q=1\). An Euler-normalized strict certificate satisfies \(v(F)=A\) and \(\operatorname{div} v=0\). After writing \(v=N/D\), these are \(N(F)=A\cdot D\) and \(D\cdot \operatorname{div} N-N(D)=0\). The residue constructions in §§4.9–4.11 also permit a nonzero quotient in the cleared certificate equation. Every construction requires the homogeneity, involution parity, and denominator legality of [Chapter 1](01-support-and-certificates.md). Finite sums and normalized field traces preserve the identities.

## 4.1 Cofactor transport

::: lemma cofactor-transport Cofactor identities

Let \(\Phi\) be a rational map between affine spaces of the same dimension. Put \(J=d\Phi \) and \(\Delta =\operatorname{det} J\). Given a rational field \(w\) on the target, put \(V=\operatorname{adj}(J)\cdot w(\Phi)\). For any rational function \(G\) on the target, wherever the compositions are defined,

\[
\begin{gathered}
V(G(\Phi )) = \Delta\cdot w(G)(\Phi ),\\
\operatorname{div} V = \Delta\cdot (\operatorname{div} w)(\Phi ).
\end{gathered}
\]

:::

*Proof.* Let \(\Theta \) and \(\Theta _t\) denote the source and target volume forms. Expansion by minors gives \(\Phi^{*}(\iota _w\Theta _t)=\iota _V\Theta \). Taking exterior derivatives gives \(\operatorname{div} V=\Delta\cdot (\operatorname{div} w)(\Phi )\). Independently, \(J\cdot\operatorname{adj}(J)=\Delta\cdot I\) and the chain rule give the identity on \(G\). This argument uses polynomial identities among derivatives and therefore remains valid for rational \(\Phi \) on its domain. Every coordinate is differentiated, including parameters written as ratios. Thus a divergence-free field serving \(B\) downstairs serves \(\Delta\cdot B(\Phi )\) upstairs. The determinant is the transformation law for the differential-form density.

::: proposition spectral-transport A spectral condition for polynomial transport

Let \(\Phi\) be polynomial. Give \(\Phi _{i}\) positive degrees \(m_{i}\), let \(G\) have weighted degree six, and let \(w\) be a polynomial derivation of weighted degree zero. Choose a polynomial density \(b\) of weight \(12-\sum m_{i}\). Suppose, for constants \(\mu ,\nu \),

\[
\begin{gathered}
D_{0} = w(G),\\
w(D_{0}) = (\mu +\nu )\cdot D_{0}-\mu\cdot\nu\cdot G,\\
\operatorname{div}(b\cdot w) = (\mu +\nu )\cdot b.
\end{gathered}
\]

Then

\[
\begin{gathered}
F = G(\Phi ),       A = b(\Phi )\cdot\Delta,\\
D = D_{0}(\Phi ),     N = \operatorname{adj}(d\Phi )\cdot(b\cdot w)(\Phi ),\\
N(F) = A\cdot D,\\
D\cdot \operatorname{div} N-N(D) = \mu\cdot\nu\cdot A\cdot F.
\end{gathered}
\]

:::

*Proof.* By [@cofactor-transport] we obtain \(N(F)=\Delta\cdot b(\Phi )\cdot w(G)(\Phi )=A\cdot D, \operatorname{div} N=(\mu +\nu )\cdot A\), and \(N(D)=A\cdot((\mu +\nu )\cdot D-\mu\cdot\nu\cdot F)\). Subtraction proves the displayed \(E_{2}\) identity, hence the \(q=1\) certificate assertion. The degrees are \(\operatorname{deg} A=6, \operatorname{deg} D=6\) and \(\operatorname{deg} N_{i}=7\): the \(i\)-th target coordinate contributes \(m_{i}\) to \(w\), while its adjugate column has source degree \(\sum m_{j}-m_{i}-5\). Legality still requires \(D\ne 0\) and \(\operatorname{gcd}(D,F)=1\).

There is also a homogeneous nilpotent branch. If \(w\) has weighted degree \(e, w^{2}(G)=0\) and \(\operatorname{div}(b\cdot w)=0\), the same calculation gives \(N(F)=A\cdot D\) and \(\operatorname{div} N=N(D)=0\). Its denominator has degree \(6+e\) and numerator degree \(7+e\). When \(e\ne 0\), a constant-spectrum quadratic equation for \(w\) on \(G\) can have only the nilpotent form: its three terms have distinct weights unless their nonhomogeneous coefficients vanish.

::: remark spectral-scope

The spectral condition suffices to construct a field explicitly. For nonlinear polynomial \(\Phi\), [@finite-piola] gives a weighted Fano interpretation of the determinant densities without a spectral hypothesis. Rational maps can introduce additional boundary terms.

:::

### Cancelling a ramification factor

Suppose a field on the cone \(F=0\) has been recovered by inverting a coordinate Jacobian \(J\). At a simple ramification divisor the adjugate can introduce a denominator even when the transported velocities are regular. The ordinary certificate identity often removes it.

Work in characteristic zero with \(F\) irreducible. Let \(M/D\) satisfy the ordinary identity at \(q=1\), with \(F\nmid D\). Write
\[
M(F)=A\cdot D+F\cdot h,\qquad
D\cdot\operatorname{div}M-M(D)-D\cdot h\equiv0\pmod F.
\]
These follow by clearing denominators and comparing the first two orders in \(F\). In particular \(M\) preserves the ideal \((F,D)\). This conclusion depends only on the field on the cone, since adding \(F\cdot u\) to the field changes the identity by a multiple of \(F^2\).

Let \(\zeta\) generate a prime divisor on the cone and write \(D=\zeta^r\cdot g\bmod F\), with \(r>0\) and \(\zeta\nmid g\) there. Applying \(M\) to a polynomial lift of this equality modulo \((F,D)\) gives
\[
\zeta^r\mid r\cdot\zeta^{r-1}\cdot g\cdot M(\zeta)\pmod F.
\]
Hence \(M(\zeta)=0\) on this divisor. If \(J\cdot M=0\) there and the kernel of \(J\) is a line transverse to \(\zeta=0\) at its generic point, every component of \(M\) vanishes there. Thus one copy of \(\zeta\) cancels. This applies even when the prescribed denominator already contains the divisor.

For example, passing from ordered roots to their elementary symmetric functions gives one factor \(\zeta=X_i-X_j\) in the Jacobian at a simple collision. The kernel is spanned by \(e_i-e_j\), on which \(d\zeta\) takes the value two. If the distinct collision equations remain pairwise nonassociate primes on the cone, their product cancels at once.

## 4.2 Euler and Nambu fields

Subset Euler is the simplest spectral instance. Write \(E_I=\sum _{i\in I} Z_{i}\partial _{i}\). If \(E_I^{2}(F)=6\cdot E_I(F)\), and a target monomial satisfies \(\operatorname{deg}_I A+|I|=6\), then

\[
\begin{gathered}
v = A\cdot E_I / E_I(F)
\end{gathered}
\]

is strict, provided its denominator is legal. Its value on \(F\) is \(A\), while the product rule gives

\[
\operatorname{div}(A\cdot E_I/E_I(F)) = A\cdot [\operatorname{deg}_I A+|I|-E_I^{2}(F)/E_I(F)]/E_I(F)=0.
\]

The same calculation proves that \(A\cdot E_I/[q\cdot E_I(F)]\) works at any \(q\) under the stated subset condition. Finite sums serve the linear span of these targets; a sum need not itself be a single spectral atom.

Nambu fields provide the contact version. Choose homogeneous \(P,h_{1},\ldots ,h_{4}\) with \(\sum (\operatorname{deg} h_{i}-1)=2\), and define \(W\) by

\[
\begin{gathered}
\iota _W(dZ_{0}\wedge \cdots \wedge dZ_{5}) = dP\wedge dh_{1}\wedge \cdots \wedge dh_{4}.
\end{gathered}
\]

The defining five-form is closed, which proves \(\operatorname{div} W=0\). Wedging it with the differential of any of its five first integrals gives zero, so \(W\) annihilates each of them. Consequently

\[
\begin{gathered}
F = \Gamma (h_{1},\ldots ,h_{4})+P\cdot K,      A = W(K)
\end{gathered}
\]

gives the strict field \(W/P: W(F)=P\cdot W(K)\), and \(\operatorname{div}(W/P)=0\) because \(W(P)=0\). Its degree is one since \(\operatorname{deg} W=\operatorname{deg} P-1+\sum (\operatorname{deg} h_{i}-1)=\operatorname{deg} P+1\). It is cofactor transport through \(\Phi =(K,P,h_{1},\ldots ,h_{4})\), with target equation \(t_{0}\cdot t_{1}+\Gamma \) and target derivation \(\partial _{0}\). Rational first integrals obey exactly the same exterior-calculus proof, but polynomiality of \(A\) and cancellation of unwanted poles must be checked.

The determinant target has an adjunction interpretation. Suppose \(\operatorname{deg} K>0\) and \(E=V(P,h_{1},\ldots ,h_{4})\subset \mathbb P^{5}\) is a zero-dimensional complete intersection. The five equation degrees sum to \(\deg(P)+6\). Twist the Koszul resolution by \(\deg(P)\): its last term is \(\mathcal O(-6)\), with one-dimensional \(H^{5}\), while every preceding term has no \(H^{5}\) and all intermediate projective-space cohomology vanishes. Hence restriction of degree-\(\deg(P)\) polynomials to \(H^{0}(E,\mathcal O_E(\deg(P)))\) has one-dimensional cokernel.

The four positive degrees \(\operatorname{deg} h_{i}\) sum to six, so \(\Gamma \) has no linear term in the \(h_{i}\). Thus \(dF=K dP\) on \(E\) and smoothness forces \(K\) to be a unit there. Choose an affine chart containing \(E\). Euler column reduction in \(\operatorname{det} d(K,P,h_{1},\ldots ,h_{4})\) gives \((A/K)|_E=(\operatorname{deg} K)J_E\), where \(J_E\) is the affine complete-intersection Jacobian. The residue functional representing the Koszul cokernel has \(\operatorname{Res}(J_E)=\operatorname{length}(E)\): at a reduced point its local value is one, and the same identity follows at a multiple point from the local algebra trace. It annihilates polynomial restrictions of degree \(\deg(P)\) by the preceding Koszul calculation. Therefore \(A/K\) has nonzero residue and spans the missing adjoint direction. This proves that the contact selects a specific target through a residue pairing; it does not serve an arbitrary prescribed \(A\).

## 4.3 Perfect-power contact and its source surface

::: proposition power-contact The contact field

For a split ternary equation \(F=P(U)+Q(V)\), first suppose \(D,H,K\) are homogeneous polynomials with

\[
\begin{gathered}
Q = c\cdot H^{m}+D\cdot K,      m\in \{2,3,6\},      c\ne 0,\\
k = \operatorname{deg} H = 6/m,\\
W = \nabla D\times \nabla H.
\end{gathered}
\]

Take \(B(U,T)\) of weighted degree \(3-k\), with weights \((1,1,1,k)\). Then

\[
\begin{gathered}
v = B(U,H)\cdot W/D,      A = B(U,H)\cdot W(K)
\end{gathered}
\]

gives \(v(F)=A\) and \(\operatorname{div}v=0\) wherever \(D\ne0\).

:::

*Proof.* We have \(W(D)=W(H)=\operatorname{div} W=0\) and \(W(Q)=D\cdot W(K)\). The support \(V(F,D)\) maps to the cyclic surface

\[
\begin{gathered}
S = \{P(U)+c\cdot T^{m}=0\} \subset  \mathbb P(1,1,1,k),      T=H(V).
\end{gathered}
\]

Smoothness of the separated \(F\) implies smoothness of \(P=0\): a singular point of \(P\), with \(V=0\), would be singular on \(F\). The cyclic surface \(S\) is smooth by the chain rule and misses the singular vertex of its weighted ambient space. Weighted adjunction gives \(K_S=\mathcal O_S(6-3-k)=\mathcal O_S(3-k)\). In these degrees its sections are exactly the weighted polynomials \(B\), since the defining equation has larger degree. Thus its holomorphic two-forms are residues with numerator \(B\): one constant direction for \(m=2\), three passive linear directions for \(m=3\), and ten quadratic directions for \(m=6\). This explains the allowed multiplier in the field.

The identification of the source form follows from the same computation, not merely adjunction. Namely \(\iota _W \mathrm{vol}_V=dD\wedge dH\), so the residue of \(\iota _W \mathrm{vol}_V/D\) along a reduced component of \(D\) is its multiplicity times \(dH\). In the six-dimensional volume form, multiply this identity by the passive volume form and \(B\), then take the residue along \(F\). On \(D\), substitute \(F=P+c\cdot H^{m}\) and \(T=H\); contracting by the homogeneous Euler field gives precisely \(\operatorname{Res}_S(B\cdot \Omega _{\mathrm{weighted}}/(P+c\cdot T^{m}))\), up to orientation and the stated multiplicities. Resolve the graph of this rational substitution. The pulled-back source two-form is holomorphic, and the residue boundary map for the supporting divisor is its Gysin map. The displayed exact field identity identifies its image with the class of \(A\); possible boundary components are retained on the graph. Nonvanishing still requires checking that target class.

The identity also has a rational version. If \(H\) and \(K\) are rational homogeneous functions with \(Q=c\cdot H^{m}+D\cdot K\), the same derivatives give \(v(F)=A\) and \(\operatorname{div} v=0\) in the function field. This is a certificate only when \(A\) is the required polynomial and all remaining poles are legal. A root \(H\) on the normalization of \(D\) need not descend to an ambient polynomial: distinct branches of a node can have distinct root values. Enforcing an ambient polynomial root would exclude such contacts. Conversely, permitting rational roots without checking their extra poles would admit many false candidates.

The relevant geometric distinction is between a contact relation and the class of its lift to the cyclic surface. An ambient divisor has invariant class; a correspondence applied to this class can vanish in the nontrivial character required by the target. A useful model is a smooth cubic surface \(S\) with hyperplane class \(H_S\) and a twisted cubic \(\Gamma \subset S\). Adjunction gives \(\Gamma ^{2}=1\) because \(\Gamma \) is rational, \(K_S=-H_S\), and \(H_S\cdot \Gamma =3\). Consequently \(r=[\Gamma ]-H_S\) satisfies \(r^{2}=-2\) and \(r\cdot H_S=0\). These are root classes in the negative-definite \(E_{6}\) lattice \(H_S^\perp \). If \(S\to \mathbb P^{2}\) is a cyclic triple-plane quotient, its invariant rational Picard space is generated by \(H_S; \Gamma \) cannot have invariant class, since an invariant class of degree three would have square three. Movement within a linear system preserves its cycle class, although it changes the projected denominator.

This model explains why line constructions and normalized nodal contacts can encode the same Picard geometry. A rational Nambu field may need a second divergence-free field to cancel its poles away from the intended denominator. Such cancellation is an additional rational-function identity, not a consequence of the perfect-power relation.

## 4.4 A complete target map on cubic surfaces

::: theorem cubic-surface Cubic surfaces

Let \(G\) be a homogeneous cubic in four variables over a characteristic-zero field \(K\), with smooth projective zero set. For every \(q\ge 1\) and homogeneous \(B\) of degree \(3\cdot q-1\), there is a rational field \(w_q\), with components of degree \(3\cdot q-3\), satisfying \(q\cdot w_q(G)=B\) and \(\operatorname{div} w_q=0\). Its denominator is coprime to \(G\).

:::

*Proof.* We use the following classical geometric input. Over an algebraic closure, a smooth cubic surface is the blowup of \(\mathbb P^{2}\) at six points in general position; in particular it has six mutually skew lines, Picard rank seven, and 27 lines in total. These statements include special smooth cubics; see [Huybrechts, Chapter 4, §3](https://www.math.uni-bonn.de/people/huybrech/Notes.pdf). The residue realization needed below is the specialization of [Villaflor Loyola, Theorem 1.1](https://arxiv.org/pdf/1812.03964): if \(G=\ell _{1}Q_{1}+\ell _{2}Q_{2}\) and \(L=V(\ell _{1},\ell _{2})\), then \(\operatorname{Res}(\operatorname{det} d(\ell _{1},Q_{1},\ell _{2},Q_{2})\Omega /G^{2})\) is a fixed nonzero scalar times \(H_S-3[L]\), the scalar depending only on the residue normalization. Together with Griffiths' residue description \(R(G)_{2}\cong H^{2}(S)_{\mathrm{prim}}\), this identifies explicit determinant polynomials with primitive line classes. The remainder of the theorem follows from the calculations below.

Choose a line \(L\) given by \(\ell _{1}=\ell _{2}=0\) and write \(G=\ell _{1}Q_{1}+\ell _{2}Q_{2}\). Cofactor transport through \(\Phi _L=(\ell _{1},Q_{1},\ell _{2},Q_{2})\) gives

\[
\begin{gathered}
J_L = \operatorname{det}(d\Phi _L),\\
w_L = \operatorname{adj}(d\Phi _L)\cdot e_{2}/\ell _{1},\\
w_L(G)=J_L,      \operatorname{div} w_L=0,
\end{gathered}
\]

where \(e_{2}\) is the second coordinate vector. The map has output weights \((1, 2, 1, 2)\). Downstairs \(G\) becomes \(a\cdot b+c\cdot d\), and \((1/a)\partial _b\) has value one on this polynomial and zero divergence. The cofactor identity proves both displayed equations, including the derivative of \(1/\ell _{1}\). Equivalently, the second adjugate column annihilates \(\ell _{1}\) and has zero divergence. Thus \(J_L\) is quadratic and \(w_L\) has degree zero.

The four partial derivatives \(G_{i}\) are independent: a constant linear relation would make \(G\) independent of one linear coordinate and its projective hypersurface a singular cone. They account for four of the ten quadratic directions. For six mutually skew lines, the classes \(r_{i}=[L_{i}]-H_S/3\) have intersection matrix \(-I_{6}-11^{T}/3\), because \(L_{i}^{2}=-1, L_{i}\cdot L_{j}=0\) for \(i\ne j\), and \(H_S\cdot L_{i}=1\). Its eigenvalues are \(-3\) and five copies of \(-1\), so its determinant is three. The \(r_{i}\) are independent. The cited residue formula therefore proves that their six \(J_L\) classes form a basis of the six-dimensional quadratic Jacobian quotient. A \(10\times 10\) linear solve expresses \(B\) as \(\sum a_{i}G_{i}+\sum b_{j}J_{L_{j}}\); the field \(\sum a_{i}\partial _{i}+\sum b_{j}\cdot w_{L_{j}}\) serves \(B\) strictly.

Find the lines over a finite extension \(E/K\) and descend by

\[
\begin{gathered}
\overline{w} = \operatorname{Tr}_{E/K}(w)/[E:K].
\end{gathered}
\]

All line coordinates and the coefficients \(a_i,b_j\) lie in some finite extension \(E/K\). Its elements are constants for the four active derivatives, so these commute with normalized trace. Hence \(\overline{w}(G)=B\) and \(\operatorname{div} \overline{w}=0\). Multiplication matrices compute the trace without root approximation: for a component \(N/D\), its normalized trace is \(\operatorname{tr}(\operatorname{adj}(M_D)\cdot M_N)/([E:K]\cdot \operatorname{det}M_D)\). Every conjugate denominator is a product of linear equations, so cannot contain the geometrically irreducible cubic \(G\). This proves both descent and legality at \(q=1\).

Higher \(q\) requires no new surface cycles. The four quadratic partial derivatives have only the origin as common zero, so form a regular sequence in \(K[u_{0},\ldots ,u_{3}]\). Their quotient has Hilbert series \((1+t)^{4}\), obtained from its Koszul resolution; in particular it vanishes above degree four. For \(\operatorname{deg} B=3\cdot q-1\) and \(q\ge 2\), ordinary polynomial linear algebra therefore gives \(B=\sum b_{i}\cdot G_{i}\), with \(\operatorname{deg} b_{i}=3\cdot q-3\). Put \(c=\operatorname{div} b\). Inductively choose \(w\) with \((q-1)\cdot w(G)=c\) and \(\operatorname{div} w=0\), and define

\[
\begin{gathered}
v_q = [b+G\cdot w-c\cdot E_{4}/(3(q-1))]/q
\end{gathered}
\]

The two added terms cancel on \(G\) because \(E_{4}(G)=3\cdot G\). For divergence, \(\operatorname{div} b=c, \operatorname{div}(G\cdot w)=c/(q-1)\), and \(\operatorname{div}(c\cdot E_4)=(\operatorname{deg}c+4)\cdot c=3\cdot q\cdot c\). Their sum is zero. The component degree is \(3\cdot q-3\), and the recursion introduces no new active denominator.

The induction preserves denominator legality. ∎

### Finite-algebra realization of line contact

The line calculation has an algebraic form that does not require selecting algebraic roots. Let \(R\) be a characteristic-zero domain of passive coefficients and let \(E\) be a commutative finite free \(R\)-algebra of rank \(m\). Active differentiation fixes \(E\). Suppose a line-contact field \(n/\ell\) over \(E\) satisfies

\[
n(G)=\ell\cdot J,\qquad \operatorname{div}(n/\ell)=0,
\]

where \(\ell\) and the components of \(n\) are linear in the four active variables and \(J\) is quadratic. For multiplication matrices in an \(R\)-basis of \(E\), put

\[
D=\det M_\ell,\qquad
N_i=\lambda\bigl(M_{n_i}\cdot \operatorname{adj}(M_\ell)\cdot e\bigr),
\]

where \(e\) represents the unit of \(E\) and \(\lambda:E\to R\) is any \(R\)-linear functional, extended over the active polynomial ring. Assume \(D\ne0\). The adjugate identity makes \(\ell\) invertible after inverting \(D\), and gives \(N_i/D=\lambda(n_i/\ell)\). Active derivatives commute with \(\lambda\), so

\[
N(G)=D\cdot \lambda(J),\qquad D\cdot\operatorname{div}N-N(D)=0.
\]

Both \(D\) and \(N_i\) have active degree \(m\). This is a coefficient-functional construction; \(\lambda\) need not be the trace. It works in a finite free algebra even when its defining polynomial is reducible or has repeated roots. Coprimality of \(D\) with \(G\) remains a separate obligation. For a line algebra on a smooth cubic, the norm is a product of linear plane equations over an algebraic closure, which supplies that obligation; after a rational substitution, the physical denominator must also be checked.

The four constant fields serving \(G_i\), together with selected functionals of \(J\), give a matrix of quadratic sources. An invertible ten-by-ten minor proves spanning. Localizing the passive coefficient ring at that determinant makes the construction valid throughout the corresponding open set.

### The product of the projected lines

Suppose the denominator is the product of the planes joining the 27 lines of a smooth cubic surface \(X=V(G)\) to a point \(O\in X\) on none of the lines. There is a formula for its restriction to \(X\) that requires no choice of individual lines.

First find the lines through a variable point \(P\in X\). In the four-dimensional vector space of homogeneous coordinates put
\[
E_P=\ker dG_P/\langle P\rangle .
\]
Choose a linear lift \(Z\) of vectors in this two-dimensional space. Write
\[
G(P+t\cdot Z)=t^2\cdot Q_P(Z)+t^3\cdot G(Z).
\]
The binary quadratic and cubic on the right have a common projective zero exactly when a line on \(X\) passes through \(P\). Their resultant is independent of the lift. Indeed replacing \(Z\) by \(Z+\lambda\cdot P\) leaves \(Q_P\) unchanged and adds \(\lambda\cdot Q_P\) to the cubic.

This resultant cuts out the 27 lines with multiplicity one. To see the degree, the gradient maps \(\mathcal O_X^4\) onto \(\mathcal O_X(2)\). Dividing its kernel by the tautological line \(\mathcal O_X(-1)\) gives the bundle \(E\) with \(\det E=\mathcal O_X(-1)\). The resultant has degree three in the coefficients of \(Q_P\), which are linear in \(P\), and a change of basis in \(E_P\) multiplies it by the sixth power of the determinant. It is therefore a section of
\[
\mathcal O_X(3)\otimes(\det E^\vee)^{\otimes 6}=\mathcal O_X(9).
\]
It is nonzero away from the lines, and its divisor has degree \(3\cdot9=27\). Represent the section by a homogeneous polynomial \(H\) of degree nine, unique modulo \(G\).

Choose coordinates \([T:z]\) with \(O=[1:0]\), and write
\[
G=\ell(z)\cdot T^2+q(z)\cdot T+c(z).
\]
The resultant \(R(z)=\operatorname{Res}_T(G,H)\) has degree 27 in \(z\). Each projected line divides it. The projections are distinct, since a plane through \(O\) containing two lines of \(X\) would have a residual line through \(O\). The resultant is nonzero since a general fiber misses the lines. Hence \(R\) is the desired product up to a scalar. On \(X\) the two roots in \(T\) give
\[
R(z)=H(T,z)\cdot H\big(-\ell(z)\cdot T-q(z),\,\ell(z)\cdot z\big).
\]
The factor \(\ell(z)^9\) in the resultant is absorbed by homogeneity of the second factor. The equality extends across \(\ell=0\) by polynomiality. Over a field of passive parameters the scalar relating the two products may depend on those parameters. Clearing their denominators is a separate step.

## 4.5 Double planes and the 28 bitangents

The anticanonical map of a degree-two del Pezzo surface is a double cover of the plane branched over a smooth quartic. Each bitangent lifts to two exceptional curves. The product of the bitangents plays two roles. It clears the poles of the field, and differentiating it with respect to the quartic gives the field itself.

::: theorem double-plane Double planes

Let \(Q\) be a smooth ternary quartic over a field of characteristic zero. Put \(P=(X,Y,Z)\) and
\[
G=W^2-Q(P)/4,\qquad \operatorname{wt}(X,Y,Z,W)=(1,1,1,2).
\]
For each integer \(q\ge 1\) and weighted homogeneous polynomial \(B\) of weight \(4q-1\), there is a rational derivation \(w_q\) of weight \(4q-5\) satisfying
\[
q\cdot w_q(G)=B,\qquad \operatorname{div} w_q=0.
\]
The product \(H(Q,P)\) of the 28 bitangent lines suffices as a common denominator. It is coprime to \(G\) since \(G\) is monic in \(W\). We give it a polynomial normalization below. With this normalization, at \(q=1\) the numerator \(H\cdot w_1\) is polynomial in the coefficients of \(Q\) and linear in those of \(B\).

:::

*Proof.* At \(q=1\) write \(B=S(P)+W\cdot L(P)\). The field \((L/2)\cdot\partial_W\) serves the second summand. For the first we construct a plane field \(v_Q(S)\) of component degree zero with
\[
v_Q(S)(Q)=S,\qquad \operatorname{div}v_Q(S)=0.
\]
Then \(-4\cdot v_Q(S)\) at fixed \(W\) serves \(S\) on the double plane.

### The product of the bitangents

Over an algebraic closure a smooth plane quartic has [28 bitangents](https://mathweb.ucsd.edu/~eizadi/207A-14/Dolgachev-topics.pdf#page=163), counting a hyperflex line once. They are the lines on which the quartic restricts to a square.

There is a formula for the common denominator that requires no choices of lines. Complete \(P\) to a basis \(P,E_1,E_2\), put \(E=\alpha E_1+\beta E_2\) and expand
\[
Q(P+t\cdot E)=u+j\cdot t+m\cdot t^2+n\cdot t^3+p\cdot t^4.
\]
For \(u\ne0\), comparison with the square of a quadratic gives two equations, cubic and quartic in \((\alpha,\beta)\). Put
\[
\begin{aligned}
A&=j^3-4\cdot u\cdot j\cdot m+8\cdot u^2\cdot n,\\
B&=j^2\cdot m-4\cdot u\cdot m^2+2\cdot u\cdot j\cdot n+16\cdot u^2\cdot p,\\
H(Q,P)&=\frac{\operatorname{Res}_{\alpha,\beta}(A,B)}
 {u^5\cdot\det(P,E_1,E_2)^{12}}.
\end{aligned}
\]
The numerator uses the binary resultant. Adding \(\lambda P\) to \(E\), with \(\lambda\) linear in the direction parameters, fixes \(A\) and replaces \(B\) by \(B+3\lambda A\). Changing the pair of directions modulo \(P\) scales the resultant by the twelfth power of the change-of-basis determinant. Thus the quotient is independent of directions. In particular the three coordinate charts remove the apparent pole from the frame determinant.

For divisibility by \(u^5\), work at the generic point of \(u=0\) with binary coordinates \(j,\beta\). The seven columns in the Sylvester determinant are \(A\) times the four cubic monomials and \(B\) times \(\beta^2,j\cdot\beta,j^2\). Use
\[
\begin{aligned}
j\cdot B-m\cdot A&=2\cdot u\cdot(j^2\cdot n-4\cdot u\cdot m\cdot n+8u\cdot j\cdot p),\\
j^2\cdot B-(j\cdot m+2\cdot u\cdot n)\cdot A&=16\cdot u^2\cdot(j^2\cdot p-u\cdot n^2).
\end{aligned}
\]
These column operations extract \(u\) and \(u^2\) from the last two columns. Modulo \(u\), all seven remaining sextics are divisible by \(j^2\). The rows for \(\beta^6\) and \(j\cdot\beta^5\) therefore supply two more factors of \(u\).

Consequently \(H\) has degree \(21-5=16\) in the quartic coefficients and \(4\cdot9+3\cdot8-20-12=28\) in \(P\). It vanishes at a general point of each bitangent by taking the direction along the line, and is nonzero at a general point of the plane. Hence each line occurs exactly once. The formula also gives
\[
H(g\cdot Q\circ T,T^{-1}\cdot P)=g^{16}\cdot\det(T)^{12}\cdot H(Q,P).
\]

The coefficients of \(H\) as a form in \(P\) have no common nonconstant factor. Such a factor could vanish only on the discriminant, which is irreducible by the incidence of quartics with a marked singular point. But the singular quartic \(X^4+X^2\cdot Z^2+X\cdot Y\cdot Z^2+Y^4\) has \(H\ne0\) at \(P=(1,0,0)\). In the coordinate directions the two binary forms are \(8Y\cdot Z^2\) and \(16Y^4-4Z^4\).

### Differentiating the product

For a quartic \(T\), denote by \(\delta_T\) differentiation in the coefficients of \(Q\) in direction \(T\), holding \(P\) fixed. Write \(X_i\) for the three coordinate functions and \(\mathcal E\) for the plane Euler field. Put
\[
U_i=\delta_{S\cdot X_i}H,\qquad
b=\sum_i\frac{U_i}{H}\cdot\partial_i,\qquad
v_Q(S)=\frac1{12}\cdot \left(b-\frac{\operatorname{div}b}{2}\cdot\mathcal E\right).
\]
The divergence here is in the three point coordinates. Since the components of \(b\) have degree zero, \(\operatorname{div}b\) has degree \(-1\), so the Euler correction makes \(v_Q(S)\) divergence-free. We prove
\[
b(Q)-2\cdot Q\cdot\operatorname{div}b=12\cdot S.
\]
This gives \(v_Q(S)(Q)=S\) by Euler's identity.

Work first with the generic quartic. Its bitangents have two distinct contacts each, since contact of order four imposes four independent conditions on a point–line flag of dimension three. Over a splitting field, logarithmic differentiation of the product gives a constant field from the scalar factor and one field \(r/\ell\) per line, where \(r_i=\delta_{S\cdot X_i}\ell\). The coefficient derivations extend uniquely in characteristic zero.

Fix one line and choose coordinates in which \(\ell=X\) and the contacts are the \(Y\) and \(Z\) coordinate points. This coordinate change is held fixed during differentiation. Indeed for every fixed linear form \(L\) the components satisfy \(L(r)=\delta_{S\cdot L}\ell\). Write \(Q=h^2+\ell\cdot m\), lifting the square root on the line. At either contact \(p\), differentiation gives
\[
m(p)\cdot r_i(p)=S(p)\cdot X_i(p).
\]
Here \(m(p)\ne0\) by smoothness. Thus \(r\equiv(0,\lambda\cdot Y,\mu\cdot Z)\) modulo \(X\) for two scalars \(\lambda,\mu\). The omitted terms give a constant field after division by \(X\). The contribution to \(\operatorname{div}b\) is therefore \((\lambda+\mu)/X\), and
\[
Y\cdot Q_Y=Z\cdot Q_Z=2Q\pmod X
\]
since the restriction is a multiple of \(Y^2\cdot Z^2\). The pole in \(b(Q)-2\cdot Q\cdot\operatorname{div}b\) cancels.

It follows that \(H\cdot\operatorname{div}b\) and \(b(Q)-2\cdot Q\cdot\operatorname{div}b\) are polynomials in \(P\) over the coefficient field. Their only possible denominators in the universal ring are powers of \(H\). Primitivity of \(H\) and Gauss's lemma thus give polynomiality also in the coefficients of \(Q\). The second expression has degree zero in these coefficients, so it is independent of \(Q\) for fixed \(S\).

To evaluate it, take \(S=Q_j\). The covariance of \(H\) under the infinitesimal substitution \(X_j\mapsto X_j+\epsilon\cdot X_i\) gives
\[
b=12\partial_j+\frac{\partial_j H}{H}\cdot\mathcal E,\qquad
\operatorname{div}b=2\cdot\frac{\partial_j H}{H}.
\]
This gives \(12Q_j\) as required. The map \(Q\mapsto Q_j\) is onto the cubics, proving the identity for every \(S\).

In particular \(N_Q(S)=H\cdot v_Q(S)\) is polynomial of degree 15 in the quartic coefficients. To compute it using only first derivatives, perform the exact division
\[
C=\frac{\sum_i U_i\cdot Q_i-12H\cdot S}{2Q}
  =H\cdot\operatorname{div}b,\qquad
N_Q(S)_i=\frac{2U_i-X_i\cdot C}{24}.
\]
Both cleared field identities specialize wherever the denominator survives. In a family this introduces no separate discriminant factor. Under \(Q\mapsto g\cdot Q\circ T\) and \(S\mapsto S\circ T\) the chain rule gives
\[
v_{g\cdot Q\circ T}(S\circ T)(P)=g^{-1}\cdot T^{-1}v_Q(S)(TP).
\]

### Higher poles on the double plane

The weighted Jacobian quotient of \(G\) is the ternary quotient by the three partials of \(Q\), with Hilbert series \((1+t+t^2)^3\). For \(q\ge2\) we have \(4q-1>6\), so write \(B=b(G)\) for a polynomial field \(b\) of weight \(4q-5\). Set \(c=\operatorname{div}b\) and use induction to serve \(c\) with \(w_{q-1}\). For the weighted Euler field \(\mathcal E\) put
\[
w_q=\frac1q\left(b+G\cdot w_{q-1}-\frac{c\cdot\mathcal E}{4(q-1)}\right).
\]
As in the cubic case, the two corrections cancel on \(G\), and \(\operatorname{div}(c\cdot\mathcal E)=4q\cdot c\) makes the divergence zero. This introduces no new pole in the active variables. ∎

## 4.6 The lines on a complete intersection of index one

::: theorem index-one-lines A common denominator from the lines

Let forms \(G_1,\ldots,G_c\) of degrees \(d_\alpha\ge2\) cut out a smooth complete intersection \(X\subset\mathbb P^n\) in characteristic zero. Suppose
\[
\sum_\alpha d_\alpha=n,\qquad
M=\prod_\alpha d_\alpha!,\qquad
r=M\left(\sum_\alpha\sum_{i=1}^{d_\alpha}\frac{d_\alpha-i}{i}-1\right).
\]
The index condition makes the number of positive Taylor terms equal to the number of direction coordinates. Their resultant gives one denominator for **all** tuples of sources \(S_\alpha\) of degrees \(d_\alpha-1\).

More precisely, there is a polynomial \(H\) of degree \(r\) cutting out on \(X\) the union of its lines. There is a field \(v\) with component degree zero and denominator \(H\) satisfying
\[
v(G_\alpha)=S_\alpha+\sum_\beta B_{\alpha\beta}\cdot G_\beta,
\qquad \operatorname{div}v\equiv\operatorname{tr}B\pmod{(G_1,\ldots,G_c)}
\]
with \(B\) regular at the generic point of \(X\). In particular, for a hypersurface this says
\[
v(G)-G\cdot\operatorname{div}v\equiv S\pmod{G^2}.
\]

:::

Here \(H\) is the [flex equation of Busé, D’Andrea, Sombra and Weimann, Theorem 1.1](https://arxiv.org/pdf/1804.08025#page=2), up to normalization and the choice of lift. Contact of order \(n+1\) with a degree-\(n\) hypersurface forces containment of the line. The logarithmic derivatives of the line equation with respect to the coefficients of \(G\) give the field.

A cubic surface gives \(r=9\), two quadrics in \(\mathbb P^4\) give \(r=4\), and a quartic threefold gives \(r=80\). In the surface cases the respective 27 and 16 lines occur once each, since their total degrees are \(9\cdot3\) and \(4\cdot4\).

### A directional resultant

Fix independent vectors \(e_1,\ldots,e_n\). At a variable point \(P\) expand in the direction \(E(y)=\sum_j y_j\cdot e_j\),
\[
G_\alpha(P+E(y))=\sum_{i=0}^{d_\alpha} f_{\alpha i}(y),\qquad
S_\alpha(P+E(y))=\sum_{i=0}^{d_\alpha-1}s_{\alpha i}(y),
\]
where \(i\) is the degree in \(y\). Index the positive terms by \(I=(\alpha,i)\), and put \(s_{I-1}=s_{\alpha,i-1}\), with \(s_{\alpha,d_\alpha}=0\). Define
\[
R=\operatorname{Res}_y(f_I:I=(\alpha,i),\ i\ge1),\qquad
h_I[a]=\frac{\delta_{f_I,a}R}{R},\qquad
z=\frac1M\sum_{j,I}h_I[y_j\cdot s_{I-1}]\cdot e_j.
\]
Here \(\delta_{f_I,a}\) varies just \(f_I\) in direction \(a\). The components of \(z\) have degree zero since \(s_{I-1}\) and \(f_I\) have the same degree in \(P\). We claim that
\[
z(G_\alpha)=S_\alpha,\qquad \operatorname{div}z=0.
\]

### The mean direction of the lines

Add one coordinate \(t\) and extend the equations to
\[
\widetilde G_\alpha(Z,t)=G_\alpha(Z)+t\cdot S_\alpha(Z)+O(t^2)
\]
by arbitrary homogeneous terms of the indicated higher orders. Put
\[
T_{\alpha i}(P;y,a)=[u^i]\,\widetilde G_\alpha(P+u\cdot E(y),u\cdot a),
\qquad 1\le i\le d_\alpha .
\]
For \(P\in X\) with \(P,e_1,\ldots,e_n\) independent, the common zeros in \([y:a]\) parametrize the lines through \((P,0)\) on the extension. In the quintic case compare the count of \(5!\) lines through a general point of a general quintic fivefold in [Lewis, Proposition 2.3](https://www.numdam.org/item/CM_1985__56_3_315_0.pdf#page=4).

Allow \(P\) to vary in the ambient vector space, so we can take all the derivatives needed for divergence. At \(a=0\) the equations are \(f_I\). Thus for \(R\ne0\) all solutions have \(a\ne0\), and Bézout gives \(M\) solutions \(y^{(b)}\) at \(a=1\), with multiplicities. For generic data they are simple. Indeed, in coordinates given by \(P,e_1,\ldots,e_n\) and the extra coordinate, the positive Taylor forms have independent coefficients.

We compute the mean of the directions normalized by \(a=1\). Its negative in the original coordinates is the field
\[
z=-\frac1M\sum_{b=1}^M E(y^{(b)}).
\]
Compute the resultant of the \(T_I\) and \(a-\lambda\cdot y_j\) in two ways, by eliminating \(a\) and by taking the product over the points. After normalization this gives
\[
\frac{\operatorname{Res}_y(T_I(P;y,\lambda\cdot y_j):I)}{R}
=\prod_b(1-\lambda\cdot y^{(b)}_j).
\]
For simple points the resultant with the extra linear form has one linear factor per point and degree \(M\) in that form. Evaluation at \(\lambda=0\) fixes the scalar. The product specializes with multiplicities since it is the norm of \(1-\lambda\cdot y_j\) in the finite flat intersection algebra over \(R\ne0\). Comparing linear terms now gives the mean formula, since the variation of \(T_I\) is \(y_j\cdot s_{I-1}\). In particular the mean is independent of the higher extension terms.

For each simple branch \(y=y(P)\), the field \(-E(y(P))\) already satisfies both identities. The first Taylor equations say \(dG_\alpha(E(y))=-S_\alpha(P)\). Write \(J=D_yT\) at \((P;y,1)\), and let \(N\) shift each block of rows up one place, appending a zero. At fixed \(y\) we have
\[
\partial_{e_j} T_{\alpha i}=\partial_{y_j}T_{\alpha,i+1},
\qquad T_{\alpha,d_\alpha+1}=0.
\]
Implicit differentiation therefore gives
\[
(\partial_{e_j}y_k)_{k,j}=-J^{-1}\cdot N\cdot J.
\]
Its trace is the divergence of \(E(y(P))\), and vanishes by nilpotence. Averaging proves the assertions for \(z\). Clearing powers of \(R\) gives the identities at every specialization with \(R\ne0\).

### Removing the hyperplane

Put \(\Delta=\det(P,e_1,\ldots,e_n)\). At a point of \(X\) where \(\Delta\ne0\), the vanishing of \(R\) says exactly that a line on \(X\) passes through the point. The lines cannot cover \(X\). Otherwise generic smoothness of the evaluation map of a dominating family would make global sections of the normal bundle of a general line span a general fiber. Its determinant has degree \((n-1)-\sum_\alpha d_\alpha=-1\) by the normal sequence, which precludes this.

On \(X\), replacing \(E\) by \(E+\lambda(y)\cdot P\) adds to each \(f_{\alpha i}\) multiples of earlier forms from its equation. A change of direction basis scales the resultant by the \(M\)-th power of its determinant. Thus \(R/\Delta^M\) glues to a section of degree \(r\) on \(X\), using the degree \(M/i\) in \(f_{\alpha i}\). This holds on the universal incidence over the affine space of coefficients. The section lifts there to a polynomial \(H\) by the Koszul resolution of the defining equations. Indeed the required groups \(H^j(\mathbb P^n,\mathcal O(r-\sum_{\alpha\in J}d_\alpha))\) vanish for \(1\le j=|J|\le c<n\). We may take a lift homogeneous of degree \(\sum_{i=1}^{d_\alpha} M/i\) in each coefficient block \(G_\alpha\). The same resolution, using vanishing in degree \(j-1\) for \(2\le j\le c\), expresses the difference globally as a sum of multiples of the equations. Thus
\[
R=\Delta^M\cdot H+\sum_\alpha G_\alpha\cdot C_\alpha.
\]

For a polynomial \(D\) in the coefficients and point coordinates put
\[
b_D=\sum_{j=0}^n\frac{\delta_{(S_\alpha\cdot Z_j)_\alpha}D}{D}\cdot\partial_j
\]
using simultaneous variation of the equations. Expanding at \(P\) gives
\[
b_R=M\cdot z+\left(\sum_I h_I[s_I]\right)\cdot\mathcal E.
\]
Differentiating the lift identity shows that \(b_R-b_H\) is a multiple of the Euler field modulo \((G_1,\ldots,G_c)\), since varying the explicit factors \(G_\alpha\) contributes \(\sum_\alpha S_\alpha\cdot C_\alpha/R\) times \(\mathcal E\).

Two changes preserve the asserted equations. Adding \(a\cdot\mathcal E\) with \(a\) homogeneous of degree \(-1\) adds \(d_\alpha\cdot a\) to each diagonal entry and \(n\cdot a\) to the divergence. Adding \(\sum_\beta G_\beta\cdot V_\beta\) adds \(V_\beta(G_\alpha)\) to entry \((\alpha,\beta)\) and \(\sum_\beta V_\beta(G_\beta)\) to the divergence modulo the equations. Consequently \(v=b_H/M\) works.

### Residues with poles along the line locus

Let \(X\) be complex and put \(D=X\cap V(H)\). The primitive middle cohomology of \(X\) is supported on \(D\). This support also follows from the cylinder homomorphism of [Voisin, Theorem 1.13(i)](https://webusers.imj-prg.fr/~claire.voisin/Articlesweb/gt-v26-n6-p07-s.pdf#page=13). The field gives a bound on the poles of a primitive for each residue.

For one equation \(G\) of degree \(n\), write \(H_G\) for the universal lift above, evaluated at \(G\). For a source \(S\) of degree \(n-1\) the formula is
\[
v_j=\frac{\delta_{S\cdot Z_j}H_G}{n!\cdot H_G}.
\]
By [@coefficient-differentiation], at pole order \(q+1\) one can use denominator \(H_G^q\) for every target of degree \(nq-1\), \(q\ge1\). Products of \(S\) with \(q-1\) forms of degree \(n\) span this space, and each derivative increases the exponent by at most one. For \(n\ge3\), taking \(q=n-1\) gives the support assertion by the [fixed-open criterion](01-support-and-certificates.md#principal-parts-on-an-affine-open) and [Griffiths' theorem](01-support-and-certificates.md#projective-residues-and-the-hodge-filtration). A smooth conic has zero middle cohomology.

::: example quintic-lines Quintic fourfolds

Here \(r=650\), so \(H_G^2\) suffices for all degree-nine numerators at pole order three. These residues fill \(F^2H^4_{\rm prim}\). By the [degree-four criterion](02-geometric-support.md#degree-four-hodge-classes), every rational primitive Hodge class is therefore represented by a rational combination of surfaces in \(D\).

:::

**Several equations.** For \(c\ge2\), cover \(\mathbb P^n\setminus X\) by the affine opens \(G_\alpha\ne0\). By localization and purity the image of \(H^{n+c-1}(\mathbb P^n\setminus X)\) under residue is the kernel of Gysin on \(H^{n-c}(X)\), the primitive part. In this top Čech–de Rham degree the only terms are \(n\)-forms on the full intersection, of the form
\[
\frac{A\cdot\Omega}{\prod_\alpha G_\alpha^{1+p_\alpha}},
\qquad p_\alpha\ge0,\qquad
\deg A=\sum_\alpha p_\alpha\cdot d_\alpha-1.
\]
Thus \(|p|=\sum_\alpha p_\alpha\ge1\). On \(H\ne0\) we can integrate each such form modulo terms missing one of the poles \(G_\alpha\), using an \((n-1)\)-form whose only additional denominator is \(H^{|p|}\). Terms missing a pole are Čech coboundaries.

The equality \(\sum d_\alpha=n\) makes the primitive projective. Differentiating gives
\[
d\left(-\frac{\iota_v\Omega}{\prod_\alpha G_\alpha}\right)
=\left(\sum_\alpha\frac{v(G_\alpha)}{G_\alpha}-\operatorname{div}v\right)
  \cdot\frac{\Omega}{\prod_\alpha G_\alpha}
\equiv\left(\sum_\alpha\frac{S_\alpha}{G_\alpha}\right)
  \cdot\frac{\Omega}{\prod_\alpha G_\alpha}.
\]
Here the congruence discards terms missing a pole. Each off-diagonal term of \(B\) cancels a factor \(G_\beta\) in the denominator, and the trace cancels the divergence modulo the equations.

These cancellations hold universally after inverting \(H\). Indeed the universal ideal \(I=(G_\alpha)_\alpha\) is prime. Away from the cone vertex the incidence is a vector bundle over the punctured coordinate space, and the vertex has codimension \(n+1>c\) in the ambient space. The complete intersection has no embedded components. Thus \(H\cdot(v(G_\alpha)-S_\alpha)\in I\), giving a choice of \(B\) with \(H\cdot B\) polynomial and each entry homogeneous in \(Z\). Its reduction modulo \(I\) agrees generically with the original one because the \(G_\alpha\) freely generate \(I/I^2\) over the quotient. Hence \(H^2\cdot(\operatorname{div}v-\operatorname{tr}B)\in I\).

Choose \(\alpha\) with \(p_\alpha>0\) and set the other sources to zero. Differentiate \(p_\beta-\mathbf 1_{\beta=\alpha}\) times in each equation \(G_\beta\), varying it by arbitrary forms of degree \(d_\beta\). On the right this gives, up to a nonzero scalar, the product of \(S_\alpha\) and the varying forms as numerator. These products span the required degree. One can do this on fixed opens by giving each variation its own square-zero parameter and extracting their product. Invertible denominators stay invertible, each discarded term still omits the same pole, and each derivative raises the exponent of \(H\) in the primitive by at most one. This proves the bound and, by compatibility of residue with restriction, the support assertion.

### Keeping one coordinate fixed

For a degree-\(d\) hypersurface in \(\mathbb P^d\) the field \(z\) can be preferable in a family. Choose the directions to be all coordinate vectors except the one for \(X_0\). Since \(z(X_0)=0\), the field \(X_0^{d(q-1)}\cdot z/q\) serves \(X_0^{d(q-1)}\cdot S\) with zero divergence and the same denominator \(R\) for every \(q\ge1\). With only \(d\) variables the direction space would contain \(P\) itself, making the radial direction a common zero on the hypersurface.

For clearing passive coefficients, assign a coefficient of \(G\) the exponent vector of its monomial and assign \(P_j\) weight \(-\mathbf e_j\). Under diagonal rescaling of variables and inverse rescaling of \(P\), the resultant transforms by the \(d!\)-th power of the product of the scales in the moving directions. Thus \(R\) has weight zero in \(X_0\) and \(d!\) in each moving coordinate. For a monomial \(S\) of exponent vector \(\nu\), the numerator \(R\cdot z_j\) has this weight minus \(\nu+\mathbf e_j\), by the coefficient derivative defining \(z_j\).

### Weighted Taylor directions

The mean-direction calculation extends to **polynomial paths whose orders are the weights of the moving coordinates**. Let \(P=(P_1,\ldots,P_s)\) have positive integral weights \(w_j\). Work over a field of characteristic zero, treating any further coordinates as constants. Suppose \(G_\alpha,S_\alpha\) have weighted degrees at most \(d_\alpha,d_\alpha-1\), respectively, and
\[
\sum_j w_j=\sum_\alpha d_\alpha .
\]
Use the path \(P_j(t)=P_j+\sum_{m=1}^{w_j}q_{jm}\cdot t^m\). Prescribe the positive coefficients of
\[
G_\alpha(P(t))+t\cdot S_\alpha(P(t))+\sum_{i=2}^{d_\alpha} c_{\alpha i}\cdot t^i
\]
to be zero. The \(c_{\alpha i}\) are constants for differentiation in \(P\). There is one equation \(T_{\alpha i}=0\) for each positive order \(i\le d_\alpha\), so the Jacobian \(J\) in the jets \(q_{jm}\) is square.

::: lemma simple-branch Simple branch criterion

If the equations have a simple solution at one choice of the point and parameters, then over the function field of the point and parameters there is a rational field \(z\) with
\[
z(G_\alpha)=S_\alpha,\qquad \operatorname{div}_P z=0.
\]

:::

*Proof.* The locus with \(J\) invertible is étale over the base, hence its nonempty image contains an open set. Take a solution over a finite separable extension of the generic field. On that branch use \(z_j=-q_{j1}\). The first equations give the claimed action. Let \(N\) drop the first row of each equation block, appending a zero. Holding the jets fixed gives
\[
\partial_{P_j}T=N\cdot J_{\bullet,(j,1)},\qquad
N\cdot J_{\bullet,(j,m)}=J_{\bullet,(j,m-1)}\quad(m>1).
\]
Both identities follow by shifting the powers of \(t\) multiplying the same partial derivative. The degree bounds ensure that the last row in each shift is zero. Thus \(\partial_{P_j}z_j\) is the \((j,1)\) diagonal entry of \(J^{-1}\cdot N\cdot J\), while every higher-jet diagonal entry is zero. The divergence is the full trace and vanishes. Normalized field trace commutes with differentiation and gives the rational field. Any free constants can then be specialized where a common denominator stays nonzero as a polynomial in \(P\).

There is a common denominator when the leading equations have no nonzero common jet. Put \(f_{\alpha i}=[t^i]G_\alpha(P(t))\) and \(s_{\alpha,i-1}=[t^{i-1}]S_\alpha(P(t))\). Give \(q_{jm}\) weight \(m\). Write \(\mathcal R\) for the ordinary resultant of the \(f_{\alpha i}\) after substituting \(q_{jm}=y_{jm}^m\). Assume \(\mathcal R\ne0\). Then the negative mean over **all** solutions has components
\[
z_j=\frac{1}{M\cdot\mathcal R}
\left.\frac{d}{d\lambda}\mathcal R
\bigl(f_{\alpha i}+\lambda\cdot q_{j1}\cdot s_{\alpha,i-1}\bigr)\right|_{\lambda=0},
\qquad M=\prod_\alpha d_\alpha!.
\]
Indeed the power substitution is finite free of rank \(B=\prod_j w_j!\). Homogenize the equations with one extra weight-one variable \(h\), multiplying the source terms by \(h\) and the constants by \(h^i\). No point lies at infinity. Bézout gives \(M/B\) affine solutions counted with multiplicity. With the constants independent they are simple. The first equations cut out an affine linear space, since their homogeneous parts belong to the regular sequence of leading forms. On that space the remaining coefficient map is dominant and generically finite by the count, hence generically étale. The product formula above with \(h=\lambda\cdot q_{j1}\) counts each solution \(B\) times and gives the formula by differentiation. It is independent of the constants. When the resultant of the weighted forms after power substitution is itself a polynomial power, one may divide both its logarithmic derivative and the normalizing factor by the same exponent.

## 4.7 The image of a transport map

A complete target map downstairs need not reach every target upstairs. Suppose a linear transformation \(\rho\) fixes a rational map \(\Phi\). Differentiating \(\Phi\rho=\Phi\) gives

\[
\det(d\Phi)(\rho Z)=\det(\rho)^{-1}\cdot \det(d\Phi)(Z).
\]

Thus every target \(\det(d\Phi)\cdot B(\Phi)\) has this same character. For a reflection it is odd. This restriction follows from the differential-form density, even when the auxiliary equation has no restriction on its targets. The averaging criterion of [@averaging-ideal] describes how the images of several such maps combine.

First integrals provide another general operation. If \(q\cdot v(F)=A\), \(\operatorname{div}v=0\), and \(v(r_j)=0\), then for any rational function \(h(r)\),

\[
q\cdot(h\cdot v)(F)=h\cdot A,\qquad
\operatorname{div}(h\cdot v)=h\cdot\operatorname{div}v+v(h)=0.
\]

When the \(r_j\) have degree zero, multiplication by \(h\) preserves the component degree. To obtain a polynomial target, \(h\cdot A\) must be polynomial of the required degree and character, and the additional poles must be coprime to \(F\).

As an example of a weighted density map, take \(\Phi=(Q_1,Q_2,Q_3,Q_4,r,s)\), with four quadratic and two linear coordinates. A smooth sextic \(F=H(\Phi)\) has an auxiliary equation of weights \((2,2,2,2,1,1)\). The determinant has degree four, so a density of weight \(6q-4\) gives a target of degree \(6q\). This is an instance of [@finite-piola]. The determinant records precisely which targets come from this presentation.

### Example: two reflections and a cubic surface

Suppose a smooth sextic \(F\) is globally \(Y\)-even and separately even in an \(X\) coordinate \(x\) and a \(Y\) coordinate \(y\). Write the remaining coordinates as \((a,b)\) in \(X\) and \((c,d)\) in \(Y\). We construct a strict certificate for each target odd in both \(x\) and \(y\).

Use the source coordinate order \((x,a,b,y,c,d)\), and set
\[
\alpha=b/a,\qquad \beta=d/c,\qquad
\Psi=(x^2,a^2,\alpha,y^2,c^2,\beta),\qquad
\det(d\Psi)=16\cdot x\cdot y.
\]
Joint evenness in \((a,b)\) and \((c,d)\) makes \(F=G(x^2,a^2,y^2,c^2)\), with \(G\) a cubic over \(K=k(\alpha,\beta)\). Likewise, if \(A\) is odd in \(x,y\), then \(A/(16\cdot x\cdot y)\) becomes a polynomial \(B\) of active degree \(3q-1\).

The generic cubic is smooth. Otherwise choose a singular point over an algebraic closure of \(K\), in an affine projective chart, and extend the coefficient derivations \(\partial_\alpha,\partial_\beta\) to that field. Differentiating its equation, all active partials being zero, gives \(G_\alpha=G_\beta=0\). Lift the point through the squares. When \(a\ne0\),
\[
F_b=G_\alpha/a,\qquad F_a=2\cdot a\cdot G_{a^2}-\alpha\cdot G_\alpha/a;
\]
when \(a=0\), also \(b=0\), and joint evenness makes both derivatives vanish. The other pair is identical, while \(F_x=2\cdot x\cdot G_{x^2}\) and \(F_y=2\cdot y\cdot G_{y^2}\). This would give a singular point of \(F=0\), a contradiction.

Apply [@cubic-surface] to \(G,B\), append zero components in the passive directions, and pull the field back by \(\operatorname{adj}(d\Psi)\). Then \(q\cdot v(F)=A\) and \(\operatorname{div}v=0\); homogeneity gives component degree \(6q-5\). On the ratio chart, the square map restricts to a dominant finite map from \(F=0\) to \(G=0\), so a denominator coprime to \(G\) remains legal. Passive coefficient poles and the two chart boundaries also cannot contain \(F=0\). Clearing these poles and averaging for parity therefore gives a strict certificate at every positive \(q\).

::: remark reflection-targets Other invariant targets

For this sextic, [@two-reflection-support] gives certificate existence for every invariant target. The proof of [@binary-blocks] combines the explicit construction above with other contact densities.

:::

## 4.8 Coefficient differentiation

::: proposition coefficient-differentiation Raising the pole order

Write

\[
K_q(F,A;v)=A-q\cdot v(F)+F\cdot\operatorname{div}v,
\qquad F_t=F+t\cdot T,
\]

and suppose \(A\) is independent of \(t\). Assume that \(v_q(t)\) is defined in a coefficient family regular at \(t=0\); a dot denotes its coefficient derivative there. Put

\[
W=\frac{q\cdot T\cdot v_q-F\cdot \dot v_q}{q+1}.
\]

Then

\[
K_{q+1}(F,A\cdot T;W)
=T\cdot K_q(F,A;v_q)-\frac{F}{q+1}\cdot
\left.\partial_tK_q(F_t,A;v_q(t))\right|_{t=0}.
\]

Consequently,

\[
K_q(F_t,A;v_q(t))=F_t^{q+1}\cdot R_t
\quad\Longrightarrow\quad
K_{q+1}(F,A\cdot T;W)=-\frac{F^{q+2}\cdot \dot R}{q+1}.
\]

:::

*Proof.* Expand the two terms on the right by the product rule. Substitution of the family identity cancels the terms in \(T\cdot F^{q+1}\cdot R_0\). The component degree increases from \(6q-5\) to \(6(q+1)-5\), and the required character is preserved when \(T\) is even. If \(v_q(t)=N(t)/D(t)\), with polynomial \(N,D\) coefficientwise regular at zero and \(D(0)\) coprime to \(F\), then \(W\) has a legal denominator dividing \(D(0)^2\). This uses a denominator for the whole family; cancellation in \(v_q(0)\) need not persist in its derivative. The operation requires a coefficient family or a derivation on its coefficient field; an isolated certificate does not supply its derivative.

For the normalized input \(q\cdot v_q(t)(F_t)=A\), \(\operatorname{div}v_q(t)=0\), the Euler correction

\[
v_{q+1}=W-\frac{v_q(T)}{6(q+1)}\cdot E_6
\]

retains both separate identities. Indeed, \(W(F)=(A\cdot T+F\cdot v_q(T))/(q+1)\) and \(\operatorname{div}W=v_q(T)\). Since \(v_q(T)\) has degree \(6q\), the Euler correction has value \(F\cdot v_q(T)/(q+1)\) on \(F\) and divergence \(v_q(T)\). Thus \((q+1)\cdot v_{q+1}(F)=A\cdot T\) and \(\operatorname{div}v_{q+1}=0\).

## 4.9 Creating a reflection on a finite cover

An involution on a finite cover can simplify the integration of a rational form. There are two steps. First one needs a primitive on the quotient. Then one must check which source its pullback gives after trace. We prove the integration statement first, then compute the trace for an exchange of coordinates.

### Polynomial integration on a finite parameterization

::: proposition polynomial-integration Integration and descent

Let \(K\) be a function field of transcendence degree \(n\) over a fixed characteristic-zero field \(k\). Suppose a finite separable extension \(L/K\) has a presentation \(L=E(t)\), where \(E/k\) has transcendence degree \(n-1\), and a rational top form \(\omega\) on \(K\) pulls back to

\[
\omega_L=\left(\sum_{j=0}^m c_j\cdot t^j\right)\cdot dt\wedge\eta,
\qquad c_j\in E,
\qquad \eta\in\Omega_E^{n-1}.
\]

Then

\[
\beta=\left(\sum_{j=0}^m\frac{c_j\cdot t^{j+1}}{j+1}\right)\cdot \eta
\quad\text{satisfies}\quad d\beta=\omega_L.
\]

Thus \([L:K]^{-1}\cdot \operatorname{Tr}_{L/K}\beta\) is a primitive of \(\omega\) on \(K\).

:::

*Proof.* Terms differentiated in \(E\) vanish after wedging with its top form \(\eta\). Differentiation in \(t\) gives the displayed identity, and [@trace-on-forms] gives the assertion over \(K\). ∎

For a rational coefficient in \(t\), integration in that variable alone is possible exactly when the associated differential on \(\mathbb P^1_E\) has zero residues ([@curve-residue-sequence]). The full equation also allows derivatives in \(E\).

A dominant family of polynomial curves can provide the presentation \(E(t)\). For a hypersurface \(H=0\), a polynomial normal \(\psi(t)\) satisfying \(\nabla H(\phi(t))\cdot\psi(t)=1\), together with the curve tangent and independent endpoint derivatives, supplies the residue-volume determinant. The Piola identity then tests whether the pulled-back source has the polynomial form above. Dominance, finiteness, a nonzero determinant, and polynomiality of the source must all be established. The existence of a rational curve alone does not give this integration theorem for arbitrary rational densities.

### Selecting a source by trace

Let \(f(X)\) be a ternary sextic and \(L_0(X),L_2(X)\) quartics, and consider

\[
F=f(X)+Y_0^6+Y_1^6+Y_2^6
  +Y_1\cdot \bigl(Y_0\cdot L_0(X)+Y_2\cdot L_2(X)\bigr).
\]

Adjoin \(T^6=Y_0^6+Y_2^6\), set \(\alpha=Y_0/T\), \(\beta=Y_2/T\), and write \(y=Y_1\). The base is the Fermat curve \(\alpha^6+\beta^6=1\). Over its function field, the equation is symmetric in \(y,T\). The quotient by exchange and simultaneous sign change, with \(S=y^2+T^2\), \(P=y\cdot T\), is

\[
H=f(X)+P\cdot \bigl(\alpha\cdot L_0(X)+\beta\cdot L_2(X)\bigr)
  +S^3-3\cdot S\cdot P^2.
\]

Its coordinate weights are \((1,1,1,2,2)\). We now compute the trace of a source under this map.

Choose \(\beta\) as a coordinate on the Fermat base. For the full physical-to-quotient map, including this base coordinate, the Jacobian is

\[
J_c=\frac{2\cdot \alpha^5\cdot (T^2-y^2)}{T}.
\]

It includes the derivatives of the ratios \(\alpha,\beta\). Suppose the quotient has a residue primitive for a polynomial source \(B\). Choose a common normal coordinate, say \(X_0\). If

\[
J_c\cdot B=A-C\cdot t,\qquad
J_c\cdot \partial_{X_0}B=\partial_{X_0}A-(\partial_{X_0}C)\cdot t,
\qquad \operatorname{Tr}(t)=0,
\]

where \(A,C\) are physical functions and the trace is normalized over the physical function field, Piola transport and trace give the source associated with \(A\). Both displayed source identities matter because a differentiated residue depends on \(B\) and its normal derivative.

For example,

\[
B=\frac{X_0^3\cdot S}{2\cdot \alpha^2}
\quad\Longrightarrow\quad
J_c\cdot B=X_0^3\cdot Y_0^3-X_0^3\cdot Y_0^3\cdot Y_1^4\cdot T^{-4}.
\]

The deck action sends \((T,\alpha,\beta)\) to \((\zeta\cdot T,\zeta^{-1}\alpha,\zeta^{-1}\beta)\), with \(\zeta^6=1\), while fixing all physical coordinates. The correction has a nontrivial deck character and hence trace zero.

::: remark exchange-support Divisor support for the family

The trace calculation assumes a quotient primitive. For the ambient form, [@weighted-integration] supplies one directly since the degree \(6\) is less than the sum of the weights \(7\). Combining the exchange with a cyclic quotient gives primitives for every odd numerator ([@even-polynomial-quotients]). For smooth \(F\), [@cyclic-six] deduces invariant divisor support for the whole family.

:::

### Clearing a residue primitive

The remaining step is independent of the cover. On a hypersurface \(F=0\), put \(g_i=\partial_iF\), with \(g_0\ne0\) in its function field, and let

\[
\mathcal E_i=\partial_i-\frac{g_i}{g_0}\cdot \partial_0
\qquad(i>0).
\]

Suppose \(w_i=n_i/d\), with \(d\ne0\) in this field, satisfies

\[
\frac{\partial_0A}{g_0}-\frac{A\cdot \partial_0g_0}{g_0^2}
+\sum_{i>0}\left(\mathcal E_i(w_i)-w_i\cdot \frac{\mathcal E_i(g_0)}{g_0}\right)=0.
\]

For polynomial representatives define

\[
D=g_0\cdot d,\qquad
N_0=A\cdot d-\sum_{i>0}g_i\cdot n_i,\qquad
N_i=g_0\cdot n_i\quad(i>0).
\]

Then \(N(F)=A\cdot D\) identically. The residue equation says that \(D\cdot\operatorname{div}N-N(D)\) vanishes modulo \(F\), so it is \(F\cdot Q\) for some polynomial \(Q\). The cleared pole-one defect is therefore \(F^2\cdot Q\). If \(F\) is irreducible, nonvanishing of \(g_0\cdot d\) in its function field gives denominator legality.

::: lemma homogeneous-extraction Finite homogeneous extraction

Let \(F,A\) be sextics, with \(F\) irreducible. Write \(B_D(N)=D\cdot\operatorname{div}N-N(D)\). Suppose \(N(F)=A\cdot D\), \(F\mid B_D(N)\) and \(F\nmid D\). Then there is a homogeneous pole-one certificate for \((F,A)\).

:::

*Proof.* First make the lowest nonzero homogeneous component of the denominator legal. Discard the components of \(D\) below the first one nonzero modulo \(F\), obtaining \(D'=D+F\cdot U\). Replace the field \(V=N/D\) by
\[
V'=\frac{D}{D'}\cdot V+\frac{F\cdot U\cdot A}{g_0\cdot D'}\cdot\partial_0.
\]
Then \(V'(F)=A\), and \(V'-V=F\cdot W\) with \(W(F)=0\). Hence \(\operatorname{div}V'\) still vanishes modulo \(F\). The initial component of \(g_0\cdot D'\) is prime to \(F\).

Write \(D,N\) for the denominator and numerator of this presentation. Let \(h\) be the initial component of \(D\), of degree \(e\). For \(p=e+2\) put
\[
S=\sum_{i=0}^{p-1}h^i\cdot(h-D)^{p-1-i},\qquad
H=h^p,\qquad U=(h-D)^p.
\]
Then \(D\cdot S=H-U\). Put \(V=S\cdot N\). By linearity in the denominator and the product rule,
\[
V(F)=A\cdot(H-U),\qquad B_H(V)=S^2\cdot B_D(N)+B_U(V).
\]
The terms of \(U\) start in degree at least \(p(e+1)\), and those of \(V\) in degree at least \((p-1)e\). Differentiation lowers degree by at most one, so \(B_U(V)\) starts in degree at least \(2pe+p-e-1>2pe\). Taking degrees \(pe+6\) and \(2pe\) in the two identities gives, for \(M=[V]_{pe+1}\),
\[
M(F)=A\cdot H,\qquad F\mid B_H(M).
\]
Here we used homogeneity of the ideal \((F)\). This gives a homogeneous pole-one certificate. The averaging in [@diagonal-symmetry] gives the involution character when required. ∎

**A smaller denominator for residue representatives.** In the residue calculation above one may truncate \(d\) before forming \(N\). This leaves the fractions \(n_i/d\) unchanged on \(F=0\). Let \(h\) be the first component of \(d\) nonzero modulo \(F\), of degree \(j\), and retain only terms of degree at least \(j\) in \(d\). Use the same geometric sum with \(d\) in place of \(D\) and \(p=j+2\). Now
\[
D=g_0\cdot d,\qquad H=g_0\cdot h^p,\qquad U=g_0\cdot(h-d)^p.
\]
Again \(D\cdot S=H-U\). With \(m=\deg H=5+pj\), the components of \(S\cdot N\) start in degree at least \(m-j\) since each \(N_i\) starts in degree at least five. Thus \(B_U(S\cdot N)\) starts in degree at least \(2m+p-j-1=2m+1\). The same extraction gives denominator \(g_0\cdot h^{j+2}\). Applying the general construction directly to \(g_0\cdot d\) with the same normal coordinate would give \((g_0^2\cdot h)^{j+12}\). Both denominators have the same reduced support.

## 4.10 A cyclic quotient and its density character

The family in [§4.9](#selecting-a-source-by-trace) also admits a cyclic quotient. Let \(g\) fix \(X\) and act on \((Y_0,Y_1,Y_2)\) with weights \((5,1,5)\) modulo six. Its invariant coordinates on a rational open include

\[
p=Y_0\cdot Y_1,\qquad v=Y_1\cdot Y_2,\qquad
\lambda=\frac{Y_1^3}{Y_0^3+i\cdot Y_2^3},\qquad i^2=-1.
\]

Over \(k=\mathbb C(\lambda)\), the equation becomes

\[
K=f(X)+L_0(X)\cdot p+L_2(X)\cdot v
  +(\lambda+\lambda^{-1})\cdot p^3
  +i\cdot (\lambda-\lambda^{-1})\cdot v^3.
\]

For \(\theta=(X_0,X_1,X_2,p,v,\lambda)\), direct differentiation gives

\[
K(\theta)=F,\qquad \det(d\theta)=-6\cdot \lambda\cdot Y_1.
\]

This determinant determines the source on the quotient. For a sextic monomial \(A=M(X)\cdot Y_0^aY_1^bY_2^c\) whose residue is \(g\)-invariant, put \(e=b-a-c-1\). The invariant condition is \(e\equiv0\pmod6\), because the volume form contributes the character \(\zeta^5\). The two possible exponents are \(e=0,-6\), and

\[
\frac{A}{\det(d\theta)}=
\begin{cases}
-\dfrac{M(X)\cdot p^a\cdot v^c}{6\cdot \lambda},&e=0,\\[6pt]
-\dfrac{M(X)\cdot p^a\cdot v^c}{6\cdot \lambda^2\cdot (p^3+i\cdot v^3)},&e=-6.
\end{cases}
\]

The second expression uses \(Y_1^6=\lambda\cdot (p^3+i\cdot v^3)\). Its denominator disappears on splitting the numerator between two charts. Indeed \(e=-6\) forces \(b=0\) and \(a+c=5\). Either \(p^3\) or \(v^3\) divides \(p^a\cdot v^c\), so
\[
 p^a\cdot v^c\in(p^3,v^3)=(p^3+i\cdot v^3,p^3-i\cdot v^3).
\]
Split the monomial accordingly. Use \(\lambda\) on the first summand and \(Y_1^3/(Y_0^3-i\cdot Y_2^3)\) on the second. Both densities are now polynomial over their respective parameter fields.

### Suspending a weighted core primitive

::: proposition core-suspension Suspension of a core primitive

Let

\[
F=H(x_0,x_1,x_2,x_3)+B(s,t),
\]

where \(H,B\) are nonzero homogeneous sextics over a characteristic-zero field, and let \(A\) be a homogeneous core sextic. Suppose a rational core field \(U=M/G\), homogeneous of degree seven, solves the [twisted-divergence equation of Chapter 1](01-support-and-certificates.md#twisted-divergence-and-singular-specialization) at twist \(\alpha=5/3\):

\[
\mathcal D_{H,5/3}(U)=\operatorname{div}U-\frac{5}{3\cdot H}\cdot U(H)=A.

\]

Here \(G\ne0\) is a homogeneous core polynomial and each component of \(M\) has degree \(\deg G+7\). Equivalently,

\[
3\cdot H\cdot \bigl(G\cdot\operatorname{div}M-M(G)\bigr)-5\cdot G\cdot M(H)=3\cdot H\cdot G^2\cdot A.
\]

Put

\[
\begin{aligned}
K&=M(H),& C&=3\cdot H\cdot G\cdot A+2\cdot K,\\
D&=18\cdot H\cdot B\cdot G,& N&=(-12\cdot B\cdot M,s\cdot C,t\cdot C).
\end{aligned}
\]

Then

\[
N(F)=A\cdot D,\qquad D\cdot\operatorname{div}N-N(D)=-72\cdot B\cdot G\cdot C\cdot F.

\]

:::

*Proof.* The binary Euler identity gives \(s\cdot B_s+t\cdot B_t=6\cdot B\), so \(N(F)=-12\cdot B\cdot K+6\cdot B\cdot C=A\cdot D\). Product-rule expansion of the divergence numerator gives

\[
\begin{aligned}
&-216\cdot H\cdot B^2\cdot\bigl(G\cdot\operatorname{div}M-M(G)\bigr)\\
&\quad +216\cdot B^2\cdot G\cdot K-72\cdot H\cdot B\cdot G\cdot C.
\end{aligned}
\]

Substituting the cleared twisted-divergence equation gives the asserted multiple of \(F\). The cleared pole-one equation is therefore \(F^2\cdot (-72\cdot B\cdot G\cdot C)\), as allowed in Chapter 1. Its denominator has degree \(\deg G+12\), and the numerator components have degree one more. Every irreducible factor of a core polynomial remains prime after adjoining \(s,t\); it cannot divide \(H+B\), since a nonzero binary coefficient of \(B\) is a scalar. The corresponding argument for binary factors shows \(\gcd(D,F)=1\). Thus any supplied \(U\) gives a legal certificate. Involution averaging is available when \(F,A\) have the required characters. ∎

The coefficient \(5/3\) has a differential meaning. On an affine core chart let \(h=H(x,1,y,z)\), \(a=A(x,1,y,z)\), and \(w^3=-h\). For a rational three-component field \(W\),

\[
d\left(\frac{\iota_W(dx\wedge dy\wedge dz)}{w^5}\right)
=\frac{\operatorname{div}W-5\cdot W(h)/(3\cdot h)}{w^5}
 \,dx\wedge dy\wedge dz.
\]

If this equals \(a\,dx\wedge dy\wedge dz/w^5\), then \(U=x_1^7\cdot (W_x,0,W_y,W_z)(x_0/x_1,x_2/x_1,x_3/x_1)\) satisfies the hypothesis of [@core-suspension]. A common homogeneous denominator supplies \(M,G\). The suspension requires this primitive. Its existence for a given core source is a separate question.

### Moving-point currents on a cubic cover

Let \(K=k(r,s)\) in characteristic zero, let

\[
P(t)=\sum_{i=0}^3p_i\cdot t^{2i},\qquad p_i\in K,
\qquad w^3=-P(t),
\]

and let \(L/K\) be a finite separable extension containing nonzero \(\alpha,\beta\) with \(\beta^3=-P(\alpha)\). All identities take place in the function field, with every displayed denominator nonzero. Derivations in \(r,s\) extend uniquely to \(L\). Take a **closed** algebraic one-form

\[
\eta=U\,dr+V\,ds\in\Omega^1_{L/k},
\qquad \partial_rV=\partial_sU,
\]

and define the logarithmic current

\[
\Theta=\frac{\beta^2}{w^2}
 \bigl(d\log(t-\alpha)-d\log(t+\alpha)\bigr).
\]

Suppose for a moment that \(P\) is squarefree of degree six. On the complete curve over \(L\) this is a differential of the third kind. After adjoining the cube roots of unity its relative residues are
\[
\operatorname{res}_{(\alpha,\zeta\beta)}\Theta=\zeta,\qquad
\operatorname{res}_{(-\alpha,\zeta\beta)}\Theta=-\zeta,\qquad \zeta^3=1.
\]
Indeed \(dt/w^2\) is regular at the branch points, and \(w\) has poles of order two at infinity. The six indicated points are therefore the only poles. Thus \(\eta\wedge\Theta\) lifts the trace-zero tuple with entries \(\pm\zeta\eta\) in [@moving-point-criterion]. Its derivative represents the boundary in \(H^2_\nabla(L,H^1_{\mathrm{dR}}(C/L))\), where \(C\) is the complete curve. This explains the closedness condition and the inclusion of differentials of the moving coordinates. The criterion allows arbitrary finite sets of points. Here the two symmetries \(t\mapsto-t\) and \(w\mapsto\zeta w\) select a particular tuple.

::: proposition moving-source The three source coefficients

Without any smoothness assumption on the curve, set

\[
\begin{aligned}
Z&=U\cdot\alpha_s-V\cdot\alpha_r,\qquad
R_i=U\cdot\partial_s p_i-V\cdot\partial_r p_i,\\
T&=\frac{P_t(\alpha)\cdot Z+\sum_iR_i\cdot\alpha^{2i}}{P(\alpha)},\\
m_i&=\alpha\cdot(p_i\cdot T-R_i)-2i\cdot p_i\cdot Z.
\end{aligned}
\]

With
\[
b_0=m_1+\alpha^2\cdot m_2+\alpha^4\cdot m_3,\qquad
b_1=m_2+\alpha^2\cdot m_3,\qquad b_2=m_3,
\]
the source is given by
\[
d(\eta\wedge\Theta)
=\frac{4\cdot\beta^2}{3\cdot w^5}
\cdot\left(b_0+b_1\cdot t^2+b_2\cdot t^4\right)
\,dt\wedge dr\wedge ds.
\]

:::

*Proof.* In the order \((t,r,s)\), write \(\eta\wedge\Theta=\iota_q(dt\wedge dr\wedge ds)/w^2\), where

\[
q=\frac{2\cdot \beta^2}{t^2-\alpha^2}\cdot (-t\cdot Z,\alpha\cdot V,-\alpha\cdot U).
\]

Closedness cancels the \(V_r-U_s\) term. Differentiating \(\beta^3=-P(\alpha)\) then gives \(\operatorname{div}q=-4\cdot \beta^2\cdot \alpha\cdot T/[3(t^2-\alpha^2)]\). Since \(w^{-2}/P=-w^{-5}\), the derivative of this current is \(-[P\cdot\operatorname{div}q-2\cdot q(P)/3]/w^5\) times the volume form. Its numerator is
\[
\begin{aligned}
&\frac{4\cdot\beta^2}{3\cdot(t^2-\alpha^2)}
 \cdot\left[\alpha\cdot P(t)\cdot T-\alpha\cdot\sum_iR_i\cdot t^{2i}-t\cdot P_t(t)\cdot Z\right]\\
&\qquad=\frac{4\cdot\beta^2}{3\cdot(t^2-\alpha^2)}\cdot\sum_i m_i\cdot t^{2i}.
\end{aligned}
\]

The sum vanishes at \(t=\pm\alpha\) by the definition of \(T\). Division by \(t^2-\alpha^2\) gives the three coefficients in [@moving-source]. Thus the derivative has no remaining moving-section denominator. ∎

::: corollary traced-source The traced source

Apply the normalized trace of [@trace-on-forms] to the current, equivalently to its flux \(q\). If \(n=[L:K]\), the three source coefficients are
\[
c_j=\frac{4}{3\cdot n}\cdot\operatorname{Tr}_{L/K}
\left(\beta^2\cdot b_j\right),\qquad j=0,1,2.
\]

The same statement holds for a finite étale algebra, with \(n\) its rank. Algebraic coordinates in \(L\) need not be constant under the base derivations; uniqueness of their extensions is precisely what makes trace commute with differentiation. Put \(\bar q=\operatorname{Tr}(q)/n\). The rational field \(W=-P\cdot\bar q\) satisfies

\[
\operatorname{div}W-\frac{5}{3\cdot P}\cdot W(P)=c_0+c_1\cdot t^2+c_2\cdot t^4.
\]

:::

This supplies the exact input for [@core-suspension] after the required coordinate and density transport. Finite sums with constant coefficients preserve closedness; a more general multiplier must satisfy \(d(f\cdot \eta)=0\). A pointwise span of the three source coefficients over \(K\) alone does not supply this compatibility.

::: remark closed-source Sources of closed forms

Closed forms pulled back from a positive-genus parameter curve give a useful source of \(\eta\); they need not be exact or logarithmic. The [norm-contact residue construction](11-weighted-threefolds.md#113-normal-obstructions-and-residue-forms) supplies canonically normalized examples, and [§9.1](09-binary-blocks.md#an-elliptic-differential-behind-the-two-contact-field) gives an elementary elliptic specialization.

:::

The distinction from cohomological support remains essential. A cylinder correspondence may cover a Hodge subspace without its composition with pullback being the identity. Moreover the affine current must be compared across projective charts before identifying its source with that compact correspondence. For example, under \(t'=1/t\), \(\alpha'=1/\alpha\), \(w'=w/t^2\), \(\beta'=\beta/\alpha^2\),

\[
\Theta'-\Theta
=\frac{2\cdot \beta^2(t^2+\alpha^2)}{\alpha^4w^2}
 (\alpha\,dt-t\,d\alpha).
\]

The moving-section poles cancel in this difference, but parameter poles and chart boundaries still require their overlap corrections. The formula of [@traced-source], when verified as a rational-function identity, directly gives an exact source. A cohomological spanning assertion by itself gives no such formula.

## 4.11 Moving cubic maps and Jacobian residue transport

A genus-one curve can have a useful map to its Jacobian even when the curve has no chosen rational origin. For a family of cubics, this map varies with the coefficients. Transporting a differentiated residue requires both its invariant differential and the correction caused by that variation.

### Change of normal density

For commuting tangent derivations \(\partial_i\) and a nonzero normal derivative \(g\), write

\[
\operatorname{ResDiv}_g(w)
 =\sum_i\partial_iw_i-\frac{\sum_iw_i\cdot \partial_i g}{g}
 =g\cdot \sum_i\partial_i(w_i/g).
\]

If \(M\) is the coordinate Jacobian, \(N=M^{-1}\), and the new normal derivative is \(h\), then

\[
\operatorname{ResDiv}_g\left(\frac gh\cdot \det(M)\cdot N\cdot w\right)
 =\frac gh\cdot \det(M)\cdot \operatorname{ResDiv}_h(w).
\]

The identity with density \(h\) is the Piola identity of [@cofactor-transport]; multiplying the vector by \(g/h\) changes the density to \(g\). Both the normal ratio and the determinant are required, and derivatives of parameter ratios are part of the coordinate calculation.

For a balanced numerator there is a direct normal-chart identity. Let \(p,q\) be two coordinates, put \(f=F_p\), \(g=F_q\), and take \(A=B\cdot p\cdot q\) with \(B\) independent of \(p,q\). Define

\[
\begin{gathered}
G=p\cdot f+q\cdot g,\qquad D=\partial_q-\frac gf\cdot\partial_p,\\
H=p^2\cdot F_{pp}+2\cdot p\cdot q\cdot F_{pq}+q^2\cdot F_{qq}.
\end{gathered}
\]

When \(f,G\ne0\), the correction \(C=-B\cdot p\cdot q^2/G\) satisfies

\[
\frac{A_p}{f}-\frac{A\cdot F_{pp}}{f^2}
 =\frac{A\cdot (3\cdot G-H)}{G^2}+D(C)-C\cdot \frac{D(f)}{f}.
\]

Expanding both sides by the product and quotient rules proves the identity. The last two terms are the residue divergence of a vector with \(q\)-component \(C\), giving the correction for the change of normal.

### First variation of a Weierstrass map

Let \(D\) be a tangent derivation on a characteristic-zero field. Suppose

\[
\eta^2=\xi^3+a\cdot \xi+b,\qquad Da=Db=0,
\qquad \frac{D\xi}{2\eta}=\frac m g,
\]

with \(m,g,\eta\ne0\). A dot denotes a compatible first variation fixing the tangent coordinate and \(m\). Differentiating gives

\[
2\cdot \eta\cdot \dot\eta=(3\cdot \xi^2+a)\cdot \dot\xi+\dot a\cdot \xi+\dot b,
\qquad
\frac{D\dot\xi}{2\eta}-\frac{D\xi\cdot \dot\eta}{2\eta^2}
 =-\frac{m\cdot \dot g}{g^2}.
\]

Differentiate the curve equation with \(D\), substitute these relations, and collect terms:

\[
\boxed{\frac{\dot g}{g}
 =\frac{\dot a\cdot \xi+\dot b}{2\eta^2}
  -\frac g m\cdot D\left(\frac{\dot\xi}{2\eta}\right).}
\]

The last term is the exact differential correction produced by the moving map. These hypotheses can be established at a single coefficient value using dual numbers \(K[\epsilon]/(\epsilon^2)\): prove the curve and differential identities for the first-order deformation and compare their two coefficients. Differentiation in an auxiliary coefficient need not be a derivation on the already specialized function field.

### Reducing a source variation

A volume-preserving coordinate change can simplify both a cubic and its required first variation. Let \(U\) be homogeneous, let \(Q\) have the same degree, and let \(v(x)=M\cdot x\) with \(\operatorname{tr}M=0\). For \(\epsilon^2=0\),

\[
(U+\epsilon\cdot Q)(x+\epsilon\cdot v(x))
 =U+\epsilon\cdot\left(Q+\sum_i v_i\cdot U_{x_i}\right),
\qquad \det(1+\epsilon\cdot M)=1.
\]

Thus the source variation may be reduced modulo these Jacobian directions before applying a covariant formula for the Jacobian curve. The coordinate change and its normal correction remain part of the residue calculation. For a derivation \(\delta\) and \(g\ne0\), the relevant scalar identity is

\[
\delta\!\left(\frac{h-c\cdot g}{g}\right)
 =\delta\!\left(\frac h g\right)-\delta c.
\]

When \(\delta c=0\), replacing \(h\) by \(h-c\cdot g\) preserves the complete normal expression \((\delta h)/g-h\cdot \delta g/g^2\). Otherwise the correction \(-\delta c\) must be retained. Finite separable extensions used to choose coordinates carry the extended derivations, and normalized trace descends a primitive for an original-field source. The surface quotient in [Chapter 14](14-coefficient-families.md) gives one application.

## 4.12 Integration on variable levels

The integration argument in [@polynomial-integration] suggests looking for curves along which all denominators are constant. A degree count gives such curves through the generic point, with room to prescribe several levels at once.

::: theorem weighted-integration Weighted integration

Let \(k\) have characteristic zero. Give \(z_1,\ldots,z_n\) arbitrary positive integral weights \(w_i\). Let \(W_1,\ldots,W_r\in k[z]\) have weighted degrees bounded respectively by nonnegative integers \(d_1,\ldots,d_r\). Suppose
\[
 \sum_{\nu=1}^r d_\nu < \sum_{i=1}^n w_i .
\]
For every polynomial \(A\in k[z]\) there is a rational vector field \(V\) over \(k\) such that
\[
 V(W_\nu)=0\quad(1\le\nu\le r),\qquad \operatorname{div}V=A .
\]
With \(\Omega=dz_1\wedge\cdots\wedge dz_n\), the same field gives
\[
 d\bigl(R\cdot\iota_V\Omega\bigr)=R\cdot A\cdot\Omega
\]
for every \(R\in k(W_1,\ldots,W_r)\), even for \(R\) algebraic over this field on a finite cover. Indeed the extended derivation kills \(R\) by separability. In particular this integrates arbitrary products of powers of the levels, including fractional powers of nonzero levels.

:::

The polynomials may be inhomogeneous and the levels singular. There is no bound on the degree of \(A\). Exactness is in the rational function field, so the primitive may have additional poles.

### Curves through the generic point

*Proof.* At the generic point \(x=(x_1,\ldots,x_n)\) of affine space seek
\[
 C_i(t)=x_i+\sum_{h=1}^{w_i} b_{ih}\cdot t^h,\qquad
 W_\nu(C(t))=W_\nu(x).
\]
The positive coefficients give at most \(\sum_\nu d_\nu\) equations in \(\sum_i w_i\) unknowns, all vanishing at the origin. Over an algebraic closure of \(k(x)\) their common zero locus has positive dimension by Krull's height theorem. Choose a nonzero solution and take the finite extension \(L/k(x)\) generated by its coefficients.

Choose a nonconstant coordinate \(C_i\), adjoin a root \(r\) of it to \(L\), and replace \(C(t)\) by \(C(r\cdot t)\). Thus \(C(0)=x\) and \(C_i(1)=0\). Extend the coordinate derivations uniquely to \(L\) and put
\[
 J(t)=\left(\partial_{x_j}C_i(t)\right)_{ij},\qquad
 U(t)=\operatorname{adj}(J(t))\cdot C'(t).
\]
The derivatives include the variation of all coefficients, including the chosen root. In particular \(J(0)=I\) and \(J(1)\) has a zero row.

For any polynomial \(P\), the chain rule and \(J\cdot U=\det(J)\cdot C'\) give
\[
 U(P(C))=\det(J)\cdot\partial_t P(C).
\]
Taking \(P=W_\nu\) shows that \(U\) kills every \(W_\nu(x)\). Also
\[
 \operatorname{div}_x\!\left(A(C)\cdot U\right)
 =\partial_t\!\left(A(C)\cdot\det J\right).
\]
Indeed \(U_j\) is the determinant with column \(j\) replaced by \(C'\). In \(\sum_j\partial_{x_j}U_j\), differentiating the replaced columns gives \(\partial_t\det J\). The remaining terms cancel in pairs by commutation of mixed derivatives and alternation. Apply the preceding identity with \(P=A\) for the density term.

Consequently
\[
 V=-\frac{1}{[L:k(x)]}\operatorname{Tr}_{L/k(x)}
 \left(\int_0^1 A(C(t))\cdot U(t)\,dt\right)
\]
has divergence \(A(x)\) and kills all the levels. The integral is coefficientwise polynomial integration in characteristic zero, and normalized trace commutes with the extended derivatives. ∎

The dimension argument itself works at every geometric point. In particular, through a general point of each irreducible component of a joint level there passes a nonconstant polynomial curve in that component. Choose the point off the other components.

### Two polynomial quotients in even degree

The exchange in [§4.9](#49-creating-a-reflection-on-a-finite-cover) and the cyclic quotient in [§4.10](#410-a-cyclic-quotient-and-its-density-character) have the same weights. Together they integrate every odd numerator in a family of arbitrary even degree.

::: theorem even-polynomial-quotients

Let \(n=2m\ge4\), take \(n-3\) variables \(x\), one variable \(y\) and two variables \(z=(z_0,z_1)\). Over \(\mathbb C\) consider
\[
 F=f_n(x)+a\cdot y^n+B_n(z)+\sum_{i=1}^m H_{n-2i,i}(x,y\cdot z),
\]
where the subscripts denote degrees in the indicated blocks, \(a\ne0\) and \(B_n\) is squarefree. For every polynomial \(A\) odd under \((y,z)\mapsto(-y,-z)\), a rational field \(V\) satisfies
\[
 V(F)=0,\qquad \operatorname{div}V=A.
\]
Consequently the same field integrates \(A\) against any rational function of \(F\). No smoothness of \(F=0\) is required.

:::

*Proof.* Write a summand of \(A\) as \(M(x)\cdot y^j\cdot L_k(z)\), with \(L_k\) binary homogeneous of degree \(k\) and \(j+k\) odd. In both constructions the last coordinate is a parameter. Over its coefficient field the remaining coordinates have weights \((1^{n-3},2,2)\) of sum \(n+1\), and the equation has weighted degree \(n\). Thus [@weighted-integration] applies to every polynomial density in these coordinates.

For a change of coordinates with Jacobian \(J\), extend the relative field by zero in the parameter direction. Pull back its contraction with the coordinate volume, including the parameter differential. This gives a field tangent to \(F\) with divergence \(J\cdot U\) for relative density \(U\). Indeed exterior differentiation pulls back the divergence identity, and wedging with \(dF\) pulls back tangency. Normalized trace preserves both identities.

**When \(n\nmid j-k-1\).** Adjoin \(T^n=B_n(z)/a\), put \(r=z_1/z_0\), \(\alpha=z_0/T\) and \(c=(\alpha,r\cdot \alpha)\). The extension has degree \(n\) by Eisenstein at a simple factor of \(B_n\). Over \(\mathbb C(r,\alpha)\) use \(S=y^2+T^2\), \(P=y\cdot T\). The mixed terms depend on \(y\cdot z=P\cdot c\), and \(y^n+T^n\) is polynomial in \(S,P^2\). Since \(dz_0\wedge dz_1=\alpha^2\cdot T\,dT\wedge dr\), take
\[
\begin{aligned}
 J&=\det\frac{\partial(S,P,r)}{\partial(y,z_0,z_1)}
   =\frac{2(y^2-T^2)}{\alpha^2\cdot T},\\
 U&=\frac{\alpha^2\cdot M\cdot L_k(c)}2\cdot
 \frac{y^j\cdot T^{k+1}-T^j\cdot y^{k+1}}{y^2-T^2}.
\end{aligned}
\]
The exponents \(j,k+1\) have the same parity. Removing the common power of \(P\) leaves a divided difference in \(y^2,T^2\), symmetric and polynomial. Thus \(U\) is admissible. The product \(J\cdot U\) is the desired summand times \(1-(y/T)^{k+1-j}\). The second term has trace zero under \(T\mapsto\zeta_n\cdot T\).

**When \(j-k-1=nh\).** Write \(B_n=D\cdot E\) with coprime binary forms of degree \(m\). Set
\[
\begin{gathered}
 p=y\cdot z,\qquad \lambda=\frac{y^m}{D(z)},\\
 \det\frac{\partial(p_0,p_1,\lambda)}{\partial(y,z_0,z_1)}=n\cdot \lambda\cdot y.
\end{gathered}
\]
Indeed \(y^n=\lambda\cdot D(p)\), so at fixed \(p\) the logarithmic derivative of \(\lambda\) in \(y\) is \(n/y\). Now
\[
\begin{aligned}
 F&=f_n(x)+a\cdot \lambda\cdot D(p)+\lambda^{-1}\cdot E(p)\\
  &\quad+\sum_i H_{n-2i,i}(x,p),\\
 U&=\frac{M\cdot L_k(p)}{n\cdot \lambda}\cdot(\lambda\cdot D(p))^h .
\end{aligned}
\]
This density works directly for \(h\ge0\). If \(h=-s<0\), then \(k=j+ns-1\ge 2ms-1\). In these degrees the ideal \((D^s,E^s)\) contains every binary form. Indeed the quotient by this regular sequence has Hilbert series \((1+t+\cdots+t^{ms-1})^2\). Write \(L_k=D^s\cdot L'+E^s\cdot L''\). Use the displayed chart on the first summand and interchange \(D,E\) on the second. Each denominator cancels, completing the proof. ∎

::: remark cyclic-six-application

For \(n=6\), [@cyclic-six] deduces invariant divisor support for the full cyclic-six family.

:::

### Moving Weierstrass equations

For weights \((1,1,3,8,12)\) on \((p,q,m,X,Y)\) the degree bound is \(24\). It includes
\[
W=Y^2-X^3-P\cdot X-Q,\qquad
\deg_w P\le16,\qquad \deg_w Q\le24
\]
with arbitrary \(P,Q\) in \(p,q,m\). Thus every polynomial numerator over any power of this Weierstrass equation gives a rationally exact five-form.

Suppose a change of variables over a finite extension takes \(A\cdot\Omega/(U+h\cdot B)\) to such a form, working over \(k(h)\) with \(A,U,B\) independent of \(h\) and \(U\ne0\). Pull the primitive back to the common extension and descend it by normalized trace in the original coordinates. Its coefficient of \(h^j\) for \(j\ge0\) is a primitive of
\[
\frac{(-B)^j\cdot A}{U^{j+1}}\,\Omega.
\]
The coordinate change may itself depend on \(h\). In this order the Laurent coefficient includes its variation automatically.

## 4.13 Contact lines at the critical degree

### Letting one level vary

The strict bound in [@weighted-integration] is sharp. For \(W=z_1\cdots z_n\) with unit weights, \(\Omega/W\) has iterated residue one at the coordinate flag, whereas every rational exact form has iterated residue zero.

Suppose now that \(\sum_\nu d_\nu=\sum_i w_i\) and \(W_1\) is nonconstant. Omit just the linear coefficient equation for \(W_1\). The dimension count in the proof of [@weighted-integration] still gives a nonconstant polynomial curve through the generic point, with every other level constant and \(W_1(C(t))\) affine in \(t\). If this last level is constant the same proof works unchanged.

Otherwise use \(s=W_1(C(t))\) as parameter over the finite extension \(L/k(x)\) generated by the path coefficients. Put \(f=W_1(x)\), so \(C(f)=x\). Since \(ds=C^*dW_1\) annihilates the pulled-back volume under wedge product, we have
\[
 C^*(A\cdot\Omega)=ds\wedge\sum_{j\ge0}s^j\cdot\beta_j,
 \qquad \beta_j\in\Omega^{n-1}_{L/k}.
\]
The sum is polynomial because the change of parameter is affine. Closedness gives \(d_L\beta_j=0\) coefficientwise. Likewise \(dW_\nu(x)\wedge\beta_j=0\) for \(\nu>1\), since those levels are constant along the path.

Put \(\bar\beta_j=[L:k(x)]^{-1}\cdot\operatorname{Tr}_{L/k(x)}(\beta_j)\). Substituting \(s=f\) and taking normalized trace gives
\[
 A(x)\cdot\Omega=df\wedge\sum_j f^j\cdot\bar\beta_j .
\]
For \(\alpha\in\mathbb Q\setminus\mathbb Z_{>0}\) define
\[
 \iota_V\Omega=\sum_j\frac{f^{j+1}}{j+1-\alpha}\cdot\bar\beta_j .
\]
Applying \(d-\alpha\cdot(df/f)\wedge\) gives \(A(x)\cdot\Omega\) by [@trace-on-forms]. Hence
\[
 V(W_\nu)=0\quad(\nu>1),\qquad
 \operatorname{div}V-\frac{\alpha}{W_1}\cdot V(W_1)=A .
\]
For a positive integer \(\alpha=q+1\), omitting \(j=q\) leaves
\[
 \frac{A\cdot\Omega}{f^{q+1}}\equiv
 \frac{df}{f}\wedge\bar\beta_q\pmod{\text{exact forms}} .
\]
Integration in the level variable alone does not decide whether this remaining form is exact.

### The directions and the residue

Let \(F\) be a homogeneous polynomial of degree \(n\) in \(n\ge3\) variables over a field \(k\) of characteristic zero, with smooth projective zero set \(X\). Put
\[
 F_j(x,b)=[t^j]F(x+t\cdot b).
\]

::: theorem contact-directions The directions through a general point

At the generic affine point \(x\), the equations
\[
 F_2(x,b)=\cdots=F_n(x,b)=0,\qquad [b]\in\mathbb P^{n-1}
\]
give exactly \(n!\) distinct geometric directions. In each one we can normalize \(F_1(x,b)=1\). With \(s=F(x)\) and \(z=x-s b\) we have
\[
 F(z+t b)=t,\qquad k(x,b)=L(s),\qquad L=k(z,b),
\]
where \(s\) is transcendental over \(L\). The projective line cuts \(X\) simply at \([z]\) and with multiplicity \(n-1\) at \([b]\).

Let \(\eta\) be the pullback to \(L\) of the residue of \(d^n x/F\) on the affine cone. For any polynomial \(A\) and \(q\ge0\), exactness of \(A\,d^n x/F^{q+1}\) over \(k(x)\) is equivalent to exactness over \(L\) of
\[
 \boxed{\ \bigl([t^q]A(z+t b)\bigr)\cdot\eta\ } .
\]
One may use **any one** of the directions. For homogeneous \(A\) of degree \(nq\) and \(q\ge1\) this is also equivalent to the existence of a certificate. In particular at a double pole the coefficient is just \(dA_z(b)\).

:::

*Proof.* Projective dimension gives a direction. Take a representative algebraic over \(k(x)\) and extend the coordinate derivations. Write
\[
 C=x+t\cdot b,\qquad g(t)=dF_C,\qquad R_v(t)=v+t\cdot D_v b ,
\]
where \(D_v\) differentiates in \(x\) along \(v\), keeping \(t\) fixed. The covector \(g(t)\) has degree \(n-1\) since its leading term is \(dF_b\ne0\).

First suppose \(F_1=0\). Then \(F(C)=F(x)\ne0\), so the entries of \(g\) have no common root by Euler's identity. Both \(b\) and the \(R_v\) for \(v\in\ker dF_x\) lie in \(\ker g(t)\). Complete \(b\) to a basis of \(\ker dF_x\) by \(n-2\) vectors \(v\). The wedge of \(b\) and these \(R_v\), identified with a covector by the volume form, is nonzero at zero and has degree at most \(n-2\). Yet it is a polynomial multiple of \(g\), since the entries of \(g\) are relatively prime. This is impossible.

Normalize \(F_1=1\). Now \(F(C)=F(x)+t\), so \(g(t)b=1\). For a basis \(v_1,\ldots,v_{n-1}\) of \(\ker dF_x\) the wedge of the \(R_{v_i}\) is again a polynomial multiple of \(g\). Its degree is at most \(n-1\), so the multiplier is constant and nonzero. In particular the leading columns \(D_{v_i}b\) are independent. If a constant vector \(w\) in the coefficient field satisfies \(g(t)w=0\) identically, replace any one column of the wedge by \(w\). Its degree drops below \(n-1\), forcing the new wedge to vanish. Evaluating at zero for each replacement gives \(w=0\).

An infinitesimal change \(w\) of the normalized direction at fixed \(x\) satisfies \(t\cdot g(t)w=0\). Thus every geometric point is isolated and reduced. Bézout gives \(2\cdot3\cdots n=n!\). The identity \(F(z+t b)=t\) gives the two intersection multiplicities by homogenization.

Apply \(D_b\) to \(F(x+t\cdot b)=F(x)+t\). Since \(g(t)b=1\), it follows that \(g(t)D_b b=0\), whence \(D_b b=0\). Consequently \(D_b z=0\) and \(D_b s=1\). This proves the assertion about \(L(s)\).

Choose separating coordinates \(a_1,\ldots,a_{n-1}\) for \(L/k\). The columns \(\partial_{a_i}(z+s b)\) lie in the kernel of \(dF_{z+s b}\). Their wedge is a nonzero constant multiple of this covector by the same degree argument, since adjoining \(b\) gives a basis and \(dF_{z+s b}(b)=1\). Thus the volume Jacobian in \((a,s)\) is independent of \(s\). At \(s=0\) the columns show that \(z\) is generic on the cone. Their leading terms show that \(b\) too is generic on the cone. Taking the normal differential last as in [Chapter 1](01-support-and-certificates.md#14-restriction-to-the-generic-point), we obtain
\[
 \eta=(-1)^{n-1}\left.\iota_b(d^n x)\right|_{s=0},
 \qquad d^n x=\eta\wedge ds .
\]
Integrate all Laurent monomials in \(s\) except the term in \(ds/s\). That term is exact precisely when its residue is exact over \(L\), by taking residues in one direction and wedging a primitive with \(ds/s\) in the other. Normalized trace descends exactness to \(k(x)\). Finally [pole reduction](01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) gives a certificate, and conversely the [generic residue criterion](01-support-and-certificates.md#14-restriction-to-the-generic-point) gives a strict one, whose field \(v\) satisfies \(\operatorname{div}(-v/F^q)=A/F^{q+1}\). ∎

### Projection to the point of high contact

[@contact-directions] counts lines through a general point of the ambient space. The same family has a smaller degree over \(X\). Write \(m=n-1\) and mark the point \([b]\) of contact of order at least \(m\). For a direction represented by \(v\) put
\[
 c_j=[u^j]F(b+u\cdot v).
\]
Changing the lift of \(v\bmod b\) adds combinations of earlier coefficients to each \(c_j\). Thus the successive vanishing conditions make sense on directions.

::: theorem contact-endpoint The two endpoint maps

Over a general \([b]\in X\) the equations
\[
 c_j=0\quad(2\le j<m)
 \qquad\text{in }\mathbb P(\ker dF_b/\langle b\rangle)
\]
give exactly \((n-2)!\) reduced geometric points, all with \(c=c_m\ne0\). In particular a sextic fourfold gives \(24\) directions, cut out by a quadric, a cubic and a quartic in \(\mathbb P^3\).

On any component of this incidence dominating \(X\), let \(p,r\) denote the marked and simple endpoints respectively. Put
\[
 z=v-\frac{c_n}{c}\cdot b,\qquad
 R=\frac{[t^q]A(z+t\cdot b)}{c^q},\qquad \deg A=nq
\]
with \(A\) homogeneous and \(q\ge1\). Write \(\epsilon\) for the Euler field, \(\Omega=\iota_\epsilon(d^nx)\) and \(\omega=\operatorname{Res}_X(\Omega/F)\). Then
\[
 \boxed{\quad r^*\omega=-m\cdot p^*\omega,\qquad
 [R\cdot p^*\omega]=p^*[\rho_A].\quad}
\]
The second equality holds modulo exact forms over the function field of the component, with \(\rho_A\) the [generic residue](01-support-and-certificates.md#14-restriction-to-the-generic-point) of \(\omega_A=A\Omega/F^{q+1}\). Thus a certificate exists precisely when \(R\cdot p^*\omega\) is exact on any one such component. Subtracting the pullback of its normalized trace always leaves an exact form.

:::

*Proof.* Work over the generic point \(b\) of the cone. As in [@contact-directions], extend a basis of tangent derivations \(D_i\) to the algebraic closure of its function field. For \(C=b+u\cdot v\) the covector \(g=dF_C\) has degree \(m\) and relatively prime entries by smoothness, since \(b,v\) are independent. If the line is contained in \(X\), wedge \(v\) with \(m-1\) columns \(D_i C\) completing it to a tangent basis at zero. This gives a nonzero multiple of \(g\) of degree less than \(m\), a contradiction.

If \(c=0\) on a line not contained in \(X\), scale \(v\) so that \(F(C)=u^n\). The wedge of the \(m\) columns \(D_i C\) is now a nonzero constant multiple of \(g\). The column replacement argument above rules out any nonzero vector independent of \(u\) in its kernel. Yet \(g(b)=n\cdot F(C)-u\cdot\partial_u F(C)=0\).

For \(c\ne0\) homogenization gives
\[
 F(b+u\cdot z)=c\cdot u^m,\qquad F(z+t\cdot b)=ct.
\]
Over the algebraic closure put \(w=c^{-1/m}\cdot z\). The same wedge and column replacement arguments apply to \(C=b+u\cdot w\), since \(F(C)=u^m\). An infinitesimal variation \(h\) of \(w\) at fixed \(b\) satisfies \(u\cdot dF_C(h)=0\), hence vanishes. The translation to the simple endpoint is unique and the scale is an étale choice, so the directions are reduced and isolated. Projective dimension and Bézout give the count.

The constant and leading coefficients of the wedge of the \(D_i(b+u\cdot w)\) give the same multiplier of \(dF_b\) and \(dF_w\), respectively. Thus the cone residues agree, \(\eta_b=\eta_w\), with the normal differential last. Under \(b\mapsto\lambda\cdot b\), \(v\mapsto\mu\cdot v+\nu\cdot b\) we have
\[
 z\mapsto\mu\cdot z,\qquad c\mapsto\lambda\cdot\mu^m\cdot c.
\]
Consequently \(R=[t^q]A(w+t\cdot b)\) is independent of the choices. Its formula in \(z,b,c\) uses no roots. The weight of \(w\) in \(b\) is \(-1/m\), so contraction of the cone identity with the Euler field of \(b\) gives the first boxed equality.

Append \(w\) to the wedge. Since \(dF_C(w)=m\cdot u^{m-1}\), the volume pulls back to \(m\cdot u^{m-1}\eta_b\wedge du\). The Euler field of \(C\) lifts to \(\epsilon_b+(n/m)\cdot u\cdot \partial_u\). Contracting and taking a projective chart for \(b\), then rescaling the line coordinate to use \(b+u\cdot z\), gives
\[
 \omega_A\longmapsto
 \frac{m}{c^q}\cdot A(b+u\cdot z)\,p^*\omega\wedge\frac{du}{u^{mq+1}} .
\]
A base differential from the rescaling wedges to zero. Since \([u^{mq}]A(b+u\cdot z)=[t^q]A(z+t\cdot b)\), the residue at zero is \(m\cdot R\cdot p^*\omega\). On the other hand, reduce \(\omega_A\) to a simple pole modulo exact forms at the generic point of \(X\) as in Chapter 1. A local equation of \(X\) pulls back to a unit times \(u^m\), so its logarithmic differential has residue \(m\). Exact forms have exact residues. Dividing by \(m\) gives the second equality. The assertions about exactness follow by normalized trace and the generic residue criterion. ∎

::: proposition contact-regularity Regularity away from higher contact

Over \(\mathbb C\) take a smooth projective resolution of the component of marked lines and let \(U\) be the inverse image of \(c\ne0\). On this whole open set, including ramification points of \(p\),
\[
 [R\cdot p^*\omega]=p^*\alpha=-\frac{1}{m}\cdot r^*\alpha,
 \qquad \alpha=\operatorname{Res}_X(\omega_A)
 \quad\text{in }H^{n-2}_{\mathrm{dR}}(U).
\]

:::

*Proof.* On the universal line over \(U\) the inverse image of \(X\) consists of two disjoint sections, the marked section with multiplicity \(m\) and the simple section. By the same local equation calculation, pullback on [logarithmic residues](01-support-and-certificates.md#16-residues-of-forms-with-higher-poles) at the marked section gives \(m\) times pullback by \(p\).

In the displayed pullback of \(\omega_A\) the two sections fix zero and infinity, so changes of \(u\) are scalings by base units. The primitives of all terms other than the one in \(du/u\) therefore glue. Explicitly, for a base top form \(\beta\) and \(j\ne0\), the primitive of \(\beta\wedge u^{j-1}du\) is \((-1)^{n-2}u^j\beta/j\), invariant under the compensating changes of coefficient and coordinate. The remaining logarithmic term has opposite residues at zero and infinity. At infinity the evaluation meets \(X\) simply, so the residue there is \(r^*\alpha\). This proves both equalities.

### Nonvanishing for a general even equation

For a smooth sextic fourfold, \(720\) contact lines pass through a general ambient point and \(24\) have contact of order five at a general point of the fourfold. In the general even family a further statement holds uniformly in the numerator.

::: theorem contact-nonvanishing

Let \(n\ge6\) be even. Split the \(n\) coordinates into two blocks of size at least two and let \(\tau\) negate the second block. There is a nonempty Zariski open set of \(\tau\)-invariant forms \(F\) of degree \(n\) such that for each \(F\) in it, for every \(1\le q\le n-2\) and every nonzero homogeneous \(A\) of degree \(nq\),
\[
 [t^q]A(z+t b)\ne0
\]
on every contact direction through the generic point. The numerator may depend on \(F\) and need not have a prescribed parity. The open set of points \(x\) may depend on \(A\).

Thus on a general even sextic the obstruction holds from pole order two through pole order five. It rules out integration in the line coordinate alone. The theorem concerns the **value** of the residue form. Its **class modulo exact forms** can vanish. For example, for \(i,j\) in opposite blocks the odd numerator \(A=x_i\cdot\partial_j F\) has the strict certificate \(x_i\partial_j\) at \(q=1\).

:::

*Proof.* Work first over the algebraic closure of the function field of the space of even equations. We need two properties of the pairs \((z,b)\) with \(F(z+t b)=t\). They lie in one irreducible family, and over a general \(z\) their directions impose sufficiently many conditions on polynomials of low degree.

**Irreducibility.** Vary \(F\) and the ordered pair \((z,b)\) together. The vectors are independent. At least one block projection of their span has rank two. Otherwise their line joins a point of each coordinate block. The involution on the line must fix the two zeros individually, since they have different multiplicities. But the restriction is even in both block coordinates and can only have even multiplicities at those fixed points.

On the open set of pairs of this rank, restriction of even forms gives every binary form of degree \(n\), using just the block of rank two. Thus prescribing \(F(u z+v b)=u^{n-1}v\) makes the universal incidence an affine bundle over an irreducible open set of pairs. It dominates the space of equations by the contact theorem. The geometric generic fiber has dimension \(2n-(n+1)=n-1\), and Galois permutes its components transitively. Each component sweeps out the ambient space by its lines, since at least one does. On each component a general line is disjoint from its translate by \(\tau\), since both block projections have rank two on a dense open of the universal incidence.

For any two components, possibly equal, independently general lines from them are disjoint. Indeed the first family contains two skew lines. Otherwise its lines are coplanar or concurrent, as is seen by fixing two intersecting lines. Coplanarity contradicts dominance. Concurrence at \([p]\) would imply \(dF_b(p)=0\) at a general point of the cone by the contact theorem. This would force the degree-\((n-1)\) polar \(\partial_p F\) to vanish identically, contradicting smoothness. If every line of the second family met both skew lines it would lie in their projective three-space, again contradicting dominance. The argument also applies after translating either family by \(\tau\).

Consider now the fiber square of the universal incidence over the equations, on the open where the two lines and their translates are pairwise disjoint. Restrictions of even forms to the two lines are jointly surjective. Indeed on any one of the four lines, products of three linear forms, one vanishing on each of the other lines, times forms of degree \(n-3\) span all restrictions of degree \(n\). Each linear factor restricts arbitrarily by disjointness. Prescribe compatible values on the four lines and average under \(\tau\). This open of the square is therefore again an irreducible affine bundle. It meets the product of every two geometric generic components. If there were several components, products of equal components and products of distinct components would be two nonempty Galois-stable collections of components of the square, contrary to irreducibility over the function field. This proves the first property.

**Interpolation at the simple endpoint.** At a general \(z\) on the cone we claim that any homogeneous form of degree \(q\le n-2\) in \(b\) vanishing on all the contact directions there belongs to
\[
 \bigl(F_2(z,b),\ldots,F_{n-1}(z,b)\bigr).
\]
In particular it vanishes at \(b=z\). We prove the claim by deforming a diagonal equation.

Put \(m=n-1\), take \(F=\sum_{i=1}^m x_i^n-m x_n^n\) and \(z=(1,\ldots,1)\). Write
\[
 b=(y_1,\ldots,y_m,w),\qquad p_j=\sum_i y_i^j,\qquad d=p_1-mw .
\]
Here the contacts have \(p_j=mw^j\) for \(2\le j\le n\) and \(d\ne0\). The corresponding projective directions form the complete intersection
\[
 p_j-mw^j=0\quad(2\le j\le m),\qquad
 K=\frac1d[T^n]\bigl((1-wT)^m\exp(-dT)\bigr)=0 .
\]
Indeed \(K\) is a polynomial of degree \(m\). The first equations give
\[
 \prod_{i=1}^m(1-y_i T)\equiv(1-wT)^m\exp(-dT)\pmod{T^n}
\]
by taking logarithms. The next coefficient gives the last moment equation when \(d\ne0\). If \(d=0\) the congruence forces all \(y_i=w\), while \(K=-(-w)^m\) there, impossible projectively.

Scale to \(d=1\). The last equation has degree \(m\) in \(w\), and for each root the congruence determines the unordered \(y_i\). Thus the intersection is finite and nonempty. The \(n\) numbers \(y_1,\ldots,y_m,w\) are all distinct and nonzero. Otherwise there are at most \(n-1\) distinct nonzero values. Group the weights \(1,\ldots,1,-m\) at those values. The vanishing moments of orders \(2,\ldots,n\) force each grouped weight to vanish by Vandermonde, contradicting \(d=1\). The Jacobian of the moment equations of orders \(1,\ldots,n\) is then invertible, again by Vandermonde. These are simple solutions, including for the original contact equations with the normalization \(F_1=n\).

The homogeneous ideal displayed above is saturated, being a projective complete intersection of dimension zero, and the points are reduced. Its last generator has degree \(n-1\), proving the claim through degree \(n-2\) on this fiber. The simple directions persist étale-locally as \((F,z)\) varies with \(F(z)=0\). The rank of evaluation in each of these degrees can only increase at the generic pair. Meanwhile the first \(n-2\) equations \(F_2,\ldots,F_{n-1}\) remain a regular sequence, so the dimensions of their graded ideal pieces are unchanged. These pieces always vanish on the contact directions. This proves equality with the evaluation kernel at the generic pair. Here the base of pairs \((F,z)\) with \(z\ne0\) is irreducible, since \(F(z)=0\) imposes one independent linear condition on the even forms.

**Removing a factor.** A direction at generic \(x\) gives a generic pair \((z,b)\), since \(k(z,b)\) has transcendence degree \(n-1\) over the coefficient field and the family is irreducible of that dimension. Thus if the coefficient in the theorem vanished on one such direction, it would vanish on the entire family. At general \(z\) apply interpolation to the degree-\(q\) form \([t^q]A(z+t b)\) and put \(b=z\). We obtain
\[
 \binom{nq}{q} A(z)=0 .
\]
Thus \(A=F\cdot B\). On normalized lines \([t^q]A(z+t b)=[t^{q-1}]B(z+t b)\). Iteration forces the final constant to be zero.

Finally the uniform assertion is open in the equation. Put \(c=F_1(x,b)\) and take the resultant in \(b\) of \(F_2(x,b),\ldots,F_n(x,b)\) and
\[
 [t^q]A\bigl(c x-F(x)b+t b\bigr).
\]
These are homogeneous in \(b\). At generic \(x\) every direction has \(c\ne0\), so identical vanishing of this resultant in \(x\) detects exactly a direction with zero residue. This is a closed condition on \((F,[A])\) over the smooth locus. Projecting out the projective numerator space gives a closed set of equations. It misses the geometric generic point by the proof above. Take the intersection of the resulting open sets for the finitely many \(q\). ∎

### Support on the full-contact locus

Let \(X\subset\mathbb P^5\) be a smooth sextic fourfold. Write \(B\) for the union of lines contained in \(X\) and \(D\) for the locus of points admitting a line of contact at least six, including contained lines. Both loci are closed by properness of the flag variety, and \(D\ne X\) by the [endpoint theorem](#projection-to-the-point-of-high-contact).

::: proposition full-contact-support

A class in \(H^{3,1}(X)\) is supported on \(D\) if and only if it is supported on \(B\). In particular, if \(\dim B\le2\), no nonzero class of this type is supported on \(D\).

:::

*Proof.* Since \(B\subseteq D\), it suffices to treat a divisor component \(Z\) of \(D\) not contained in \(B\). Choose a smooth projective threefold \(T\) of marked lines mapping generically finitely onto \(Z\) by the marked point \(f:T\to X\). Take a resolution \(\widetilde Z\to Z\), pull back the flag incidence to \(\widetilde Z\), cut a dominating component down to dimension three by general hyperplanes and resolve. Pullback to \(T\) followed by pushforward to \(\widetilde Z\) multiplies by the degree. Thus \(f_*H^{2,0}(T)\) contains the image from \(\widetilde Z\).

Let \(\pi:P\to T\) be the universal line with evaluation \(e:P\to\mathbb P^5\), and \(i:X\hookrightarrow\mathbb P^5\) the inclusion. For \(\gamma\in H^{2,0}(T)\) we have
\[
 e_*\pi^*\gamma\in H^{3,1}(\mathbb P^5)=0.
\]
The Cartier divisor \(e^*X\) is six times the marked section plus components over parameters of contained lines. Indeed the generic line meets \(X\) only at the marked point, and each vertical component contains the entire fiber over a general point of its image. Intersecting the graph of \(e\) with \(P\times X\) thus gives
\[
 0=i^*e_*\pi^*\gamma=6\cdot f_*\gamma
 \qquad\text{on }X\setminus B .
\]
Hence \(f_*\gamma\) is supported on \(B\). The [Gysin description](02-geometric-support.md#21-divisor-support-and-its-source) gives both assertions. ∎

::: corollary contact-poles Poles on the contact cover

Suppose \(\dim B\le2\) and the residue of \(A\Omega/F^2\) has nonzero \((3,1)\) component. Use the contact-cover notation \(R,p,\omega\) of [the endpoint construction](#projection-to-the-point-of-high-contact) at \(q=1\). On its resolved incidence, every rational primitive of \(R\cdot p^*\omega\) has a pole where the contact order is exactly five.

:::

*Proof.* Let \(U\) be the open set of contact order exactly five. A primitive regular on \(U\) would make the pullback of the residue vanish there by [@contact-regularity]. Over \(X\setminus D\) the proper generically finite map \(p\) has its entire inverse image in \(U\). Pushforward after pullback multiplies by its degree, so the residue would be supported on \(D\). Its \((3,1)\) component would be supported there as well, since the kernel of restriction is a Hodge substructure. ∎
