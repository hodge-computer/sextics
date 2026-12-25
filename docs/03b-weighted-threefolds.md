# 3B. Weighted threefolds and two-reflection sextics

[Previous: split sextics and K3 correspondences](03a-split-and-k3.md) · [Contents](README.md) · [Next: quadratic nets and pair correspondences](03c-quadratic-nets.md)

A smooth even sextic with one additional reflection in an \(X\)-coordinate and one in a \(Y\)-coordinate has its entire invariant fourth cohomology supported on a divisor. The individual reflection quotients are Fano and supply the sectors where either reflection acts positively. The remaining simultaneous negative sector comes from a family of weighted Calabi–Yau threefolds. This chapter proves the required threefold theorem and the passage from its fibers to the fourfold.

The proof constructs genus-four curves whose sums with their involution translates are complete intersections of two quadrics. Their normal sequence computes the Abel–Jacobi differential, and a finite exact spanning calculation supplies a surjective curve correspondence. Openness and a supported projector then extend the result to every smooth member. This retains the curve-correspondence strategy of [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), with an explicit contact construction supplying the curves.

The algebraic method of the second half starts with a moving presentation of one equation and propagates a relation by varying the equation itself. It applies to complementary double-octic pencils, three cubic decks and a family with a common quadratic form. Geometric assertions use rational cohomology over \(\mathbb C\).

## 3B.1 The weighted threefold theorem

Let

\[
T\subset\mathbb P(1,1,1,1,2),\qquad
\sigma(x_0,x_1,y_0,y_1,u)=(x_0,x_1,-y_0,-y_1,u).
\]

**Weighted threefold theorem.** Suppose \(T\) is a quasismooth degree-six hypersurface with \(\sigma\)-invariant equation. Then

\[
H^3(T,\mathbb Q)^-\subset N^1_{\text{a}}H^3(T,\mathbb Q).
\]

More precisely, the algebraic anti-projector

\[
P^-=(\Delta_T-\Gamma_\sigma)/2
\]

is cohomologous to a rational algebraic cycle supported on \(D\times D\) for some divisor \(D\subset T\).

Quasismoothness forces the coefficient of \(u^3\) to be nonzero. Otherwise every partial derivative of the cone equation vanishes at a nonzero point of the \(u\)-axis. Thus \(T\) avoids the unique weighted singular vertex and is an ordinary smooth projective threefold. Weighted adjunction gives \(K_T\simeq\mathcal O_T\). The determinant of \(\sigma\) is positive, so \(H^{3,0}(T)\) is invariant and the minus part has types \((2,1)+(1,2)\). This Hodge-theoretic coniveau does not itself give the divisor; the proof below constructs the required algebraic image.

Weighted weak Lefschetz and duality give

\[
H^1(T)=H^5(T)=0,\qquad
H^2(T)=\mathbb Qh,\qquad H^4(T)=\mathbb Qh^2.
\]

Consequently \(P^-\) acts only on \(H^3(T)^-\). The weighted residue and Lefschetz statements used here and below are in [Dolgachev, §§3.2–3.3 and 4.2–4.3](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/weighted82.pdf).

## 3B.2 Genus-four norm contacts

Write \(S=\mathbb C[a,b,c,d,u]\), with weights \((1,1,1,1,2)\), and let \(\sigma\) negate \(c,d\). Superscripts indicate its eigenspaces. Consider the polynomial map

\[
\begin{aligned}
\Phi:(S_2^+)^2\times(S_4^+)^2\times S_3^+\times S_3^-
&\longrightarrow S_6^+,\\
(f_1,f_2,g_1,g_2,A,B)&\longmapsto
f_1g_1+f_2g_2+A^2-B^2.
\end{aligned}
\]

Its source has dimension \(2\cdot7+2\cdot26+12+12=90\), and its target has dimension 70. Put \(h=A+B\), \(k=A-B=\sigma h\). A presentation \(G=\Phi(f_1,f_2,g_1,g_2,A,B)\) gives curves

\[
C=(f_1=f_2=h=0),\qquad
\sigma C=(f_1=f_2=k=0)
\]

on \(T=(G=0)\). We call this a **norm contact**, since \(hk=h\sigma h\). On the open where these are complete intersections,

\[
C+\sigma C=T\cap(f_1=f_2=0)\sim4h_{\mathrm{hyp}}^2.
\qquad\text{(3B.2.1)}
\]

Assume one quadric has a nonzero \(u\)-coefficient. Eliminating \(u\) identifies \(C\) with an ordinary complete intersection of degrees \((2,3)\) in \(\mathbb P^3\). If \(C\) is smooth, adjunction gives

\[
K_C=\mathcal O_C(1),\qquad \deg\mathcal O_C(1)=6,\qquad g(C)=4.
\]

**Construction from a cubic-surface line.** Suppose
\[
G=A^2-B^2+H(q_0,q_1,q_2,q_3),
\qquad q_i\in S_2^+,\quad A\in S_3^+,\quad B\in S_3^-,
\]
where \(H\) is an ordinary cubic form. A line \(L=(\ell_1=\ell_2=0)\) on \(H=0\) gives \(H=\ell_1H_1+\ell_2H_2\), with quadratic \(H_i\). Pulling back supplies the norm presentation
\[
f_i=\ell_i(q_0,q_1,q_2,q_3),\qquad
g_i=H_i(q_0,q_1,q_2,q_3).
\]
This replaces a search for all six contact forms by a line calculation on a cubic surface. The pulled-back curve must still be a smooth complete intersection with the stated \(u\)-coefficient condition; the line alone does not imply these properties or the normal-rank and spanning conditions below.

### Presentation changes and actual curve motion

For a fixed embedded curve \(C\) and a fixed equation \(G\), the presentation fiber has dimension 19 on this open. There are four parameters for changing the basis \(f_1,f_2\), eight for replacing

\[
h\longmapsto h+f_1\ell_1+f_2\ell_2,
\qquad \ell_i\in S_1,
\]

and seven for the syzygy

\[
(g_1,g_2)\longmapsto(g_1+f_2q,g_2-f_1q),\qquad q\in S_2^+.
\]

There is no further continuous scaling of \(h\): modulo \((f_1,f_2)\), the identity \(G=h\sigma h\ne0\) forces that scaling to have square one. Conversely, the minimal complete-intersection generators show that these are all presentation changes. Thus, where \(d\Phi\) is surjective, its 20-dimensional fixed-\(G\) fiber supplies a genuine one-dimensional family of curves.

### An intrinsic chart

The same incidence has a smaller description useful for explicit finite-cover constructions. On the chart where the quadrics' \(u\) and \(ab\) coefficients are independent, choose their basis so that

\[
f_1=u+Q_1,\qquad
f_2=Q_2=ab+\lambda a^2+\mu b^2+q(c,d),
\]

where \(Q_1\) has no \(ab\) term. Each quadric has five free coefficients. Reduce the cubics \(A,B\) modulo \(Q_2\), using monomials not divisible by \(ab\). There are eight such monomials of each parity, giving \(5+5+8+8=26\) parameters.

This reduction is defined on a precise open chart. Put \(z=\lambda\mu\). The determinant for cubic reduction is \(1-z\); the determinant for invariant sextic reduction is

\[
\Delta=(1-z)(1-3z)(1-2z)^3.
\qquad\text{(3B.2.2)}
\]

To check this, project multiplication by \(Q_2\) onto monomials divisible by \(ab\). Ordering by the \(c,d\)-degree gives triangular blocks with tridiagonal determinants \(D_m=D_{m-1}-zD_{m-2}\), \(D_0=D_1=1\). In degree six the blocks are \(D_5=(1-z)(1-3z)\), three copies of \(D_3=1-2z\), and five copies of \(D_1\). The degree-three blocks give \(1-z\).

On \(\Delta\ne0\), the condition for a fixed invariant weighted sextic is

\[
\operatorname{rem}_{Q_2}\!\left(G(a,b,c,d,-Q_1)-A^2+B^2\right)=0.
\qquad\text{(3B.2.3)}
\]

The invariant sextic quotient has dimension \(44-19=25\), so this is a system of 25 equations in 26 parameters. For a cyclic equation \(G=u^3+H\), its argument is \(H-Q_1^3-A^2+B^2\).

Suppose a curve component of this incidence has universal surface dominating the ratio plane \(r=b/a, s=d/c\). On \(a=1, c=t, d=st\), a moving point is specified by (3B.2.3) and

\[
Q_2(1,r,t,st)=0,\qquad
(A+B)(1,r,t,st)=0,\qquad u=-Q_1(1,r,t,st).
\]

There are 27 equations in the 26 parameters and \(t\), over \(\mathbb C(r,s)\). Dominance, rather than this equation count alone, makes the resulting component generically finite; in characteristic zero it is generically étale. This supplies a finite algebraic moving-point field for the differential and trace constructions of [Chapter 2, §2.8](02-explicit-constructions.md). The closed forms needed there come from the next section.

## 3B.3 Normal obstructions and residue forms

### The normal sequence and the correspondence pairing

For a smooth norm-contact curve, the normal sequence is

\[
0\longrightarrow N_{C/T}\longrightarrow
E:=\mathcal O_C(2)^2\oplus\mathcal O_C(3)
\xrightarrow{(g_1,g_2,k)}\mathcal O_C(6)
\longrightarrow0.
\qquad\text{(3B.3.1)}
\]

Riemann–Roch gives \(h^0(E)=h^0(\mathcal O_C(6))=33\) and \(H^1(E)=0\). Complete-intersection restriction maps are surjective. Hence

\[
H^1(N_{C/T})\simeq
S_6/(f_1,f_2,g_1,g_2,A,B)_6,
\qquad h^0(N_{C/T})=h^1(N_{C/T}).
\qquad\text{(3B.3.2)}
\]

The invariant part of the displayed ideal is exactly the image of \(d\Phi\). If \(d\Phi\) has rank 70 and the negative part of this ideal has codimension one, then \(h^0N=h^1N=1\). The actual family from §3B.2 is therefore a smooth local Hilbert curve.

Choose the residue volume form \(\Omega_T=\operatorname{Res}_T(\Omega_{\mathbb P}/G)\). It identifies \(T_T\simeq\Omega_T^2\) and \(\det N_{C/T}\simeq K_C\). For a deformation \(\kappa\in H^1(T,T_T)\), let \(\rho_C(\kappa)\in H^1(C,N_{C/T})\) be the obstruction to carrying \(C\) along that deformation. Let \(\Lambda\) be the smooth projective completion of a parameter curve and \(\Gamma\subset\Lambda\times T\) its closed universal correspondence. For a tangent vector \(D\) at a smooth member, with normal velocity \(v_D\), the correspondence pullback satisfies

\[
\bigl(\Gamma^*(\kappa\mathbin{\lrcorner}\Omega_T)\bigr)(D)
=\operatorname{Tr}_C\bigl(v_D\wedge\rho_C(\kappa)\bigr),
\qquad\text{(3B.3.3)}
\]

with compatible wedge conventions. Indeed, pullback by the universal curve followed by integration over its fibers evaluates the left side by contracting the \((2,1)\)-form with the normal velocity. Restricting a Dolbeault representative of \(\kappa\) to \(C\) gives its normal obstruction; contraction with \(\Omega_T\) turns the resulting integrand into the Serre pairing on the right. This is the infinitesimal Abel–Jacobi pairing, expressed entirely on the smooth threefold and its curve; see [Westhoff, pp. 375–377 and §3](https://msp.org/pjm/1998/183-2/pjm-v183-n2-p08-s.pdf) for the contraction description and its reduction to residues.

The Euler and normal sequences identify \(H^1(T,T_T)\) with the degree-six Jacobian ring

\[
R_6(G)=\bigl(S/(G_a,G_b,G_c,G_d,G_u)\bigr)_6.
\]

Under (3B.3.2), \(\rho_C\) is the quotient map on polynomial deformations. The map is surjective, so its Serre transpose is injective on \(H^0(N_{C/T})\). In particular, nonzero curve motion has nonzero Abel–Jacobi derivative. Relation (3B.2.1) places this derivative in the negative sector.

### A canonical residue formula

There is an algebraic normalization of (3B.3.3). Suppose \(g_1,g_2\) have no common zero on \(C\), equivalently the sequence

\[
\mathbf f=(f_1,f_2,h,g_1,g_2)
\]

is regular in \(S\). Its weighted degrees are \((2,2,3,4,4)\), so its Artinian quotient has length 96 and socle degree 9. Let \(\tau_{\mathbf f}\) be its Grothendieck residue, normalized by

\[
\tau_{\mathbf f}\!\left(
\det\frac{\partial(f_1,f_2,h,g_1,g_2)}
{\partial(a,b,c,d,u)}\right)=96.
\]

For a fixed negative sextic \(R\) and a family of contacts on the fixed threefold \(T\), the corresponding one-form on the parameter curve is, up to one overall sign convention,

\[
\boxed{\qquad \eta_R=\tau_{\mathbf f}(R\,d_\Lambda h).\qquad}
\qquad\text{(3B.3.4)}
\]

Here \(d_\Lambda\) differentiates coefficients while holding the ambient coordinates fixed. The degree is \(6+3=9\), as required.

For completeness, on the cover \(g_1\ne0, g_2\ne0\), lifts of \(R|_C\) through (3B.3.1) are \((R/g_1,0,0)\) and \((0,R/g_2,0)\). Their difference represents the obstruction. If \(v=(v_1,v_2,v_3)\), then \(g_1v_1+g_2v_2+kv_3=0\), and its Serre pairing is represented by

\[
\frac{Rv_3}{g_1g_2}\,\theta_C,
\qquad
\theta_C=\operatorname{Res}_C\frac{\Omega_{\mathbb P}}{f_1f_2h}.
\]

The adjunction form \(\theta_C\) has twist \(K_C\otimes\mathcal O_C(-1)\), canceled by the degree-one coefficient. Its Serre trace is exactly the residue above; the actual velocity has \(v_3=-D(h)\). This proves (3B.3.4), including a constant normalization rather than an unspecified function of the parameter.

If \(f_1=\lambda u+q\), eliminating \(u\) contributes \(1/\lambda\) to the four-variable residue. One differentiates \(h\) first and then substitutes \(u=-q/\lambda\); differentiating the already substituted cubic gives a different expression. At nonreduced intersections the Artinian residue remains valid without division by a pointwise Jacobian.

On \(\Lambda\), these forms extend holomorphically because they equal \(\Gamma^*H^{2,1}(T)^-\). They are therefore closed. Once the pullback is injective, the polarization argument in §3B.6 makes \(\Gamma_*\Gamma^*\) invertible on the negative sector. Thus these canonical forms suffice to recover every source after applying that inverse. The identity \(\Gamma_*\eta_R=R\) does not follow without this inversion; the moving-point trace formula still requires its exact differential correction.

## 3B.4 A finite spanning criterion and an exact witness

### The criterion

Weighted residues give

\[
H^{2,1}(T)^-\simeq R_6(G)^-,\qquad \dim R_6(G)^-=48.
\]

For example, at the weighted Fermat equation the ring is \(\mathbb C[a,b,c,d,u]/(a^5,b^5,c^5,d^5,u^2)\); its negative degree-six monomials have dimensions 32 without \(u\) and 16 with \(u\). The dimensions are constant throughout the smooth invariant family.

Suppose a nonconstant algebraic family of curves on a fixed \(T\) has smooth general member, \(h^0N=h^1N=1\), and a nonzero formal obstruction functional

\[
\ell(t)\in\bigl(R_6(G)^-\bigr)^\vee((t)).
\]

By (3B.3.3), this functional differs from the actual correspondence differential by a common nonzero meromorphic scalar. If its coefficient rows span the 48-dimensional dual, then

\[
\Gamma^*:H^{2,1}(T)^-\hookrightarrow H^{1,0}(\Lambda).
\qquad\text{(3B.4.1)}
\]

Indeed, a constant class in the kernel is killed by every coefficient row. Conjugation and Poincaré duality then give

\[
\Gamma_*:H^1(\Lambda)(-1)\twoheadrightarrow H^3(T)^-.
\qquad\text{(3B.4.2)}
\]

In particular \(g(\Lambda)\ge48\). It is the genus of the parameter curve, not the genus four of its fibers, that appears in this inequality. A nodal member is allowed at \(t=0\); the pairing is applied on the smooth punctured branch.

### A smooth algebraic norm presentation

We construct one smooth threefold and one contact family satisfying the criterion. Put

\[
\begin{aligned}
\Theta(x,y,u)&=2x^6+y^6+30x^4u+30x^2u^2+2u^3,\\
Q_x&=a^2+2ab-u,\qquad Q_y=c^2+2cd-u,\\
G&=\Theta(a,b,u)+\Theta(c,d,u)
       +\frac57Q_x^2Q_y+\frac{10}{7}Q_xQ_y^2.
\end{aligned}
\]

Modulo five, this is \(2a^6+b^6+2c^6+d^6+4u^3\). Its affine cone is smooth away from the origin, proving quasismoothness in characteristic zero by properness of the singular locus. The nonzero \(u^3\)-coefficient excludes the weighted vertex, so \(T=(G=0)\) is smooth.

The square completion

\[
\begin{aligned}
S_x&=(2a+b)^2,\qquad
R_x=(a^2-u)b+(2a+b)^3-2(2a+b)Q_x,\\
S_y&=(2c+d)^2,\qquad
R_y=(c^2-u)d+(2c+d)^3-2(2c+d)Q_y,\\
\Psi(S,Q)&=-2S^3+6S^2Q-3SQ^2-2Q^3
\end{aligned}
\]

gives \(\Theta(a,b,u)=3R_x^2+\Psi(S_x,Q_x)\), and similarly for \(c,d\). Thus

\[
G=3R_x^2+3R_y^2+H(S_x,Q_x,S_y,Q_y),
\quad
H(S,Q,T,V)=\Psi(S,Q)+\Psi(T,V)+\frac57Q^2V+\frac{10}{7}QV^2.
\]

Choose a graph line on this cubic surface by imposing the four coefficient equations

\[
H(S,Q,kS+lQ,nS+mQ)\equiv0.
\]

They have the simple solution

\[
(k,l,n,m)\equiv(2,-3,-2,15)\pmod{37},
\]

where their Jacobian determinant is \(3\). Hensel's lemma gives a unique lift in these residue classes. The invertible Jacobian makes this an isolated algebraic solution, so its coordinates lie in a number field with a place over 37. Adjoin the simple roots \(i^2=-1\), \((\sqrt3)^2=3\), choosing \(i\equiv6\), \(\sqrt3\equiv15\) at that place.

Set \(T_0=kS_x+lQ_x\), \(V_0=nS_x+mQ_x\), and use the cubic-surface construction of §3B.2:

\[
\begin{aligned}
f_1&=S_y-T_0,&f_2&=Q_y-V_0,\\
A&=\sqrt3R_x,&B&=i\sqrt3R_y,\\
g_1&=\frac{H(S_x,Q_x,S_y,Q_y)-H(S_x,Q_x,T_0,Q_y)}{S_y-T_0},\\
g_2&=\frac{H(S_x,Q_x,T_0,Q_y)-H(S_x,Q_x,T_0,V_0)}{Q_y-V_0}.
\end{aligned}
\]

The two divided differences are polynomials, of weighted degree four. These forms satisfy \(G=f_1g_1+f_2g_2+A^2-B^2\) over the number field, with the required characters. The equation \(G\) itself remains the displayed rational polynomial.

The exact verifier [`scripts/verify-norm-contact-span.py`](../scripts/verify-norm-contact-span.py) reconstructs this presentation, its coefficient matrices, tangent direction and formal coefficients from the defining equations. It reads no witness data. It uses lexicographically ordered weighted monomials and exact arithmetic in \(\mathbb F_{37}\). Run it with Python and NumPy:

```sh
python3 scripts/verify-norm-contact-span.py
```

The finite results needed in the proof are:

| Calculation modulo 37 | Result |
| --- | --- |
| \(d\Phi\) at the presentation | rank 70; a 70-minor is 21 |
| Negative degree-six ideal \(I_6^-\), \(I=(f_1,f_2,g_1,g_2,A,B)\) | rank 59; a 59-minor is 4 |
| Singular ideal of the eliminated \((2,3)\) curve, degree six | rank 84 of 84 |
| \((f_1,f_2,A+B,g_1,g_2)\), weighted degree ten | rank 581 of 581 |
| 70 pivot directions, one essential tangent and 19 presentation directions | determinant 10 |
| First 48 obstruction coefficient rows | rank 48; a 48-minor is 17 |

The \(u\)-coefficient of \(f_1\) is \(l\), a unit at the chosen place. Eliminating \(u\) identifies \(C_0=(f_1=f_2=A+B=0)\) with an ordinary \((2,3)\) complete intersection. Its singular ideal consists of those two equations and the six two-by-two Jacobian minors. Containing every degree-six monomial excludes a projective singular point over the algebraic closure. The unit minor proves the same in characteristic zero. Thus \(C_0\) is a smooth connected genus-four curve. The degree-ten calculation makes the five-form ideal supported only at the affine origin, so its generators are a regular sequence. The residue formula of §3B.3 therefore applies on a neighborhood of this contact.

### A smooth branch and its full span

Let \(z_0\) be the 90 coefficients of the lifted presentation. Choose the 70 pivot coordinate directions of the displayed minor, collected in a matrix \(E\), and the first nullspace basis vector \(v\) outside the 19 presentation directions. Construct \(v\) in characteristic zero by fixing the same free coordinates and solving with the unit 70-minor. This gives a genuine tangent with the computed reduction; no modular vector is treated as a literal characteristic-zero tangent. The determinant 10 proves transversality to presentation changes, and reduction in the curve coordinate ring also verifies that the normal velocity is nonzero.

The fixed-equation fiber in this 71-dimensional affine slice is an actual smooth algebraic parameter curve, with local parametrization

\[
z(t)=z_0+tv+Ex(t),\qquad x(0)=x'(0)=0,
\qquad \Phi(z(t))=G.
\]

The algebraic implicit function theorem applies because \(d\Phi(z_0)E\) is invertible. Since \(\Phi\) is quadratic, each coefficient of \(x(t)\) is obtained by applying this one inverse matrix to the quadratic convolution of earlier coefficients. All denominators are units at the chosen place; neither factorials nor the coefficient order are inverted. The recurrence therefore reduces to the computation modulo 37 even beyond order 37. Smoothness of the embedded curves and nonzero normal motion persist near \(t=0\).

We also need a characteristic-zero upper bound on the negative ideal rank. Actual motion gives \(h^0(N_{C/T})\ge1\), and (3B.3.2) gives \(h^1N=h^0N\). The invariant cokernel vanishes because \(d\Phi\) has rank 70. Thus the negative ideal has rank at most 59. Its unit 59-minor proves equality, both at the seed and over the branch function field. In particular \(h^0N=h^1N=1\).

Normalize the left kernel of the \(60\)-by-\(72\) matrix \(I_6^-(t)\) by its unit 59-minor, fixing the remaining coordinate to one. The rank bound makes the resulting \(\ell(t)\) annihilate every ideal column to every order. It also annihilates the fixed Jacobian ideal: differentiating the identity \(G=f_1g_1+f_2g_2+(A+B)(A-B)\) puts every partial derivative of \(G\) in \(I(t)\). The negative degree-six Jacobian part has dimension 12: eight directions multiply the weight-five derivatives by opposite-character linear forms, and four multiply \(G_u\) by negative quadrics.

The verifier checks the fixed equation and all 72 ideal columns through order 50, annihilation of all 12 fixed Jacobian directions, and the nonzero minor of \(\ell_0,\ldots,\ell_{47}\). Unit denominators lift the minor 17 to a nonzero characteristic-zero minor. These rows consequently span the entire dual of \(R_6(G)^-\), proving (3B.4.1).

Finally, use the residue normalization \(\tau_{\mathbf f}(\det\partial\mathbf f)=96\) from §3B.3, where \(\mathbf f=(f_1,f_2,A+B,g_1,g_2)\). The degree-nine Artinian quotient is one-dimensional, and the verifier checks for every negative degree-six monomial \(R\) that

\[
\tau_{\mathbf f}\bigl(R\,\dot h\bigr)=14\ell_0(R)\pmod{37}.
\]

Thus the canonical one-form and the normalized obstruction series differ by a formal unit. Multiplication by that common unit preserves the rank of their first 48 coefficient rows. The criterion gives the surjection (3B.4.2) for this smooth contact family.

## 3B.5 Openness in the full weighted family

The smooth contact family just constructed proves surjectivity on one fixed threefold. To obtain an open family of such threefolds, choose smooth points of its parameter curve. Their obstruction lines span the 48-dimensional dual: otherwise a constant nonzero class would annihilate all of them and hence every formal coefficient. Choose 48 points with independent lines, where \(d\Phi\) has rank 70 and \(h^0N=h^1N=1\).

Let \(\mathcal S\) be the smooth open of the full 70-dimensional space \(S_6^+\), and let \(\mathcal P\) be the open of norm presentations satisfying these rank and smoothness conditions. The map \(\mathcal P\to\mathcal S\) is smooth. The obstruction line is algebraic in the dual of the rank-48 Jacobian bundle. In the 48-fold fiber product of \(\mathcal P\) over \(\mathcal S\), independence of these lines is a Zariski-open condition. This open contains the selected tuple. Smooth morphisms are open, so its image contains a nonempty Zariski open \(\mathcal U\subset\mathcal S\).

For every member of \(\mathcal U\), each selected presentation lies on an actual local Hilbert curve: the fixed-equation fiber has dimension 20, its presentation fibers have dimension 19, and \(h^0N=1\). Complete and normalize these parameter curves. Their combined pullback on \(H^{2,1}(T)^-\) is injective by the 48 independent tangent lines. They may belong to different components; take their finite disjoint union. Conjugation and duality give a surjective curve correspondence onto \(H^3(T)^-\) for every member of \(\mathcal U\).

## 3B.6 Supported projectors and specialization

Apply [§3.6](03-geometric-support.md#projectors-from-curve-correspondences) to the surjection of §3B.5. The anti-projector is self-adjoint, acts only in degree three, and has primitive image since \(H^5(T)=0\). We obtain a representative supported on the square of a divisor throughout the open set \(\mathcal U\). The projector is a relative algebraic cycle over the connected smooth locus of invariant weighted sextics. [Specialization](03-geometric-support.md#36-supported-projectors-in-families) gives the same conclusion at every member, proving the weighted threefold theorem.

This step includes the cyclic covers \(u^3=h(x_0,x_1,y_0,y_1)\). They lie in a special subfamily, so this inclusion uses the all-smooth specialization step rather than an openness assertion within the cyclic subfamily.

## 3B.7 The two-reflection support theorem

### The paired-sign pencil

Let \(X=(F(x,s,t)=0)\subset\mathbb P^5\) be a smooth sextic with \(x\) a block of four coordinates. Suppose \(F\) is invariant under the sign \(\beta\) changing \(s,t\) together. Let a finite group \(G\) act linearly on \(x\), fixing \(s,t\) and preserving \(F\). Over the pencil \(\lambda=t/s\) put
\[
V_\lambda=\{F(x,s,\lambda s)=0\}\subset\mathbb P^4,\qquad
T_\lambda=V_\lambda/\beta .
\]

**Corollary (paired-sign pencil).** For general \(\lambda\), the quotient \(T_\lambda\) is a quasismooth sextic in \(\mathbb P(1,1,1,1,2)\) avoiding the vertex. For any idempotent \(e\in\mathbb Q[G]\),
\[
 eH^3_\eta(T_\lambda)=0\quad\text{for very general }\lambda
 \qquad\Longrightarrow\qquad eH^4_\eta(X)^\beta=0.
\]

*Proof.* The derivatives in \(s,t\) vanish on the base surface \(S=X\cap\{s=t=0\}\), so \(S\) is smooth. Along \(x=0\) all four \(x\)-derivatives vanish by parity, so \(F(0,s,t)\) is nonzero and squarefree. Blow up \(S\). A general member \(V_\lambda\) is smooth by Bertini off \(S\) and by the core gradient along \(S\). It is unchanged by the blowup since \(S\) is Cartier in it.

On \(V_\lambda\) the involution changes the sign of \(s\). In the coordinate \(w=s^2\) the quotient equation is
\[
h_6(x)+w h_4(x,\lambda)+w^2h_2(x,\lambda)+w^3 F(0,1,\lambda)=0.
\]
Excluding the six binary roots removes the weighted vertex. The quotient is smooth since the only fixed locus is the smooth divisor \(s=0\), where the action is a reflection. Thus the equation is quasismooth.

Put \(p_\beta=(1+\beta)/2\). By [quotient transfer](03-geometric-support.md#finite-covers-and-quotients),
\[
 ep_\beta H^3_\eta(V_\lambda)\simeq eH^3_\eta(T_\lambda).
\]
The group fixes the pencil parameter. The hypothesis therefore kills \(ep_\beta P\) on the generic fiber of the blowup, so \(ep_\beta I=0\). The [relative support corollary](01a-generic-fiber.md#fiberwise-support) and birational invariance give the assertion. ∎

### Two reflections

**Corollary (two reflections).** Let \(X=(F=0)\subset\mathbb P^5\) be smooth, with coordinates \((X_0,X_1,s,Y_0,Y_1,t)\). Suppose \(F\) is invariant under

\[
\tau:(X,Y)\mapsto(X,-Y),\qquad
r_s:s\mapsto-s,\qquad r_t:t\mapsto-t.
\]

Then \(H^4(X,\mathbb Q)^\tau\subset N^1_{\text{a}}H^4(X,\mathbb Q)\).

*Proof.* The [reflection theorem](03-geometric-support.md#33-reflection-quotients) supports the parts fixed by \(r_s\) or \(r_t\). On the remaining sector
\[
V_{--}=H^4(X)^{\tau=+,\ r_s=-,\ r_t=-}
\]
the paired sign \(\beta=r_sr_t\) acts as \(+1\) and \(\sigma=\tau r_t\) as \(-1\). Here \(\sigma\) negates just \(Y_0,Y_1\) in the block \(x=(X_0,X_1,Y_0,Y_1)\). The weighted threefold theorem gives \(H^3_\eta(T_\lambda)^{\sigma=-1}=0\). Apply the paired-sign pencil with \(e=(1-\sigma)/2\). ∎

## 3B.8 Scope, examples and certificates

The two-reflection corollary covers the entire smooth locus of a 104-coefficient linear family, of projective dimension 103 before changes of coordinates. The spaces of core forms of degrees \(6,4,2,0\), even in \((Y_0,Y_1)\), have dimensions \(44,19,6,1\). The powers \(s^{2a}t^{2b}\) with \(a+b=m\) give \(m+1\) choices, so the coefficient count is

\[
44+2\cdot19+3\cdot6+4\cdot1=104.
\]

The coordinate orbit and comparison with other supported families are discussed in [Chapter 4](04-known-locus-and-frontier.md).

The two-reflection and [quadratic-net families](03c-quadratic-nets.md) are incomparable, even after block-linear changes. In the bidegree-\((4,2)\) part of a general two-reflection equation, the quadrics appearing as coefficients of \(X\)-quartics span the four-dimensional space
\[
\langle Y_0^2,Y_0Y_1,Y_1^2,t^2\rangle.
\]
A presentation through three \(Y\)-quadrics would bound this rank by three; the mirrored bidegree-\((2,4)\) calculation excludes an \(X\)-quadric presentation. Conversely, the 127-dimensional saturated net family cannot be contained in the 111-dimensional saturated two-reflection family. These dimensions are proved in Chapter 4.

For example, suppose two \(X\)-coordinates can be transposed and two \(Y\)-coordinates can be transposed independently. Passing to sums and differences in each pair gives the two reflections over \(\mathbb Q\).

Over a characteristic-zero field, the support-to-certificate equivalence and coefficient descent of [Chapter 1B](01-certificates.md), together with the higher-pole reduction of [§3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order), give certificates for the admissible numerators at every positive pole order.

## 3B.9 Paired signs

The argument for \(V_{--}\) requires only the two paired signs \(\beta\) and \(\sigma\).

**Corollary (paired signs).** Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic and \(\mathbb C^6=P_0\oplus P_1\oplus P_2\) a decomposition into coordinate planes. Suppose \(F\) is invariant under the three involutions \(s_i\) acting by \(-1\) on \(P_i\) and by \(+1\) on the other two planes. Let \(\pi_P\) be the averaging projector of the group \(P=\{1,s_0,s_1,s_2\}\subset PGL_6\). Then

\[
(1-\pi_P)\,H^4(X,\mathbb Q)\subset N^1_{\text{a}}H^4(X,\mathbb Q).
\]

*Proof.* A nontrivial character of \(P\) is positive on exactly one \(s_i\). Use that pair for the [pencil](03b-weighted-threefolds.md#the-paired-sign-pencil), with \(\beta=s_i\) and \(\sigma=s_j\) for \(j\ne i\). The weighted threefold theorem kills \(eH^3_\eta(T_\lambda)\) for \(e=(1-\sigma)/2\). The pencil corollary therefore supports this character. Summing over the three choices proves the assertion. ∎

No further involution is assumed, and \(H^{4,0}(X)\) is \(P\)-invariant. When the planes are the pairs \((X_i,Y_i)\), the \(Y\)-even invariant sextics form the 74-coefficient family of [Chapter 4, §4.6](04-known-locus-and-frontier.md). On its smooth members the corollary supports the part of type \((150,636,150)\) of the \(Y\)-even primitive cohomology, and leaves the \(P\)-invariant part, of type \((58,230,58)\). A \(Y\)-odd numerator is served when it has odd degree in at least one pair \((X_i,Y_i)\). [Chapter 3D](03d-hodge-loci.md) supports part of the remaining sector in the presence of an order-three symmetry, and [§3D.8](03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family) together with the reflection theorem supports the entire remaining sector when two coordinate exchanges \(X_0\leftrightarrow Y_0\) and \(X_1\leftrightarrow Y_1\) also preserve the equation.

## 3B.10 Sextics with a binary summand

**Binary summand theorem.** Let \(X\subset\mathbb P^5\) be a smooth sextic whose equation in some linear coordinates is
\[
F=H(x_0,x_1,x_2,x_3)+B(s,t).
\]
For the binary sign \(\beta(x,s,t)=(x,-s,-t)\), one has \(H^4(X)^{\beta=-1}\subset N^1_{\text{a}}H^4(X)\). If the equation is invariant under an involution \(\tau\) of signature \((3,3)\), then \(H^4(X)^\tau\subset N^1_{\text{a}}H^4(X)\).

**Proof.** Let \(g\) multiply \((s,t)\) by \(\zeta=\exp(2\pi i/6)\). On the \(\beta\)-negative part its eigenvalues are \(\zeta,\zeta^3,\zeta^5\). The \(\zeta^3\)-eigenspace is fixed by \(g^2\). Along the surface \(s=t=H(x)=0\), the tangent eigenvalues of \(g^2\) are \(1,1,\zeta^2,\zeta^2\). Its age is \(2/3\), so the [quotient criterion of §3.3](03-geometric-support.md#finite-quotients-beyond-reflections) gives divisor support for this eigenspace.

For the other two eigenvalues use the factorization \(R_F=R_H\otimes R_B\) of the Jacobian ring. Smoothness makes \(B\) squarefree, so \(R_B\) is a complete intersection of two quintics with socle degree eight. A numerator of binary degree \(b\) has residue eigenvalue \(\zeta^{b+2}\), including the determinant on the binary variables. Thus the relevant degrees are \(b=3\) for \(\zeta^5\) and \(b=5\) for \(\zeta\).

For each presentation \(B=C^3+r^2\) by a quadratic and a cubic, put \(J=C_s r_t-C_t r_s\). The map \((x,s,t)\mapsto(x,C,r)\) has Jacobian determinant \(J\) and takes \(X\) to the sextic \(H(x)+u^3+v^2=0\) in \(\mathbb P(1,1,1,1,2,3)\). The [weighted Fano theorem of §3.4](03-geometric-support.md#34-nonlinear-polynomial-piola-maps-are-finite-fano-maps) supports the pullbacks of residues with numerators \(M(x)\) and \(M(x)u\) of the required weights. Their upstairs numerators are \(MJ\) and \(MCJ\). As the presentation varies, the [cubic](02a-binary-blocks.md#2a3-raw-wronskians-span-every-cubic) and [quintic](02a-binary-blocks.md#2a4-the-quintic-moment-theorem) Wronskian theorems give all of \((R_B)_3\) and \((R_B)_5\), respectively, as the spans of \(J\) and \(CJ\). Varying \(M\) spans the required graded pieces of \(R_H\). The leading classes of these supported residues therefore span every Hodge graded piece of the two eigenspaces. Induction on the filtration gives support for their whole sum. The sum is rational, as is the \(\zeta^3\)-eigenspace. This proves the binary-sign assertion.

To treat \(\tau\), we may choose a \(\tau\)-stable splitting of dimensions four and two. Indeed, let \(p\) be projection onto the binary plane along the given core and set \(p'=\tau p\tau^{-1}\). For the multilinear polarization \(T\) of \(F\), each projection can be moved from any argument to any other because its splitting has no mixed terms. Moving the two projections through three arguments gives
\[
T(pp'a,b,c,\ldots)=T(p'a,pb,c,\ldots)=T(a,pb,p'c,\ldots)=T(p'pa,b,c,\ldots).
\]
The radical of \(T\) vanishes by smoothness, so \(p\) and \(p'\) commute. Their simultaneous eigenspaces split \(F\) into summands, and \(\tau\) exchanges the two eigenvalue labels. Let \(k\) be the dimension of the intersection \(\operatorname{im}p\cap\operatorname{im}p'\). For \(k=2\) this image is a stable plane. For \(k=1\) the \((1,0)\) and \((0,1)\) eigenspaces together form a stable plane. For \(k=0\) their common kernel is a stable plane. In each case the remaining eigenspaces give its stable complement.

If the binary plane has one coordinate of each sign, \(\tau\)-invariance and the even degree of \(B\) make \(B\) even in each coordinate separately. The two-reflection theorem applies. If the two signs agree, replace \(\tau\) by its projectively identical negative if necessary so that both are negative. The core then has just one negative coordinate \(y\). Reflection \(r_y\) preserves \(H\), and \(\tau=\beta r_y\). In \(H^4(X)^\tau\), the \(r_y\)-positive part is supported by the [reflection quotient](03-geometric-support.md#33-reflection-quotients), and the \(r_y\)-negative part is \(\beta\)-negative. ∎

Consequently an even sextic with a binary summand admits certificates for every odd numerator at every positive pole order by [§3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order) and the coefficient descent of [Chapter 1B](01-certificates.md).

## 3B.11 Moving lines on a cubic threefold and global residue cancellation

A sum of rational fields over a finite set of lines can be easier to compute than a single summand. The method is to express their divergences as residues of a common differential and evaluate the sum at the complementary poles.

### Quotient chart and Poisson fields

Consider a symmetry quotient with coordinates \(S,Q,T,x,y\) and equation

\[
F_5=3S\cdot x^2+3T\cdot y^2+H_0(S,Q,T)=0,
\]

where \(H_0\) has degree three. Write \(K_5\) for its function field, \(W_2\) for the square of the weight in the residue volume, and \(\operatorname{resDiv}_W\) for the divergence with respect to that volume. Suppose the radial reduction of the source gives the equation
\[
\operatorname{resDiv}_W(w)=\frac{N_A}{2W_2\cdot H_0}.
\]
In a conic fibration of this form, the tangent fields
\[
B_{ij}=(\partial_i F_5)\cdot\partial_j-(\partial_j F_5)\cdot\partial_i
\]
give a first family of candidates. The field \(B_{x,y}\) is vertical over \(S,Q,T\). Pairing either \(x\) or \(y\) with a base coordinate gives six more fields. For a rational linear combination \(w_V\) of these seven fields put
\[
\mathcal D(w)=2W_2\cdot H_0^2\cdot\operatorname{resDiv}_W(w),\qquad
P_{\mathrm{horiz}}=N_A\cdot H_0-\mathcal D(w_V).
\]
The remaining task is to realize \(P_{\mathrm{horiz}}\) as a sum of contributions from motions in the base. The choice of \(w_V\) and the matching of this remainder both depend on the source.

### Moving lines on an auxiliary cubic threefold

Let \(H_{\mathrm{cub}}(S,Q,T,V_0;U,V)\) be homogeneous of degree three in \(S,Q,T,V_0\), with \(H_{\mathrm{cub}}(S,Q,T,1;1,1)=H_0(S,Q,T)\). For fixed parameters \(U,V\) the affine cubic threefold is the cone over a projective cubic surface. We use the section \(V_0=1\). Write
\[
H_{\mathrm{cub}}(S+a\cdot t,Q+b\cdot t,T+t,1;U,V)
=\sum_{j=0}^3 E_j\cdot t^j.
\]
Then \(E_0=E_1=E_2=E_3=0\) says that the whole line lies on the surface. We seek the parameters \(U,V\) together with the direction \(a,b\).

Suppose that for \(U\ne0\) the equation \(E_0=0\) is quadratic in \(W=U\cdot V\). Over the resulting quadratic algebra \(A_C\) over \(K_5(U)\), use \(E_1=0\) to eliminate one direction coordinate. After clearing denominators, \(E_2,E_3\) give a quadratic and a cubic in the remaining coordinate. Taking the norm of their Sylvester resultant gives an equation for \(U\). Factors from the chosen linear pivot or from clearing fractions can occur in this norm. Isolate a squarefree factor \(P_m\) of degree \(m\) and verify that each of its roots recovers a unique nondegenerate solution on the chart.

There is a useful cancellation before summing the fields. Write \(E=(E_0,E_1,E_2,E_3)\) and
\[
J=\frac{\partial E}{\partial(a,b,U,V)},\qquad
M=\frac{\partial E}{\partial(a,b,S,Q)}.
\]
On a sheet with \(\det J\ne0\), implicit differentiation gives
\[
\frac{\partial(U,V)}{\partial(S,Q)}=\frac{\det M}{\det J},
\]
where the left side denotes the Jacobian determinant at fixed \(T\). Indeed the first two columns of \(J^{-1}\cdot M\) are the first two coordinate vectors, and the lower right block is minus the matrix of derivatives. Translation along the line fixes \(U,V\). Thus
\[
dU\wedge dV=\frac{\det M}{\det J}\cdot
\big(a\cdot dQ\wedge dT+b\cdot dT\wedge dS+dS\wedge dQ\big).
\]
A factor \(1/\det M\) in a weight multiplying this form therefore cancels. This identity holds as a rational identity even if the chosen expression for the weight requires \(\det M\ne0\).

### Quadratic-cover trace and global residue cancellation

Let \(R_m\) be the roots of \(P_m\) in a splitting field \(L\). For each \(r\in R_m\), let \(w_r\) be a field on the corresponding sheet. The key identity to establish is
\[
\mathcal D(w_r)=\operatorname{Res}_{U=r}(\eta),\qquad
\eta=\operatorname{Tr}_{A_C/K_5(U)}(\eta_{A_C})\cdot dU .
\]
One way to find the coefficient \(\eta_{A_C}\) is to reduce the numerator of the sheet contribution modulo the quadratic in the direction coordinate and use the Schur complement of \(J\) to compare its determinant with the derivative of the resultant. The pole set of the differential must be checked separately. For example, the leading coefficient of the quadratic can occur in a denominator of the reduction even when it is coprime to the norm of the resultant.

Let \(R_{\mathrm{sp}}\) contain the remaining finite poles away from zero, and suppose \(P_m(0)\ne0\). Write \(\operatorname{coeff}_\infty(\eta)\) for the coefficient of \(U^{-1}\) in the expansion of \(\eta/dU\) at infinity. The global residue theorem gives
\[
\sum_{r\in R_m}\mathcal D(w_r)
=\operatorname{coeff}_\infty(\eta)
-\operatorname{Res}_{U=0}(\eta)
-\sum_{r\in R_{\mathrm{sp}}}\operatorname{Res}_{U=r}(\eta).
\]
The right side can often be computed in \(K_5\) from two Laurent expansions and [power sums over the remaining poles](05-computation.md#algebraic-recurrence-power-sums-at-spurious-poles). If it equals \(P_{\mathrm{horiz}}\), the sum of \(w_V\) and the sheet fields solves the equation over \(L\). [Normalized trace](01-certificates.md#combining-certificates-and-descending-coefficients) descends that solution to \(K_5\). When the fields \(w_r\) themselves are rational in \(r\) by a common formula over \(K_5\), their sum is already the ordinary trace from \(K_5[U]/(P_m)\), with no division by \(m\).

The [top-degree formula](01a-generic-fiber.md#integration-in-two-steps) explains why derivatives in the base can help. A term which survives integration along the conic may still become exact on the total space.

### Residues of a moving incidence equation

There is a second use of the parameter curve. One can take residues to recover the **field itself**. This can reduce the number of terms needed to exhibit a denominator, even when a different differential proved the divergence identity.

Let \(C\) be a smooth projective parameter curve over a characteristic-zero field \(K\). Suppose \(n\) homogeneous equations \(f_I\) in \(n\) direction variables vary rationally on \(C\), with resultant \(R\) generically nonzero. Give them variations \(a_I\) of the same degrees. At a parameter \(p\) suppose the equations have exactly one common projective direction over an algebraic closure \(\gamma\). In an affine direction chart \(y\) and local parameter \(t\), write
\[
B=\partial_y f,\qquad b=\partial_t f,\qquad a=(a_I).
\]
Assume the equations and variations are regular there and \(\det[B,b]\ne0\) at \((\gamma,p)\). For any differential \(\eta\) regular at \(p\),
\[
\operatorname{Res}_p\left(\eta\cdot\frac{\delta_a R}{R}\right)
=\left.\frac{\eta}{dt}\cdot\frac{\det[B,a]}{\det[B,b]}\right|_{(\gamma,p)}.
\]
Indeed solve \(n-1\) equations with independent direction derivatives. The remaining equation defines the resultant locally up to a unit. To see the multiplicity, the same elimination in coefficient space gives a smooth equation, and the universal resultant is reduced. The logarithmic variation of the unit is regular. Eliminating the direction columns in the two derivatives of the remaining equation gives the displayed ratio. In particular, one can compare a sheet numerator directly with a variation of its incidence equations.

For the [directional resultant](02-explicit-constructions.md#a-directional-resultant) take a family of complete intersections through a point \(P\). Freeze the parameters in taking variations. If \(L(P)=0\), varying each equation by \(L\cdot S_\alpha\) gives \(a_{\alpha i}=L(E(y))\cdot s_{\alpha,i-1}\), so
\[
\frac{\delta_{(L\cdot S_\alpha)_\alpha}R}{R}=M\cdot L(z).
\]
The contraction is independent of the complementary direction frame, since the change of frame contributes a factor independent of this variation. On the cubic above take \(C\) to be the smooth model of \(E_0=0\). The columns of \(B\) differentiate \(E_1,E_2,E_3\) in \(a,b\). For a quadric source the replacement column is \(L(a,b,1,0)\) times the three coefficients of the quadric on the line. Taking \(\eta=dU/\partial_V E_0\) converts the denominator to the full Jacobian with its orientation sign, by expansion along the first row. A rational weight regular at the sheets can be included in \(\eta\).

Thus a sum of contractions represented this way equals minus the sum of the residues at the complementary poles. These can include boundary points, poles of the weight and zeros introduced by the direction chart. A finite set cut out by a polynomial can often be treated in [one finite algebra](05-computation.md#evaluation-at-a-marked-point).

**Differentiating the sum.** Suppose \(K\) is the base function field and the field components are sums over a Galois-stable collection of geometric points of residues of \(\Omega_i\). For a base derivation \(\partial\), lift it to the function field of \(C\). Then
\[
\partial\sum_p\operatorname{Res}_p\Omega_i
=\sum_p\operatorname{Res}_p\nabla_\partial\Omega_i.
\]
Here \(\nabla\) is [relative Lie differentiation](01a-generic-fiber.md#integration-in-two-steps). After splitting the points, use a uniformizer at a moving point and differentiate the Laurent coefficients with this uniformizer fixed. Changing the lift adds an exact relative differential, of residue zero. In particular, for a divergence with coefficients in \(K\) one can check the source by applying the corresponding operator to the differentials modulo exact relative forms. The zero divergence of the frozen field \(z\) alone says nothing about derivatives of the weights or the motion of the parameter curve.

### The three singular conics of a pencil

Suppose a conic fibration carries a weight with two quadratic factors. Fixing their ratio at a marked point gives a second conic through that point. The pencil generated by the two conics has three singular members. We will obtain a primitive by summing one directional-resultant field for each of them.

Work over \(\mathbb C\) on the chart \(W=1\) of a projective base with affine coordinates \(Z=(S,Q,T)\). Let \(H,A,B\) be cubics and \(R,N,X,Y\) linear forms on this projective base. Put
\[
 \begin{gathered}
 P_0=S\cdot x^2+T\cdot y^2,\qquad F=P_0+H,\qquad
 \alpha=x-R,\quad\beta=y-N,\\
 D_X=S\cdot\alpha^2+A,\qquad D_Y=T\cdot\beta^2+B,\qquad
 W_2=ST\cdot D_XD_Y,\qquad k=-D_X/D_Y.
 \end{gathered}
\]
Work in the function field of \(F=0\), with residue density \(1/(F_x\sqrt{W_2})\) in the coordinates \((Z,y)\). Only logarithmic derivatives of the density enter the divergence. Suppose the conic is smooth and \(k\) is nonconstant on the generic fiber.

Write \(U=1+t,\ V=1+k t,\ l=x+t\alpha,\ n=y+kt\beta\). Completing squares gives
\[
 \begin{aligned}
 UV\cdot(F+t\cdot(D_X+kD_Y))&=VS\cdot l^2+UT\cdot n^2+g,\\
 g&=UV\cdot(H+t A+kt B)+tVS\cdot R^2+ktUT\cdot N^2.
 \end{aligned}
\]
Here \(k\) is frozen at the marked point when forming the pencil. The determinant of the symmetric matrix of the homogenized conic is \(ST\cdot g\), so \(g=0\) selects its singular members. At fixed \(t,k\), the same \(g\) is a cubic in the base coordinates. Suppose the polynomial in \(t\) has three distinct roots with \(tUV\ne0\), and the [directional resultant of §2.4B](02-explicit-constructions.md#a-directional-resultant) of the base cubic is nonzero at each.

A sufficient condition for all these hypotheses is that the cubic surface \(H=0\) is smooth, \(R,N\ne0\) and at least one of \(A,B\) is nonzero. Indeed \(k\) is nonconstant by comparing linear terms modulo the conic equation. Write \(t=U-1,\ kt=V-1\) and regard \(U,V\) as independent. The cubic surface \(g=0\) is generically smooth since at \(U=V=1\) it gives \(H=0\).

We claim that \(g\) is primitive over \(\mathbb C[U,V]\). A parameter factor vanishing at \((0,0)\) would make the coefficients \(-SR^2,-TN^2\) of \(V,U\) proportional, impossible by their orders along \(S=0\). A factor nonzero at the origin restricts to constants on the two axes. By total degree three such a factor would be proportional to \(1+cUV\), leaving the factor \(-VSR^2-UTN^2\). This would make \(H\) singular along \(R=N=0\). Thus there is no parameter factor.

Since the generic cubic is smooth and hence geometrically integral, \(g\) is irreducible in all the variables together. The change to \((t,k)\) preserves irreducibility since it is invertible off \(t=0\) and \(g(0)=H\). Its leading coefficient in \(t\) is \(k\cdot(A+kB)\). Since \(k\) is transcendental over the base field of rational functions, the three roots are distinct and avoid \(tUV=0\). The generic point of the base cubic lies on no line by §2.4B, proving the assertion about the directional resultant.

**Three-conic formula.** The numerator \(ST\cdot(x-X)(y-Y)\) admits an ambient rational field \(p\), regular at the generic point of \(F=0\), with \(p(k)=0\) and
\[
 p(F)=ST\cdot(x-X)(y-Y),\qquad
 \operatorname{div}p-\frac{p(W_2)}{2W_2}=0\pmod F .
\]
The normal equation is an identity. The four free components on \(F=0\) therefore solve the weighted residue equation. The sum over the three singular members can be evaluated by a trace in the cubic algebra of \(g\).

**Proof.** For a base direction \(a\), lift it to a vector tangent to \(F\) that preserves \(Tn^2/(Sl^2)\) at fixed \(t,k\). With
\[
 b=ST\cdot l n\cdot d\log(Tn^2/(Sl^2))=b_Z+b_x\cdot dx+b_y\cdot dy,
 \qquad c=F_x b_y-F_y b_x,
\]
Cramer's rule gives the lift multiplied by \(c\),
\[
 L(a)=(c\cdot a,\ F_y\cdot b_Z(a)-b_y\cdot d_Z F(a),\ b_x\cdot d_Z F(a)-F_x\cdot b_Z(a)).
\]
At a root of \(g\), the two forms \(l,n\) cannot vanish together at the marked point since the pencil identity there would give \(g_t=0\). The ratio is \(-V/U\). In particular the differential of \(VS\cdot l^2+UT\cdot n^2\) there is proportional to \(b\).

For a base quadric \(m\) varying polynomially with \(t\) and rationally with \(k\), let \(z_m\) be the field of §2.4B for \(g\) with the homogenizing coordinate fixed. The ambient identities \(d_Z g(z_m)=m\) and \(\operatorname{div}_Z z_m=0\) hold at fixed \(t,k\). Put
\[
 \mathcal V_m=\sum_{g=0}\frac{L(z_m)}{t\cdot g_t},\qquad
 \delta=Sx\cdot\partial_y-Ty\cdot\partial_x,\qquad
 \mathcal E=x\cdot\partial_x+y\cdot\partial_y .
\]
The field \(\mathcal V_m\) annihilates \(F\). It is rational by symmetry. To extend it off \(F=0\), lift its three base components and its derivative of \(k\) arbitrarily and keep its derivative of \(F\) zero. The two remaining components are uniquely determined since \(F_x k_y-F_y k_x\) is generically nonzero. Two such lifts differ by \(F\) times a tangent field, so their weighted divergences agree modulo \(F\).

Write \(d_0=kx\beta-y\alpha,\ \gamma=Sx\alpha+kTy\beta\). For \(m=m_0+m_1t+m_2t^2\), set
\[
 B_m=\frac{x\cdot m(-1)/R-k^2 y\cdot m(-1/k)/N}{1-k}
     +m_1-\left(1+k+\frac{\gamma}{P_0}\right)m_0 .
\]
We shall prove
\[
 \mathcal V_m(k)=-\frac{4ST}{D_Y}\cdot B_m,\qquad
 \operatorname{resDiv}_W\mathcal V_m=
 -\frac{4ST}{D_Y}\cdot\left(\partial_k-\frac1{2k}\right)B_m,\qquad (1)
\]
where \(\operatorname{resDiv}_W\) denotes divergence for the residue density and \(\partial_k\) on the right holds \(Z,x,y\) fixed. We first use these identities to choose the quadric.

For twice the numerator, start with
\[
 K=T\cdot(y-Y)\cdot\partial_x-SX\cdot\partial_y
   +\frac{STXY}{P_0}\cdot\mathcal E .
\]
This already gives \(K(F)=2ST\cdot(x-X)(y-Y)\). Its derivative of \(k\) is
\[
 \frac{2ST}{D_Y}\cdot\left(\alpha\cdot(Y-y)+k\beta X-\frac{\gamma XY}{P_0}\right).
\]
To cancel this by (1), the coefficient of \(\gamma/P_0\) suggests \(m_0=XY\), while the two divisions in \(B_m\) suggest interpolating the factors to \(R\) and \(N\) at \(U=0\) and \(V=0\), respectively. Take
\[
 m=(UX-(U-1)R)\cdot(VY-(V-1)N).
\]
Then \(B_m=\alpha\cdot(Y-y)+k\beta X-\gamma XY/P_0-d_0/(1-k)\). Since \(\delta k=-2STd_0/D_Y\), the required field is
\[
 2p=K+\frac{\delta}{1-k}+\frac12\mathcal V_m .
\]
In lifting \(\mathcal V_m\), prescribe its derivative of \(k\) by the first formula in (1) **off the conic as well**. Then \(p(k)=0\) identically.

The weighted ambient divergence of the first two terms in the expression for \(2p\) is
\[
 \frac{2ST}{D_Y}\cdot\left(\partial_k-\frac1{2k}\right)B_m .
\]
For \(K\) the ordinary divergence vanishes and the weight contributes the terms from the first three summands of \(B_m\). For the correction use \(\delta D_Y=2STx\beta\) and \(\partial_k d_0=x\beta\). On a field annihilating \(F\), ambient weighted divergence restricts to residue divergence, so (1) proves the claim. ∎

**Proof of (1).** In coordinates \((Z,k)\) the density is
\[
 \varpi=1/(J\sqrt{W_2}),\qquad J=F_x k_y-F_y k_x=-4STd_0/D_Y,
\]
since \(dk/dy\vert_F=J/F_x\). Put
\[
 h=VS l^2+UT n^2,\qquad j=VSxl+UTyn,\qquad \pi=VSx^2+UTy^2,
 \qquad C=c/t=4STj/t.
\]
At the marked point \(g=-h\). Differentiating the pencil identity along \(L(z_m)\) with \(t,k\) frozen gives \(cm=-UVtD_Y\cdot dk(L(z_m))\). Thus in the new coordinates each summand of \(\mathcal V_m\) is
\[
 \frac{C}{g_t}\left(z_m,-\frac{m}{UVtD_Y}\right).
\]
Now \(B_m\) is minus the sum at the roots of \(h\) of the residues of
\[
 \Phi\,dt=\frac{jm}{t^2 UVh}\,dt.
\]
Indeed \(\deg_t m\le2\) gives no residue at infinity, and the other residues give the displayed formula since \(j/h=x/R,y/N\) at \(U=0,V=0\), respectively, and \(j/h=1-\gamma t/P_0+O(t^2)\) at zero. This proves the first part of (1).

For the divergence, the identity \(xn-yl=td_0\) gives
\[
 C^2=-(4ST)^2\left(STUVd_0^2+\frac{\pi g}{t^2}\right).
\]
Hence \((\varpi C)^2=UV/k\) at each root. The contribution of the three base coordinates at fixed \(k\) is therefore
\[
 T_Z=-\sum_{g=0}\frac C{g_t}
 \left(\partial_t+\frac12\left(\frac1U+\frac kV\right)\right)\frac m{g_t}.
\]
Indeed the root moves by \(-d_Zg/g_t\), while the divergence of \(z_m\) at fixed \(t\) is zero. Differentiating \(g_t\) at fixed \(t\) and differentiating \(z_m\) through the moving root supply the two terms of \(\partial_t(d_Zg(z_m))=\partial_t m\).

Differentiating the square identity at a root gives
\[
 C_t-\tfrac12(1/U+k/V)C=C g_t\eta,\qquad
 \eta=\pi/(2STUVt^2d_0^2).
\]
Thus \(T_Z\) is the sum of residues at these roots of
\[
 \left(-\frac{Cm}{g^2}+\frac{C\eta m}{g}\right)dt
 =-4ST\left(\frac{jm}{t h^2}+\frac{\pi jm}{2STd_0^2t^3 UVh}\right)dt .
\]
In the next calculation let \(\delta\) act on expressions in \(x,y,k\) with \(k\) held independent. Using
\[
 \delta h=2UVSTd_0 t,\qquad
 (\pi-t\cdot\delta d_0)\cdot j+td_0\cdot\delta j=P_0h,
\]
the parenthesis multiplied by \(2STd_0^2\) becomes
\[
 (\delta d_0)\Phi-d_0\cdot\delta\Phi+\frac{P_0 m}{t^3 UV}.
\]
The last term is regular at the roots of \(h\). The residue expression for \(B_m\) holds with \(k\) independent when the roots are defined by \(h\). Taking residues commutes with differentiation, including motion of the poles. Consequently \(T_Z=-2\delta(B_m/d_0)\).

Finally the contribution from the last coordinate is
\[
 \frac1\varpi\frac{d}{dk}\left(-\varpi\frac{4ST}{D_Y}B_m\right),\qquad
 \frac{d}{dk}=\partial_k-\frac{D_Y}{2STd_0}\delta.
\]
At fixed \(Z\), \(\varpi\) is proportional to \(1/(d_0\sqrt k)\). Since \(\partial_k d_0=x\beta=\delta D_Y/(2ST)\), the terms from \(\partial_k d_0\) and \(dD_Y/dk\) cancel. This leaves the right side of the divergence formula in (1) plus \(2\delta(B_m/d_0)\), which cancels \(T_Z\). ∎

**Changing the quadric by a polar.** A summand in \(\mathcal V_m\) simplifies when \(m\) is a directional derivative of the homogeneous cubic. For a homogeneous base direction \(a\), write \(\bar L(a)=L(a_Z-a_W\cdot Z)\). At a root of \(g\),
\[
 L(z_{\partial_a g})=\bar L(a).
\]
Indeed for a component \(\ell\) of \(\bar L\) the variation of \(g\) by \(\ell\cdot\partial_a g\) comes from the linear change \(Z'\mapsto Z'+\epsilon\cdot\ell(Z')\cdot a\). It fixes the marked point. On the quotient by that point its determinant is \(1+\epsilon\cdot\ell(a)\). Changing representatives modulo the point adds only multiples of lower Taylor terms. The directional resultant thus changes by the sixth power of this determinant, and the factor \(1/6\) in §2.4B gives the identity.

For \(a=a_0+t\cdot a_1\), each component of \(\bar L(a)\) has degree at most three in \(t\). Write \([t^j]\) for coefficient extraction. Taking the residues at zero and infinity of \(\bar L(a)\,dt/(t\cdot g)\) gives
\[
 \mathcal V_{\partial_a g}
 =-\frac{\bar L|_{t=0}(a_0)}{g(0)}
   +\frac{[t^3]\bar L(a)}{[t^3]g}.
\]
This calculation works for the sum defining \(\mathcal V\) regardless of the degree restriction on \(m\) in (1).

**A strict affine lift.** In fact the ambient weighted divergence can vanish identically. Introduce a scalar \(s\), replace \(H\) by \(H-sW^3\) before setting \(W=1\), and perform the construction on \(F=s\). The generic nonvanishing assumptions persist from \(s=0\). In lifting the three base components, impose the two ambient identities for \(p_s\) above, namely \(p_s(k)=0\) and \(p_s(F)=ST\cdot(x-X)(y-Y)\) independent of \(s\). All operations are rational and regular at the generic point of the original fiber. Substitute \(s=F\). The weighted divergence with \(s\) frozen vanishes after substitution. The chain rule adds only \((\partial_s p_s)(F)=\partial_s(p_s(F))=0\), as claimed. The substitution may change the ambient denominator.

### Two permutation blocks

For the general even sextic symmetric in each triple of variables, the three-conic formula gives explicit fields for every odd numerator invariant under both permutation groups. The [two-reflection theorem](#two-reflections) gives support on the whole involution-invariant Hodge sector. The construction here uses the additional symmetry of the numerator.

Write \((a,Q,r)\), \((b,W,s)\) for the elementary symmetric functions of the two triples and \(S=a^2,\ T=b^2\). The general equation is
\[
 H_0(S,Q,T,W)+c\cdot r^2+d\cdot s^2+ar\cdot\ell+bs\cdot\ell',
\]
where \(H_0\) is cubic and \(\ell,\ell^\prime\) are linear in the four base variables. For \(cd\ne0\) complete the squares using
\[
 x=\sqrt c\cdot r/a+\ell/(2\sqrt c),\qquad
 y=\sqrt d\cdot s/b+\ell'/(2\sqrt d).
\]
This gives \(F=H+Sx^2+Ty^2\). The discriminant of the first block is
\[
 \Delta_X^2=\tfrac4{27}(S-3Q)^3-27\left(r-a\cdot(9Q-2S)/27\right)^2,
\]
so \(-c\Delta_X^2/27\) has the required form, as does \(-d\Delta_Y^2/27\). The sufficient hypotheses above hold generically, since \(H\) is arbitrary and the two shifts vary freely.

Homogenize the strict affine field with degree two in \((S,Q,T,W,x,y)\), keeping the \(W\) component zero. Its weighted divergence still vanishes, and its normal component has degree four. The Jacobian determinant of the coordinate map is a nonzero constant times \(\Delta_X\Delta_Y\), so the pulled-back \(\sqrt{W_2}\) is a constant times \(ab\) times the Jacobian. The field divided by \(\sqrt{W_2}\) has ordinary divergence zero. Its Piola pullback is rational and, after constant rescaling, has normal component
\[
 \frac{ST}{ab}\cdot(x-X)(y-Y)=ab\cdot(x-X)(y-Y).
\]
Varying \(X,Y\) and taking differences gives \(ab\) times \(xy\), either of \(x,y\) times any linear form on the base, and all quadrics on the base. In elementary symmetric coordinates these span the odd invariant sextics.

For higher poles use [coefficient differentiation](02-explicit-constructions.md#26-coefficient-differentiation) within this family, keeping the target fixed in the original variables and choosing the square roots locally where \(cd\ne0\). Every odd invariant monomial of degree \(6q\) factors into one odd invariant sextic and \(q-1\) even ones. Indeed extract one of \(ab,as,rb,rs\), leaving a product of \(S,Q,T,W,ar,bs,r^2,s^2\). Remove sextics, replace squares of \(ar,bs\) by \(Sr^2,Ts^2\), and group the remaining factors of weights two and four into sextics whenever possible. The only possible remainder above degree six is \(as\) or \(rb\) times \(ar\cdot bs\). In the first case extract \(s^2\), and in the second extract \(r^2\). This proves the factorization.

For \(1\le q\le4\), [specialization](01-certificates.md#pencils-and-specialization) gives existence at every smooth member where the formulas degenerate. For \(q>4\) the degree \(6q\) exceeds the socle degree \(24\) of the Jacobian ring. Apply [Jacobian reduction](01-certificates.md#jacobian-reduction-and-exact-verification), projecting to the same symmetries at each step by averaging.

## 3B.12 Two-prime \(p\)-curvature simplicity and algebraic formalization

### Regular frames and rational primitives

Let \(K=k(t_e:e\in E)\) be a coefficient field with constants \(k\) of characteristic zero and \(H_t=H_0+\sum_{e\in E}t_e z^e\). Choose a finite-dimensional space \(V\) with connection, given in a basis of pole symbols with the differentiation rule of [Chapter 1B](01-certificates.md#twisted-divergence-and-singular-specialization). Suppose that rational realization of these symbols intertwines the connections. Put
\[
W_{\mathrm{rat}}=\ker\left(V\xrightarrow{\rho_{\alpha,s}}
K(z)/\operatorname{im}\mathcal D_{H_t,\alpha}\right).
\]
This kernel is the space of linear combinations admitting rational primitives. It is stable under all coefficient derivatives. Consequently, if \(V\) is simple as a differential module, one nonzero vector in \(W_{\mathrm{rat}}\) suffices. The nonvanishing must be checked in \(V\), before rational realization. For a geometric frame the corresponding map is restriction of projective cohomology to the generic point, with kernel \(N^1_{\text{a}}\). For a formal frame the argument only requires the displayed map.

Two different graph conditions arise. Strict growth is useful in the Hodge-theoretic arguments, where one compares dimensions. With opposite prime shifts one can instead follow individual leading coordinates, even when the pole levels have different sizes.

### Strict growth

**Definition (strict growth).** Let \(\mathcal M\) be a collection of linear maps from an \(m\)-dimensional space \(A\) to an \(n\)-dimensional space \(B\), with \(m,n>0\). For \(U\subseteq A\) put \(\mathcal M U=\sum_{M\in\mathcal M} M(U)\). Say that the maps **grow strictly** if \(\mathcal M A=B\) and
\[
\frac{\dim\mathcal M U}{n}>\frac{\dim U}{m}
\qquad (0\ne U\subsetneq A).
\]
The normalization allows unequal dimensions. Higgs maps in [§3D.7](03d-hodge-loci.md) and their composites in [§4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors) give the equal-dimensional case.

**Strict-growth lemma.** Suppose that in ordered bases each map sends each basis element to zero or to a nonzero multiple of a basis element, in strictly increasing order on the surviving indices. Join two indices if they occur as an input and its output. Strict growth is equivalent to every output having a neighbor and
\[
\frac{|N(S)|}{n}>\frac{|S|}{m}
\]
for every nonempty proper subset \(S\) of the input indices. This graph condition is invariant under reversing the two sides.

*Proof.* Test on coordinate subspaces for necessity. Conversely, take the leading indices of vectors in \(U\), using the last nonzero coordinate. Row reduction gives exactly \(\dim U\) such indices. Each neighbor of a leading index occurs as a leading index in \(\mathcal M U\), by monotonicity. This proves sufficiency. For reversal, every input has a neighbor as well. If a nonempty proper set \(T\) of outputs misses some inputs, apply the strict inequality to the complement of \(N(T)\), whose neighbors avoid \(T\). This gives \(|N(T)|/m>|T|/n\). ∎

For example, suppose every output has \(d\) designated inputs among its neighbors, partitioning the inputs. If each output has an additional edge to the group of its successor in a single cycle of outputs, every proper nonempty \(T\) has more than \(d|T|\) neighbors. This proves strict growth for any ratio \(m:n=d:1\), including the \(32:16\) frame of the cubic cover. In the equal-dimensional case a perfect matching and strong connectivity after contracting its edges suffice, as in §4.4.

### Two-prime \(p\)-curvature simplicity

For monomial directions a pivot argument works with **any number of pole levels**. There is a version for rational primitives in which even linear independence of the symbols in a cohomology group is unnecessary.

Let \(H\) be a polynomial family in independent parameters \(t\), over a characteristic-zero field \(k\), of weighted degree \(D\) with variable weights \(w_i\) dividing \(D\). Impose also a grading by a finite abelian group, with \(H\) of character zero. At the origin suppose
\[
 H_0=\sum_i c_i\cdot z_i^{d_i},\qquad d_i=D/w_i\ge2,\qquad c_i\ne0.
\]
Fix a character \(\chi\), retaining the constant symbol at index zero for the trivial character. Use the frame of symbols \(\langle z^a,j\rangle\) with
\[
 0\le a_i\le d_i-2,\qquad \sum_i w_i\cdot a_i=Dj,\qquad \operatorname{char}(z^a)=\chi .
\]
Take any collection of constant parameter directions with derivatives of \(H\) at the origin nonzero multiples of monomials \(z^e\). Join \(a\) to \(a+e\) whenever both belong to the frame.

**Connected translation criterion.** If this graph is connected, one nonzero vector of rational relations over \(k(t)\) implies that every symbol in the sector has zero rational realization. More precisely, use the map \(\rho_{\alpha,s}\) of [Chapter 1B](01-certificates.md#twisted-divergence-and-singular-specialization) with \(\alpha-s\) outside the nonpositive integers. A relation means that a linear combination of the realizations is a twisted divergence over \(k(t)(z)\). Nonvanishing refers to the coefficient vector. When the symbols are a free frame with the indicated reduction and connection rules, every differential submodule is zero or the whole module.

*Proof.* **Reduction at the diagonal.** In each weighted degree and character replace each monomial \(z^b\) by the polynomial
\[
 W_b=\prod_i z_i^{\,b_i\bmod(d_i-1)}\cdot
       \left(\frac{\partial_iH}{d_i\cdot c_i}\right)^{\lfloor b_i/(d_i-1)\rfloor}.
\]
These polynomials specialize to the monomial basis. Inverting the coefficient matrix is therefore regular at the origin. Multiplication by a partial carries a basis element to a nonzero scalar times another one with the corresponding exponent increased by \(d_i-1\). Thus the reduced monomials give a basis modulo the gradient ideal. In the symbol calculation remove one gradient factor at a time by \(\langle Q\cdot\partial_iH,j+1\rangle=\langle\partial_iQ,j\rangle\). The index drops, and at degree zero no gradient factor remains. In particular a numerator surviving modulo the gradient gives a nonzero vector at its highest level.

**Specializing relations.** Let \(W_0\) consist of values at the origin of polynomial vectors giving relations over the function field. Clear denominators in a nonzero relation. Apply coefficient connections along a shortest list of derivatives giving a nonzero value on its coefficients. All terms differentiating the symbols carry lower derivatives of those coefficients, so their reductions vanish at the origin. Clearing the reduction denominators, which are units there, gives \(W_0\ne0\). This operation specializes only the coefficients of relations. The primitives themselves may have poles in the parameters.

**Opposite shifts.** Fix \(v\in W_0\), a polynomial lift, and a linear functional \(l\) annihilating \(W_0\). Apply one chosen coefficient connection \(p\) times to the lift, then reduce and evaluate. The result pairs to zero with \(l\). Before reduction mark a pole index \(j\) by \(u^j\). In direction \(\delta\) the operator is \(\partial_\delta-u\cdot\partial_\delta H\). Its \(p\)-th iterate on a coefficient \(g\) is
\[
 p!\cdot [s^p]\left(\exp\bigl(-u\cdot(H(t+s\cdot\delta)-H(t))\bigr)\cdot g(t+s\cdot\delta)\right)
\]
by the product rule in characteristic zero. Only powers \(0,\ldots,p\) in the exponential contribute. For each power \(i<p\) the integer \(p!/i!\) vanishes modulo \(p\). Thus at the origin only \(g(0)\cdot(-u\cdot\partial_\delta H(0))^p\) remains. Up to a common nonzero scalar this is the shift \(a\mapsto a+p\cdot e\) at index \(j+p\). For an affine-linear direction this is just the binomial theorem for two commuting operators.

This reduction modulo \(p\) needs no uniform bound on the poles of any primitive or on the degrees of the reduction matrices. For each \(p\) the pairing is zero in characteristic zero. Its value can be computed by diagonal reduction alone, since each change of basis specializes to the identity. All denominators in that computation belong to the ring generated by the fixed coefficients of the lift, \(l\), the direction, the deformation and the inverses of \(d_i\cdot c_i\). Enlarge this finitely generated \(\mathbb Z\)-algebra by the inverses of the nonzero entries of \(v,l\) and the chosen direction scalars. Its spectrum has constructible image containing the generic point of \(\operatorname{Spec}\mathbb Z\), so reduction to \(\overline{\mathbb F}_p\) is possible for every sufficiently large \(p\).

Write \(a_i+p\cdot e_i=d_i\cdot r_i+b_i\), \(0\le b_i<d_i\). A residue \(b_i=d_i-1\) kills the term. Otherwise the multiplier in this coordinate is
\[
 (d_i\cdot c_i)^{-r_i}\prod_{j=0}^{r_i-1}(b_i+1+d_i\cdot j).
\]
Indeed the pole index left after these reductions is \(\sum b_i/d_i\), positive if a forbidden residue remains. Reading the factors backwards, a zero occurs, including the forbidden residue, exactly when
\[
 d_i\mid a_i+1+p\cdot h\quad\text{for some }0\le h\le e_i .
\]
In fact the factors are \(a_i+1+p\cdot e_i-d_i\cdot j\) for \(1\le j\le r_i\). A multiple of \(p\) among them corresponds to \(d_i\cdot j=a_i+1+p\cdot h\), using \(a_i+1<p\), and \(j=r_i+1\) accounts for the forbidden residue. Hence primes \(p\equiv1\bmod D\) give precisely the translations \(a\mapsto a+e\) staying in the box, and primes \(p\equiv-1\bmod D\) give precisely \(a\mapsto a-e\). Each class has arbitrarily large primes.

**Pivots.** Order the exponents lexicographically. If \(a\) is the first nonzero coordinate of \(v\) and \(b=a+e\) is missing as such a pivot, row reduction gives an annihilator \(l\) whose last nonzero coordinate is \(b\). At a sufficiently large prime of the first class exactly one term survives in the pairing, from \(a\) to \(b\), since every later input goes to a later output or to zero. This is impossible. The other prime class gives the converse. Thus all vertices are pivots. Lifting a basis gives a matrix of relations invertible at the origin and hence over the function field. Reduction supplies the other symbols. The argument applies verbatim to vectors in a differential submodule of a free frame whenever reduction computes the connection there. ∎

**Mixed directions.** More generally, fix one lexicographic order. For each nonzero polynomial in the tangent image at the diagonal point use its least monomial \(z^e\) for forward arrows \(a\to a+e\) and its greatest monomial \(z^{e'}\) for reverse arrows \(a+e'\to a\). Strong connectivity suffices. Frobenius separates the terms in the \(p\)-th power. In either prime class every other translation has strictly greater displacement in the fixed order, so the same pivot pairing isolates one entry. For monomial directions both arrows are available. In the two-level case strict growth implies connectivity.

### Specialization and algebraic homogenization

To specialize a generic rational primitive at \(t_*\), take a line \(t=t_*+s\cdot\delta\) on which its cleared denominator is not identically zero. Such a direction exists over every infinite field. The resulting \(H(t_*+s\cdot\delta)\) can be nonlinear in \(s\). If \(H(t_*)\ne0\) and the source is regular at the target, the [singular specialization theorem of Chapter 1B](01-certificates.md#twisted-divergence-and-singular-specialization) gives a twisted primitive there. The primitive may have poles in \(s\) before specialization.

When \(H_{\mathrm{target}}\) and \(A\) are homogeneous, substituting \(z\mapsto u\cdot z\) and extracting the required homogeneous Taylor coefficient via a polynomial derivative recursion yields a homogeneous rational core primitive of the exact degree required by the [cyclic suspension of Chapter 2, §2.8](02-explicit-constructions.md#suspending-a-weighted-core-primitive). On a separated sextic \(F=H_{\mathrm{target}}(x)+B(v_0,v_1)\), pure monicity in the binary coordinates proves coprimality of the suspended denominator with \(F\) directly, producing an ambient fourfold certificate with no smoothness assumption on \(H_{\mathrm{target}}\) in the specialization step.

### Detecting a nonzero relation

There are two ways to produce the nonzero vector. In the geometric case, a supported correspondence can be evaluated before restriction to the generic point. Suppose the projected class on \(C\times T\), for a curve \(C\), is a nonzero tensor in \(H^1(C)\otimes V\), and vanishes on \(C\times(T\setminus D)\). By Künneth its contraction with every functional on \(H^1(C)\) lies in the kernel of restriction. Some contraction is nonzero. This proves precisely the nonvanishing needed for simplicity, with no need to invert a correspondence.

The algebraic construction uses a differential on a parameter variety to detect a nonzero coordinate in the polynomial frame. A separate homotopy expresses its realization as a rational divergence.

## 3B.13 Double octic threefolds, matrix factorizations, and deck-involution descent

A deck involution on a quotient can act on the generic image even when it does not come from an automorphism in the original coordinates. We describe the resulting double-octic calculation, then prove the trace identity used to detect rational primitives for both double and triple covers.

### Dihedral quotients, deck-involution descent, and squared-Jacobian pullback

Write the six coordinates as \((a,x_+,x_-\mid b,y_+,y_-)\) and let \(\tau\) change the signs of the second block. Let \(j\) negate \(a,b\) and interchange the subscripts \(+,-\) in both blocks. For a primitive eighth root \(\epsilon\) put
\[
g:(a,b)\longmapsto(b,a),\qquad
(x_\pm,y_\pm)\longmapsto\epsilon^{\pm1}\cdot(y_\pm,x_\pm).
\]
Then \(jgj=g^{-1}\), and \(r=g^2\) has order four.

**Dihedral sector theorem.** Let \(X=(F=0)\) be a smooth sextic fourfold with \(F\) invariant under \(g,j,\tau\). Then
\[
 H^4(X,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X,\mathbb Q).
\]
The linear system has 21 coefficients. In primitive cohomology the two sectors with signs \((-1,1,1)\) and \((1,1,1)\) on \((g,j,\tau)\) have Hodge numbers \((0,18,60,18,0)\) and \((0,13,60,13,0)\), respectively.

**Reduction to two pencils.** Each of \(\langle r^2,j\rangle\) and \(\langle r^2,rj\rangle\) is a Klein four-group whose nonidentity elements have trace \(-2\) on the six coordinates. Thus each nontrivial character occurs twice and the trivial character is absent. Projectively these are the [paired signs of §3B.9](#3b9-paired-signs), so both groups act trivially modulo divisor support. Together they generate \(\langle r,j\rangle\), normalized by \(g,\tau\). Averaging over this subgroup preserves \(\tau\)-invariance and changes a class only by a supported class. On the resulting fixed space \(g\) acts as an involution commuting with \(\tau\), since their commutator is scalar. The ambient class is supported, leaving just the two primitive sectors in the theorem.

The determinants of \(g,j,\tau\) are \(-1,1,-1\). Thus a residue in the sector with signs \((\sigma,1,1)\) uses a numerator with signs \((-\sigma,1,-1)\). We construct a double-octic pencil for each sign and prove support below by twisted divergence.

Give \(x_\pm,y_\pm\) angular weights \(\pm1\), and \(a,b\) weight zero. By invariance under \(r\),
\[
F=F_0+U+V,\qquad \operatorname{wt}(F_0,U,V)=(0,4,-4).
\]
Write \(\Delta=U-V\) and put
\[
\begin{aligned}
 u&=x_+\cdot x_-,& v&=y_+\cdot y_-,\\
 w&=x_+\cdot y_-+x_-\cdot y_+,& m&=x_+\cdot y_--x_-\cdot y_+,\\
 R&=a^2+b^2,& S&=u+v,\\
 d&=a^2-b^2,& e&=u-v,\qquad c=a\cdot b .
\end{aligned}
\]
By pairing opposite weights, the weight-zero ring is generated by \(a,b,u,v,w,m\), with \(m^2=w^2-4u\cdot v\). In even total degree the remaining degree in \(a,b\) is even, so \(j\)-invariance eliminates odd powers of \(m\). Thus any such \(j\)-invariant form of degree \(2D\) is a degree-\(D\) form in \(R,S,c,w,d,e\), with
\[
 R^2=d^2+4c^2,\qquad m^2=w^2-S^2+e^2 .
\]
Here \(g\) negates just \(d,e\), and \(\tau\) negates just \(c,w\).

**The two charts.** Take the following parameters and homogeneous coordinates, always writing \(\beta(p_0,p_1,p_2,p_3)=(p_0,p_1,-p_2,-p_3)\) for the action induced by \(\tau\).
\[
\begin{array}{c|c|c}
 \sigma & \lambda & p\\ \hline
 -1 & e/d & (R,S,c,w)\\
 +1 & S/R & (d,e,c,w)
\end{array}
\]
In the first chart every \(g\)-invariant form as above descends to a degree-\(D\) form in \(p\) over \(\mathbb C(\lambda)\). Indeed \(e=\lambda\cdot d\) and all remaining powers of \(d\) are even.

In the second chart suppose \(D\) is even and the \(g,\tau\) signs agree. Substituting \(S=\lambda\cdot R\) leaves \(R\) and the four coordinates \(p\). The product \(g\tau\) fixes \(R\) and negates all four coordinates, so after averaging every term has even degree in \(p\). Its \(R\)-exponent is therefore even too. Replacing \(R^2\) by \(d^2+4c^2\) gives a degree-\(D\) form in \(p\).

In either chart, on \(F=0\) we have
\[
 Z=m\cdot\Delta,\qquad Z^2=H_\lambda(p)=m^2\cdot(F_0^2-4U\cdot V).
\]
Indeed the branch expression has \(D=8\) and is fixed by \(g,j,\tau\), so it descends to a \(\beta\)-even octic in both charts. The deck involution \(\delta\) negates \(Z\), as do \(g\) and \(\tau\). In the first chart \(g\) fixes the base coordinates, while in the second it induces \(-\beta\). In both charts \(\delta\tau\) acts as \(\beta\) with \(Z\) fixed. On a smooth model of a double cover of a rational fourfold the deck action on \(H^4_\eta\) is negative by [quotient transfer](03-geometric-support.md#finite-covers-and-quotients). The calculation below works directly with forms even when the branch is singular.

The two coordinate Jacobians satisfy
\[
\det\frac{\partial(F,\lambda,p)}{\partial(a,x_+,x_-,b,y_+,y_-)}
=16\sigma\cdot Z.
\]
Indeed the signed first-row cofactors are \(4\sigma\cdot m\cdot(0,x_+,-x_-,0,y_+,-y_-)\). The angular Euler field annihilates the last five rows, and expanding the cofactor in the \(x_+\) column gives \(4\sigma\cdot m\cdot x_+\), fixing the scalar. The field sends \(F\) to \(4\Delta\). The determinant is a unit at \((F)\). In fact \(U,V\) are nonzero since otherwise the corresponding angular line would be singular on \(X\), and \(\Delta\) cannot be a multiple of \(F\) by its signs. In particular \(H_\lambda\ne0\) and \(\lambda,p\) are algebraically independent on the affine cone over \(X\).

**Pole one on a general chart.** For an individual numerator the following Piola calculation works directly on a rational chart. Let \(F,A\in\mathbb C[z_0,\ldots,z_5]_6\) with \(F\) prime, and let \(U=(s,\lambda,p_0,p_1,p_2,p_3)\) be six rational functions in \(\mathbb C(z)\) regular at \((F)\) with \(s=F\) and Jacobian determinant \(j=\det(\partial U/\partial z)\) a unit in \(\mathcal O_{(F)}\). Write \(J=\partial U/\partial z\) and \(k=\mathbb C(\lambda)\). Suppose \(k(p)\) embeds in \(\mathcal O_{(F)}\) with its indicated coordinate derivations, and suppose there exist a \(\beta\)-even octic \(H\in k[p]_8^+\), a \(\beta\)-odd octic \(G\in k[p]_8^-\), and \(r_0,s_0\in\mathcal O_{(F)}\) such that

\[
j^2=H+F\,r_0,\qquad A\cdot r_0+2(G-H\cdot\partial_s A)=F\cdot s_0.
\]

If \(w=(w_0,w_1,w_2,w_3)\in k(p)^4\) satisfies the four-variable **twisted-divergence equation**

\[
\mathcal D_{H,1/2}(w)=\sum_{i=0}^3\left(\partial_i w_i-\frac{\partial_i H}{2H}\,w_i\right)=-\frac{G}{H},
\]

then the pulled-back vector field \(b=J^{-1}(A,0,w)\in\mathcal O_{(F)}^6\) satisfies \(b(F)=A\) and, by the Piola identity \(2j^2\operatorname{div}_z b=2j^2\operatorname{div}_U(A,0,w)-(A,0,w)(j^2)\),

\[
2j^2\operatorname{div}_z b
=F\bigl(2r_0\operatorname{div}_U(A,0,w)-(A,0,w)(r_0)-s_0\bigr)\in F\,\mathcal O_{(F)}.
\]

Indeed \(2H\cdot\operatorname{div}_U(A,0,w)-(A,0,w)(H)=-2(G-H\cdot\partial_s A)\). The correction vanishes when \(A\) comes from the base field \(k(p)\). Clearing and extracting the homogeneous component as in [§2.7](02-explicit-constructions.md#clearing-a-residue-primitive) gives the certificate.

### Moving curves and matching irreducibility on double octics

Fix four variables \(p=(x,y,u,v)\) with the sign involution \(\beta(x,y,u,v)=(x,y,-u,-v)\), and write \(S_m^\pm\) for the \(\beta\)-eigenspaces of degree-\(m\) forms. Over the open set \(\mathcal F\subset S_8^+\) of smooth branch surfaces, the double octic threefold \(T_f=\{\zeta^2+f=0\}\subset\mathbb P(1,1,1,1,4)\) has trivial canonical bundle and \(\beta\)-invariant volume form. Passing to the finite quotient \(w\mapsto iw\) (\(\zeta=w^4\)) of the octic threefold \(w^8+f=0\subset\mathbb P^4\), Griffiths residues at the Fermat member \(f_0=\sum_i x_i^8\) show that \(H^3(T_f)^-\) has Hodge numbers **\((0,72,72,0)\)**—purely of level one—with \((2,1)\) and \((1,2)\) bases indexed by the \(72\)-element sets

\[
I_j=\{a\in\{0,\ldots,6\}^4:\ |a|=8j,\ a_2+a_3\text{ odd}\}\qquad(j=1,2),
\]

identified by complementation \(u=\mathbf 6-b\) (\(a+u\le\mathbf 6\) iff \(a\le b\) componentwise).

**Matching strict-growth lemma.** On two copies of \(I_1\) joined whenever \(a+u\le\mathbf 6\), every nonempty proper subset \(S\subset I_1\) satisfies \(|N(S)|>|S|\).

*Proof.* Every vertex \(u\in I_1\) splits into two pairs \((u_0,u_1)\) and \((u_2,u_3)\) of odd sums \((1,7)\) or \((3,5)\) in either order. Define an involution \(M:I_1\to I_1\) by replacing each pair with the entries of the other pair arranged larger-against-smaller. In both sum cases the smaller entries are at most \((0,3)\) or \((1,2)\), giving \(u+M(u)\le\mathbf 6\), so \(M\) is a perfect matching. The \(16\) vertices \(C=\{u\in I_1:u_i\le3\}\) form a complete bipartite block preserved by \(M\), and every \(u\in I_1\) has a neighbor in \(C\) (assign sum \(3\) opposite the larger pair and sum \(5\) opposite the smaller pair within capacities \(\min(3,6-u_i)\)). If \(N(S)=M(S)\) with \(S\neq\emptyset\), then \(N(S)\) meets \(C\), hence \(S\) meets \(C\), hence \(C\subset N(S)=M(S)\), hence \(C\subset S\), forcing \(N(S)=I_1\) and \(S=I_1\). ∎

Because the polarized infinitesimal period pairing \(H_d(a,u)\) at Fermat is nonzero precisely when \(a+u+d=\mathbf 6\), lexicographic leading-index elimination and Zariski closure of orthogonal Grassmannians imply that \(H^3(T_f)^-\) has **no proper nonzero rational subvariation** over any nonempty Zariski open of \(\mathcal F\).

To produce one nonzero correspondence class, consider the dominant family of even octics

\[
Y=(a,b,c,h,k)^{\mathsf T}\in S_4^-\times S_4^+\times S_4^+\times S_2^+\times S_6^+,
\qquad f=-a^2+bc+hk.
\]

For general \(Y\) with \(f\in\mathcal F\), the complete-intersection curve \(C=\{\zeta-a=b=h=0\}\subset T_f\) is smooth and connected, and the Artinian complete intersection \(R=\mathbb C[p]/(h,a,b,c)\) has odd socle degree ten. Choosing a nonzero socle functional \(\ell:R_{10}\to\mathbb C\), the pairing \((L,\sigma)\mapsto\ell(kL\sigma)\) on \(R_2^+\times R_2^-\) (dimensions \(5\) and \(4\)) has generic rank \(4\); thus the presentation map is submersive and a nonzero \(L\) in its left kernel lifts to a vertical tangent motion \(\dot h=L\) at fixed \(f\). In the normal sequence \(0\to N_{C/T_f}\to\mathcal O_C(4)\oplus\mathcal O_C(4)\oplus\mathcal O_C(2)\xrightarrow{(2a,c,k)}\mathcal O_C(8)\to0\), the Kodaira–Spencer pairing against \(A\in S_8^-\) reduces on the cover \(\{a\neq0\},\{c\neq0\}\) to the Čech class \([AL/(2ac)]\in H^1(C,K_C)\), which is nonzero whenever \(\ell(AL)\neq0\). Slicing the parameter space to a family of parameter curves \(L_f\) gives a nonzero rational correspondence \(H^1(L_f,\mathbb Q)(-1)\to H^3(T_f,\mathbb Q)^-\), which is therefore surjective by irreducibility.

### Moving matrix factorizations

In a family of presentations of a fixed polynomial, differentiating the presentation gives a differential form on the parameter space. Its regularity explains how a determinant at a single generic point can detect a cohomology class.

Let \(K\) be a field of characteristic zero, \(H\in K[z_1,\ldots,z_N]\) and \(v_1,\ldots,v_r\) polynomial \(K\)-derivations. Choose an ideal \(I\) containing all \(v_iH\), with radical \((z_1,\ldots,z_N)\), and put \(R=K[z]/I\). The number of derivations can differ from the number of variables. Let \(B\) be a smooth integral projective variety over \(K\) with function field \(L\). The \(v_i\) fix \(L\), and parameter differentials \(d_B\) fix the \(z_i\).

**Definition (trace form).** For a matrix \(D\) over \(L[z]\) with \(D^2=H\cdot\operatorname{id}\) and \(b\ge1\), let \(\theta_D\in R\otimes_K\Omega^b_{L/K}\) have value
\[
 \operatorname{Alt}_{\delta_1,\ldots,\delta_b}
 \operatorname{Tr}\bigl((v_1D)\cdots(v_rD)\cdot(\delta_1D)\cdots(\delta_bD)\bigr)\bmod I
\]
on parameter derivations, using the signed average over the \(b!\) permutations. For \(r+b\) odd use the ordinary trace. For \(r+b\) even take a graded space, \(D\) odd and \(\operatorname{Tr}\) the supertrace, the trace on the even part minus that on the odd part. In block form \(D=\left(\begin{smallmatrix}0&Q\\P&0\end{smallmatrix}\right)\) the square relation says \(QP=PQ=H\cdot\operatorname{id}\). For ordinary partial derivatives the graded formula is related to the trace formula for matrix factorizations of [Polishchuk–Vaintrob](https://arxiv.org/abs/1002.2116).

**Regularity theorem.** The trace form belongs to \(R\otimes_K H^0(B,\Omega^b_{B/K})\), even if the entries of \(D\) have poles on \(B\). In particular the span over \(K\) of its scalar components has dimension at most \(h^0(B,\Omega^b_{B/K})\).

*Proof.* Before alternation each differentiated matrix \(A\) in the product satisfies \(DA+AD=0\bmod I\), by differentiation of the square. Under a change of basis, graded when appropriate, the differentiated factors after conjugating back change by commutators \([U,D]\) with \(U\) even in the graded case. These new factors also anticommute with \(D\) modulo \(I\). Replace them one at a time. After cyclic permutation each error has trace, up to sign, of \([U,D]\cdot A_1\cdots A_{r+b-1}\). Moving \(D\) across the other factors contributes \((-1)^{r+b-1}\), canceled by the cyclic trace sign in the graded case. Hence every error vanishes. The trace is additive on block triangular matrices, so it is additive in exact sequences of such modules split over the underlying ring.

Fix a prime divisor of \(B\), with local ring \(\mathcal O\) and uniformizer \(t\). Set
\[
A=\mathcal O[z]_{(t,z)},\qquad A'=L[z]_{(z)},\qquad
S=A[w]/(w^2-H).
\]
In the graded case give \(w\) odd degree, using the associative algebra with the displayed square relation. Over \(A'\) the matrix makes a free \(A'\)-module into a module for \(w\). Inside it take the finite \(S\)-module generated by a homogeneous basis in the graded case, or any basis otherwise. It recovers the original module over \(A'\). Successively take surjections from finite free \(S\)-modules onto this module and the resulting kernels, allowing grading shifts. Since \(S\) is free over \(A\) and \(A\) is regular local of dimension \(N+1\), the kernel after \(N+1\) steps is free over \(A\) by [finite global dimension](https://stacks.math.columbia.edu/tag/065U). In the graded case its two summands are free as well.

After localization to \(A'\) all the sequences split as sequences of underlying free modules, starting with the original one. Multiplication by \(w\) on a free \(S\)-summand has matrix \(\left(\begin{smallmatrix}0&H\\1&0\end{smallmatrix}\right)\) in the basis \(1,w\). Its parameter derivative is zero. Thus the trace of the last kernel equals the original trace up to sign over \(A'\), by additivity. The last kernel has a matrix over \(A\). For every tuple \((\delta_1,\ldots,\delta_b)\) regular at the chosen divisor all the derivations preserve \(A\), so its trace modulo \(I\) lies in
\[
A/IA=\mathcal O\otimes_K R\ \subset\ L\otimes_K R=A'/IA'.
\]
The equalities use nilpotence of the ideal of the origin in \(R\). Testing on the dual of a local basis of differentials shows that \(\theta_D\) is regular there. A rational section of a vector bundle on a smooth variety regular in codimension one is regular everywhere. ∎

**Corollary (non-exactness on a parameter curve).** Suppose \(b=\dim B=1\) and \(0\ne\delta\in\operatorname{Der}_K L\). No nonzero scalar component of \(\theta_D(\delta)\) lies in \(\delta L\). Indeed equality to \(\delta g\) would identify the corresponding regular differential with \(dg\), since evaluation on \(\delta\) is injective. In characteristic zero a pole of \(g\) would give a pole of \(dg\), and a regular function on a projective integral curve is algebraic over \(K\). Thus \(dg=0\).

In particular, if \(\theta_D\ne0\) there is a \(K\)-linear functional \(m:L\to K\) killing \(\delta L\) with \((1\otimes m)\theta_D(\delta)\ne0\). Choose a nonzero component and separate its class in \(L/\delta L\) by a linear functional. Equivalently, the regular differential survives in [field cohomology](01a-generic-fiber.md#1a3-moving-points-on-a-curve). A rational parameter curve cannot supply a nonzero trace form.

### Detecting the trace by a tangent motion

For a quadratic presentation \(H=q(Y_0,\ldots,Y_r)\), the trace in the examples below is a determinant. Let \(S\) be the polynomial ring over \(L\), let \(\lambda=dq|_Y:S^{r+1}\to S\), and use contraction by \(\lambda\) as Koszul differential. The vectors \(u_i=v_iY\) satisfy \(\lambda(u_i)=v_iH\), whereas a tangent motion \(z=\delta Y\) at fixed \(H\) satisfies \(\lambda(z)=0\).

**Determinant criterion.** If \(v_1H,\ldots,v_rH\) is a regular sequence, then
\[
\det(u_1,\ldots,u_r,z)\equiv0\bmod(v_1H,\ldots,v_rH)
\quad\Longleftrightarrow\quad
z\in\operatorname{im}\left(\iota_\lambda:\bigwedge^2 S^{r+1}\to S^{r+1}\right).
\]
In coordinates the right side says \(z=C\lambda^{\mathsf T}\) for a skew matrix \(C\).

*Proof.* Modulo the first \(i-1\) elements, wedge on the left by \(u_i\) and reduce modulo the next element. This operation takes cycles to cycles and boundaries to boundaries since
\[
\iota_\lambda(u_i\wedge w)=(v_iH)w-u_i\wedge\iota_\lambda w .
\]
It is injective on homology. In the long exact sequence for multiplication by the nonzerodivisor \(v_iH\) the connecting map takes this new class back to \([w]\), by the same identity. After \(r\) steps the result is in top exterior degree, with no incoming boundaries. Its coefficient is the determinant up to sign. ∎

**Several motions.** With \(r+b\) entries and \(b\) vertical motions \(z_j\), start instead with the cycle \(z_1\wedge\cdots\wedge z_b\). The same injections show that the full determinant survives precisely when the product \([z_1]\cdots[z_b]\) in degree \(b\) of Koszul homology is nonzero. Testing the individual motions in degree one alone would miss this condition.

**Corollary (rank of the motion).** Under the regular sequence hypothesis, suppose that \((v_1H,\ldots,v_rH)\) has radical the ideal of the origin and that the determinant agrees with the trace in this quotient for every parameter derivation. For a smooth projective parameter variety \(B\) the dimension over \(L\) of the space of its infinitesimal motions modulo Koszul boundaries is at most \(h^0(B,\Omega^1_{B/K})\). Indeed the criterion identifies that dimension with the rank of \(\delta\mapsto\theta_D(\delta)\), and the scalar components of \(\theta_D\) are regular one-forms. Thus a variety with no regular one-forms can supply only Koszul motions in this situation.

### Scalar-square matrix factorizations and mod-8 two-prime propagation

Applying the trace form to the moving quadratic presentation \(f=-a^2+b\cdot c+h\cdot k\) yields a purely algebraic proof of twisted-divergence exactness over any characteristic-zero field \(k\), with no Hodge theory, smoothness, or squarefreeness assumptions on the target octic \(H\).

**Theorem (Double-octic twisted divergence).** Over any characteristic-zero field \(k\), for every nonzero \(\beta\)-even octic \(H\in k[x_0,x_1,x_2,x_3]_8^+\), every integer \(q\ge1\), and every \(\beta\)-odd form \(A\in k[x_0,x_1,x_2,x_3]_{8q}^-\), there exists a rational vector field \(w\in k(x_0,x_1,x_2,x_3)^4\) with components homogeneous of degree one satisfying

\[
\mathcal D_{H,1/2}(w)=\sum_{i=0}^3\left(\partial_i w_i-\frac{\partial_i H}{2\cdot H}\cdot w_i\right)=-\frac{A}{H^q}.
\]

*Proof.* We describe the three steps.

1. **Moving Clifford factorization.** Take \(K=\mathbb Q(t_e:e\in E)\) and \(f=\tfrac18\sum_i x_i^8+\sum_{e\in E}t_e x^e\) with the 85 even octic monomials. In the preceding presentation \(f=-a^2+bc+hk\), the dimensions of the five spaces of entries are \(16,19,19,6,44\). The differential has rank 85 at
   \[
   (a,b,c,h,k)=(y^3v,u^4,y^4+v^4,x^2,u^2v^4+y^2uv^3+xyu^3v).
   \]
   One can check the rank by taking the coefficient columns of \((-2a,c,b,k,h)_i\) times the monomials of the \(i\)-th space. Thus the general fiber has dimension 19. The Koszul motions have dimension at most 18. Indeed the skew entry \(ij\) has degree \(d_i+d_j-8\) and parity the sum of the two parities, where \(d_i\) are the five degrees. The nonempty entries for \((a,k),(b,c),(b,k),(c,k),(h,k)\) have dimensions \(4,1,6,6,1\). One can project any skew expression to these degrees and parities.

   Take a tangent outside this subspace at a general point of the fiber, and cut by 18 hyperplanes leaving this tangent line. Equivalently, work at a closed point over \(\overline K\) in the open of smooth presentations with \(h,b\) coprime and maximal Koszul rank. The hyperplanes and point need only a finite coefficient extension. On the resulting integral curve the generic tangent is still outside the Koszul motions by the rank condition. Let \(L/K\) be its function field and \(\partial\) a nonzero \(K\)-derivation. The partials of \(f\) form a regular sequence since the generic octic is smooth. The determinant criterion applies with \(I=J_f=(\partial_i f)_i\). Encoding \(Y\) as the Clifford matrix
   \[
   B(Y)=\begin{pmatrix}
   a&0&b&h\\
   0&a&-k&c\\
   -c&h&-a&0\\
   -k&-b&0&-a
   \end{pmatrix}
   \]
   gives \(B(Y)^2=-f\cdot I_4\) and \(R_0=\operatorname{tr}(B_{x_0}\cdot B_{x_1}\cdot B_{x_2}\cdot B_{x_3}\cdot\partial B)=\det(\partial_0 Y,\ldots,\partial_3 Y,\partial Y)\notin J_f\cdot L[x]\).

2. **Separation and homotopy seed relation.** Use the ordinary trace with \(D=B\), \(H=-f\) and \(I=J_f\). Thus \(R_0\bmod J_f=\theta_B(\partial)\), and non-exactness gives a \(K\)-linear functional \(\ell:L\to K\) killing \(\partial L\) with \(P_0=\ell(R_0)\notin J_f\). The coprime forms \(h,b\) generate the unit ideal in \(L\otimes_K K(\mathbf x)\). Otherwise a common zero there would have transcendence degree four over \(K\) and at most two over \(L\), whereas \(\operatorname{trdeg}_K L=1\). Take \(U_0 h+V_0 b=1\) there and deform \(Y\) along the \(f\)-preserving polynomial path
   \[
   Y_s=\bigl(s\cdot a,\ b,\ c+(s^2-1)\cdot a^2\cdot V_0,\ h,\ k+(s^2-1)\cdot a^2\cdot U_0\bigr)^{\mathsf T}.
   \]
   Set \((D_0,\ldots,D_4)=(\partial_0,\ldots,\partial_3,\partial)\) and \(R(s)=\det(D_0 Y_s,\ldots,D_4 Y_s)\). Writing \(C_j(s)\) for this determinant with column \(j\) replaced by \(\partial_s Y_s\) gives \(\partial_s R(s)=\sum_{j=0}^4 D_j C_j(s)\) and \(\sum_{j=0}^3 C_j(s)\cdot\partial_j f=0\). The determinant vanishes at \(s=0\) and equals \(R_0\) of step 1 at \(s=1\). Integrating in \(s\) from zero to one and applying \(\ell\otimes 1\) kills the \(\partial\)-term and produces a rational tangent field \(T_0\) with \(\operatorname{div}T_0=P_0\) and \(T_0(f)=0\), hence \(\mathcal D_{f,1/2}(T_0/f^2)=P_0/f^2\). Since \(P_0\notin J_f\), the corresponding pole-two vector in \(W_{\mathrm{rat}}\) is nonzero.

3. **Mod-\(8\) two-prime propagation and singular specialization.** Applying §3B.12 at twist \(\alpha=1/2\) over the \(144\)-element frame \(I_1\sqcup I_2\) (degrees \(8\) and \(16\), \(72\) monomials each), primes \(p\equiv1\pmod8\) give forward shifts \(a\mapsto a+e\) from \(V_1\to V_2\) and primes \(p\equiv7\pmod8\) give reverse shifts \(a\mapsto a-e\) from \(V_2\to V_1\). The matching lemma gives a connected graph. Thus the kernel \(W_{\mathrm{rat}}\) is either \(0\) or \(K^{144}\); step 2 excludes \(0\), proving exactness generically for every pole order \(q\ge1\). For clarity, the frame covers all the pole indices in this statement. At degree \(8j\) a monomial outside the reduced box is divisible by a Fermat partial, and reduction lowers \(j\). The scalar \(1/8\) in the Fermat equation only rescales the nonzero entries in the reduction formula. The same decomposition into reduced monomials and multiples of partials holds generically in each degree by a nonvanishing minor at Fermat, taking the odd projection. There are no odd reduced terms in degrees zero or \(24\) and none in higher multiples of eight. Independence of the two blocks at Fermat follows by the coordinate reduction in §3B.12, which gives a left inverse on symbols because reductions in different variables commute. These arguments work at all sufficiently large primes for the finitely many frame and connection relations.

   The [singular specialization theorem of Chapter 1B](01-certificates.md#twisted-divergence-and-singular-specialization) then descends the primitive to every nonzero even octic \(H\), including reducible or singular targets. To ensure degree one take the coefficient of \(t^1\) in the Laurent expansion of \(w(t\mathbf x)\) at zero. Its twisted divergence is the degree-zero part of the source, which is the entire source. ∎

### Proof of the dihedral sector theorem

Fix either sign \(\sigma\) and its [pencil](#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback). The holomorphic line is \(\tau\)-odd. Thus the residues for \(q=1,2\) span \(F^2\) of the primitive sector, and the rest follows by complex conjugation. Average the numerator \(A\) to impose signs \((-\sigma,1,-1)\).

**Angular reduction.** At \(q=1\) the only weights are \(0,\pm4\). At \(q=2\) the only weights outside \([-8,8]\) are \(\pm12\). The weight-twelve part is binary in \(x_+,y_+\). On the line with just these coordinates nonzero the only possibly nonzero partials of \(F\) are \(F_{x_-},F_{y_-}\). Their restrictions are coprime quintics by smoothness, so their quotient ring has socle degree eight. Subtract a combination of the two partials with binary coefficients of degree seven to kill weight twelve, and do the same at the opposite line. Average the resulting field \(B\) in the numerator character. This preserves the cancellations, since the group preserves absolute weight. By the pole-lowering identity we may replace \(A\) by
\[
A-B(F)+\tfrac12 F\cdot\operatorname{div}B.
\]
The divergence has degree six and is fixed by \(r\), hence has absolute weight at most four. The replacement thus has only the pieces \(A_0,A_{\pm4},A_{\pm8}\).

**Normal derivatives.** Use \(s=F\) as normal coordinate, keeping \(\lambda,p\) fixed. Every weight-zero function is constant under \(\partial_s\), since the weight-zero field is algebraic over \(\mathbb C(\lambda,p)\). Put \(y=s-F_0\) and \(\nu=U\cdot V\). Then
\[
U+V=y,\qquad \Delta^2=y^2-4\nu,\qquad
\frac12\partial_s^2\left(\frac{1}{\Delta},\frac{U}{\Delta},\frac{U^2}{\Delta}\right)
=\frac{1}{\Delta^5}\left(y^2+2\nu,\,3\nu\cdot y,\,6\nu^2\right).
\]
The last two entries are unchanged with \(V\) in place of \(U\), since the differences before differentiation are \(1,y\). The ratios \(A_{4i}/U^i\) and \(A_{-4i}/V^i\) have weight zero. Differentiating gives
\[
\left.\frac1{q!}\partial_s^q\left(\frac A{m\cdot\Delta}\right)\right|_{s=0}
=\frac{G_q}{Z\cdot H_\lambda^q},
\]
where
\[
\begin{aligned}
G_1&=m^2\cdot\bigl(F_0\cdot A_0-2(A_4\cdot V+A_{-4}\cdot U)\bigr),\\
G_2&=m^4\cdot\bigl((F_0^2+2\nu)\cdot A_0-3F_0\cdot(A_4\cdot V+A_{-4}\cdot U)\\
 &\hspace{5em}{}+6(A_8\cdot V^2+A_{-8}\cdot U^2)\bigr).
\end{aligned}
\]
The apparent denominators \(U,V\) disappear. Each \(G_q\) is a weight-zero polynomial of degree \(16q\) with the signs of \(A\). For \(\sigma=-1\) it is fixed by \(g\). For \(\sigma=1\) it is negated by both \(g,\tau\) and \(D=8q\) is even. Thus in the corresponding chart \(G_q\) is a \(\beta\)-odd form of degree \(8q\) in \(p\).

**Computing the mixed term.** For \(q=1\) one can form the numerator over the field of definition of an angular derivation without splitting its eigenspaces. Scale the angular Euler field to \(\omega\) with eigenvalues \(0,\pm\lambda_*\) on weights \(0,\pm4\). Then
\[
 F_0=F-\frac{\omega^2 F}{\lambda_*^2},\qquad
 \frac{G_1}{m^2}=F_0\cdot A+
 \frac{\omega F\cdot\omega A-F\cdot\omega^2 A}{\lambda_*^2}.
\]
Indeed \(\omega^2 A=\lambda_*^2\cdot(A_4+A_{-4})\), and the equal-sign products cancel. The term containing \(F\) vanishes on the hypersurface but makes the polynomial representative weight zero before restriction. The identity only needs \(\lambda_*^2\).

**Integration.** Work on the finite cover of the projective chart given by \(p_0=1\). The Jacobian calculation and the [generic residue formula](01-certificates.md#restriction-to-the-generic-point) give, up to a nonzero constant, the representative
\[
 d\lambda\wedge\left.\frac{G_q}{Z\cdot H_\lambda^q}\cdot\iota_{E_p}(dp_0\wedge\cdots\wedge dp_3)\right|_{p_0=1},
 \qquad E_p=\sum_i p_i\cdot\partial_{p_i}.
\]
Indeed the ambient volume in these coordinates has coefficient proportional to \(1/Z\). Contracting with the Euler field and setting \(p_0=1\) leaves the factor \(2p_0=2\), and the pole of order \(q+1\) takes the \(q\)-th normal derivative divided by \(q!\).

By double-octic twisted divergence there is a degree-one field \(W\) with \(\mathcal D_{H_\lambda,1/2}(W)=-G_q/H_\lambda^q\). The relative three-form \(\iota_W(dp_0\wedge\cdots\wedge dp_3)/Z\) has weight zero and differential \(-G_q\cdot dp_0\wedge\cdots\wedge dp_3/(Z\cdot H_\lambda^q)\). Contract with \(E_p\), lifted by \(E_p Z=4Z\), and use Cartan's formula. This gives a relative primitive on \(p_0=1\). Wedging with \(d\lambda\) gives exactness on the total space by [§1A.1](01a-generic-fiber.md#integration-in-two-steps). Normalized trace removes the chart cover.

**Dimensions.** The linear group has the 64 elements \(\pm g^i j^a\tau^b\) for \(0\le i<8\), \(0\le a,b<2\). Let \(M\) be their action on linear forms and let \(\chi\) be the numerator character with values \(-\sigma,1,-1\) on \(g,j,\tau\). For a direct count, average
\[
\chi(M)\frac{\det(1-t^5 M^{-1})}{\det(1-t M)}
\]
over the group. This is the equivariant Koszul series of the partials, which transform by the dual action. The factors \(D(t)=\det(1-t M)\) are the same for \(M\) and \(M^{-1}\). The table groups \(D(t)\) with \(D(-t)\) since only even degrees are needed. Its last column is for \(\sigma=-1\). For \(\sigma=1\) the character is \(\det M\), the leading coefficient of \(D(t)\), so multiply the count by that coefficient. For each permutation cycle of length \(l\) and product of multipliers \(c\), include \(1-c\cdot t^l\) in \(D\).

| \(D(t)\) up to \(t\mapsto-t\) | Count | Sum of \(\chi\) |
| --- | ---: | ---: |
| \((1-t)^6\) | 2 | 2 |
| \((1-t)^4(1+t)^2\) | 10 | 10 |
| \((1-t)^2(1+t^2)^2\) | 4 | 4 |
| \((1-t^2)^3\) | 20 | \(-4\) |
| \((1-t^2)(1+t^4)\) | 8 | 8 |
| \((1-t^2)(1+t^2)^2\) | 4 | \(-4\) |
| \((1+t^2)(1+t^4)\) | 8 | \(-8\) |
| \((1+t^2)^3\) | 8 | \(-8\) |

In degrees \(6,12,18\) the sums before division by 64 are \(1152,3840,1152\) for \(\sigma=-1\) and \(832,3840,832\) for \(\sigma=1\). For the invariant equation omit the numerator determinant and character, giving \(1344\) in degree six before division. The system contains the smooth member
\[
a^6+b^6+x_+^5\cdot x_-+x_-^5\cdot x_+-y_+^5\cdot y_--y_-^5\cdot y_+,
\]
a sum in disjoint blocks with squarefree binary summands. This proves the theorem. ∎

### Six-factor Koszul matrix factorizations and cubic-cover projection

In five spatial variables use the graded trace for the Koszul pair \((P,Q)\) with \(P\cdot Q=Q\cdot P=f\cdot I_4\) on \(\Lambda^{\mathrm{even}/\mathrm{odd}}(\mathbb Z^3)\) for the split quadratic form \(q(Y)=y_0\cdot y_1+y_2\cdot y_3+y_4\cdot y_5\). Its four-factor supertrace vanishes identically, and its six-factor supertrace invariant satisfies
\[
\operatorname{str}_6(D Y):=\operatorname{tr}\bigl(Q(D_0 Y)\cdots P(D_5 Y)\bigr)-\operatorname{tr}\bigl(P(D_0 Y)\cdots Q(D_5 Y)\bigr)=\det(D Y).
\]
With five spatial columns and a parameter column \(\delta Y\), this is \(\theta_D(\delta)\) modulo \(I\). Whenever the determinant survives modulo \(I\), the curve corollary gives a functional \(m:L\to K\) killing \(\delta L\) such that \(m(\det J(Y))\notin I\).

On the five-variable cyclic cubic cover \(f=u^3+H(x_0,x_1,y_0,y_1)\) of §3B.1, the norm-contact presentation \(H=Q_1^3+Q_2 g_2+A^2-B^2\) puts \(f=q(Y_6)\) directly with \(Y_6=(u+Q_1,\ u^2-uQ_1+Q_1^2,\ Q_2,\ g_2,\ A+B,\ A-B)\). Its \(6\times6\) Jacobian determinant \(R=\det J(Y_6)\) has \(u\)-degree at most \(1\) and satisfies \(R|_{u=0}=-3\det J(Z_5)\) for \(Z_5=(Q_1^2,Q_2,g_2,A,B)\), so Koszul detection modulo \(J_H\) and the trace form modulo \(J_H+(u)\) produce \(P_0=m(R)|_{u=0}\notin J_H\). Running the six-variable constant-\((u^3+H)\) polynomial homotopy yields a tangent current \((T_0,\ldots,T_3,T_u)\in K(x)[u]^5\) with \(\sum_i\partial_i T_i+\partial_u T_u=m(R)\) and \(\sum_i (\partial_i H)T_i+3u^2T_u=0\), and the exact finite rational \(u\)-projection

\[
w_i:=2\sum_{m\ge0} f_m\,[u^{3m}]T_i\,H^{m-1},
\qquad
f_0=\frac{5}{9},
\quad
f_{m+1}=\frac{3m+1}{5-3m}f_m,
\]

cancels every \([u^{3j+1}]T_u\) coefficient identically and delivers the four-variable twisted-divergence relation \(\sum_i\partial_i w_i-\frac{5}{3H}\sum_i(\partial_i H)w_i=\frac{10}{9}P_0 H^{-1}\) with \(P_0\notin J_H\). Thus the divergence gives a relation in the frame with \((\alpha,s)=(5/3,1)\) at pole index two. Nonmembership in \(J_H\) detects its nonzero coordinate in the reduced frame. The connected graph in the cubic-cover example of §3B.12 propagates this relation, and singular specialization and the [suspension formula](02-explicit-constructions.md#suspending-a-weighted-core-primitive) take the resulting core primitives back to the sextic.

## 3B.14 Moving presentations over higher-dimensional bases

A presentation by \(k\) pairs has \(2k\) rows. With \(n\) spatial variables it takes \(r=2k-n\) independent parameter motions to fill a determinant. For \(r=1\) the detecting differential is a one-form on a curve. For \(r=2\) it is a two-form on a surface, and the projection must kill **both** parameter derivatives.

### The moving presentation criterion

Let \(H\in K[z_1,\ldots,z_n]\) have gradient ideal \(I\) with radical the origin, in characteristic zero. Suppose
\[
 H=\sum_{i=1}^k P_i\cdot Q_i,\qquad
 Y=(P_1,Q_1,\ldots,P_k,Q_k)^{\mathsf T}
\]
over a finitely generated field \(L/K\) of transcendence degree \(r=2k-n>0\). Choose separating coordinates \(t_1,\ldots,t_r\) on \(L/K\) and let \(\delta_j\) be their dual derivations. With columns indexed by \(\mathcal D=(\partial_1,\ldots,\partial_n,\delta_1,\ldots,\delta_r)\), put
\[
 J=\det(\mathcal D_1Y,\ldots,\mathcal D_{2k}Y).
\]

**Criterion.** Suppose \(J\notin I\cdot L[z]\) and the common zeros of \(P_1,\ldots,P_{k-1}\) over \(L\) have codimension greater than \(r\), allowing the empty set. Then there is a \(K\)-linear functional \(\mu:L\to K\) such that \(G=\mu(J)\notin I\), applying \(\mu\) coefficientwise, and a rational field \(T\) over \(K(z)\) satisfying
\[
 \operatorname{div}T=G,\qquad T(H)=0.
\]
One may permute the pairs and exchange their entries. One can test a specified character component of \(J\) and project \(G\) to it if a finite group preserves \(H\) and its character projector is defined over \(K\). Choose the separating functional on that component and transport the field by the same linear changes of variables. In particular, \(\operatorname{div}(T/H^m)=G/H^m\) for every integer \(m\).

*Proof.* **Separation.** On the exterior algebra on \(k\) generators let \(D\) be the sum of the \(P_i\) times exterior multiplication and the \(Q_i\) times contraction. Then \(D^2=H\cdot\mathrm{id}\). The supertrace of the \(2k\) differentiated factors is \(\pm J\). Indeed a word missing either operator for some index has zero supertrace, by cancellation between the two occupations of that index or by vanishing diagonal. To contribute, each operator must occur once. Interchanging two adjacent operators changes the sign, since their anticommutator is scalar and a shorter word has zero supertrace. In paired order the product projects to a single basis line.

On a smooth projective model of \(L/K\), available by resolution in characteristic zero, the regularity theorem of [§3B.13](#moving-matrix-factorizations) therefore makes
\[
 (J\bmod I)\cdot dt_1\wedge\cdots\wedge dt_r
\]
a regular top form with values in \(K[z]/I\). Choose a nonzero scalar component. It cannot become exact in the function field. Indeed one may descend the model, the form and a putative primitive to a finitely generated field over \(\mathbb Q\), embed in \(\mathbb C\) and choose a component where the form is nonzero. Its class has type \((r,0)\), whereas the kernel of [restriction to the generic point](01a-generic-fiber.md#restriction-to-the-generic-point) is supported on divisors, hence has both Hodge indices positive by the [Gysin description](03-geometric-support.md#31-divisor-support-and-its-source). Exactness of a rational top form in the \(t_j\) coordinates means exactly that its coefficient belongs to \(\sum_j\delta_j L\). A linear functional on the quotient separating our component gives \(\mu\).

**Descent of a primitive.** The first \(k-1\) entries \(P_i\) generate the unit ideal after inverting the nonzero polynomials of \(K[z]\). Otherwise a prime containing them and disjoint from these polynomials would have quotient field of transcendence degree at least \(n\) over \(K\) and at most \(n-r-1\) over \(L\). Choose \(\sum_{i<k}u_i\cdot P_i=1\) in this localization. Introduce a polynomial path \(Y_s\) by
\[
 P_k\longmapsto s\cdot P_k,\qquad
 Q_i\longmapsto Q_i+(1-s)\cdot u_i\cdot P_k\cdot Q_k\quad(i<k).
\]
It fixes the equation. Its determinant \(J_s\) runs from zero to \(J\). Let \(C_j\) denote that determinant with column \(j\) replaced by \(\partial_sY_s\). Then
\[
 \partial_sJ_s=\sum_j\mathcal D_j C_j,\qquad
 \sum_{i=1}^n C_i\cdot\partial_iH=0 .
\]
The first identity follows by cancellation of mixed derivatives in pairs. For the second, multiply the cofactor identity \(\sum_j C_j\cdot\mathcal D_jY_s=J_s\cdot\partial_sY_s\) by the differential of the split quadratic form. Integrate the polynomial coefficients from zero to one and apply \(\mu\otimes1\) on \(L\otimes_K K(z)\). This kills every vertical derivative and commutes with every spatial one, giving the assertions. ∎

### Testing one point

Suppose the presentations are parametrized by an affine space mapping to the parameters of \(H\). At a point where the differential is onto, take transverse directions mapping to a basis and \(r\) directions in its kernel. Restrict to their affine span. The output parameters together with the last \(r\) input coordinates have invertible Jacobian, so are algebraically independent. The resulting input field has transcendence degree \(r\) over the output field. The vertical derivations commute and specialize to the chosen motions by inversion of this Jacobian. This works also with redundant coefficient slots as long as the output parameters themselves are independent.

For a weighted homogeneous family at a nonzero diagonal sample, [the basis of §3B.12](#two-prime-p-curvature-simplicity) tests survival in the gradient quotient without specializing a hypothetical ideal membership with unknown denominators. A nonzero reduced coefficient of the determinant suffices. Both the differential and the coefficient can be tested at a single prime where the diagonal partials have nonzero leading coefficients. In particular the diagonal sample used for detection can differ from the diagonal point used for propagation.

### A Cartier test in several parameters

There is also an elementary arithmetic way to separate a determinant from **all** rational parameter derivatives. Let the \(n\) spatial variables be \(X\), the \(r\) vertical coordinates be \(t\), and \(n+r=2k\). Work with \(k\) pairs of forms of complementary degrees adding to \(d\) in each pair. Suppose raw affine coordinates \(s\) over \(\mathbb Q\) map polynomially to coordinates \((b,t)\), where \(b\) are independent base parameters. Assume the map is integral at an odd prime \(p\), with Jacobian invertible at \(s=0\) modulo \(p\). The presentation entries are integral and regular there, and the equation is polynomial in \(b\) over \(\mathbb Z_{(p)}\). Write \(L=\mathbb Q(s)\), \(K=\mathbb Q(b)\), \(\delta_j=\partial_{t_j}\) over \(K\), and \(\mathcal J\) for the full determinant in the spatial and vertical directions.

Suppose \(p\equiv1\bmod d\), \(p\ge k\), and at the marked point modulo \(p\) the equation is \(\sum_i c_i\cdot X_i^d\) with every \(c_i\ne0\). For \(0\le m_i\le d-2\), \(|m|=kd-n\), let \(\rho\) be a \(K\)-linear functional in this degree, integral and regular at the marked base point modulo \(p\), annihilating the gradient ideal and specializing to extraction of \(X^m\). If the marked coefficient of \(\mathcal J\) is nonzero modulo \(p\), then
\[
\beta=\rho(\mathcal J)\notin\sum_j\delta_j L .
\]

*Proof.* Translate \(t\) by independent increments with \(b\) fixed. The inverse Jacobian solves for the translated raw coordinates recursively in the increments over both
\[
R=\mathbb Z_{(p)}[s]_{(p,s)},\qquad R'=\mathbb Z_{(p)}[s]_{(p)} .
\]
Indeed the linear equation at each positive degree has the same Jacobian, and a unit denominator remains invertible as a series. Thus every divided Taylor operator preserves both rings. Evaluate the translation on \(R\) at the marked point modulo \(p\), writing \(t\) again for the increments. This gives series over \(\mathbb F_p\) on which the \(\delta_j\) become ordinary partials. The equation stays diagonal and \(\beta\) becomes \(\alpha=[X^m]\mathcal J\).

In this series calculation put \(A=m+\mathbf1\), \(h=(p-1)/d\), \(G_i=c_i\cdot X_i^d\), \(E_j=P_j\cdot Q_j\), and \(f=\sum_iG_i=\sum_j E_j\). Let \(T\) be the product of the \((p-1)\)-st partial derivatives in all \(2k\) directions and \(T_t\) the vertical product. Then
\[
I(P)=[X^{pm}]T(P)=(-1)^n\cdot T_t[X^{pA-\mathbf1}]P .
\]
It kills divergences and all multiples of \(G_i^{hA_i+1}\), in particular of \(G_i^{p-1}\). Moreover,
\[
 T\left(\mathcal J\cdot\prod_j E_j^{p-1}\right)=\mathcal J^p .
\]
Indeed, writing \(z=(X,t)\), modulo exact forms the row \(y^{p-1}\,dy\) equals \(\sum_i(\partial_i y)^p\cdot z_i^{p-1}\,dz_i\). The left side is additive modulo exact forms by differentiating the integral polynomial \(((u+v)^p-u^p-v^p)/p\), and the product rule gives the formula on monomials. The computation extends degree by degree to series. Wedge the \(2k\) closed rows, so exact errors give divergences. The \(2k\) factors of \((p-1)!=-1\) cancel.

Form \(C(Z)=((\sum_i Z_i)^p-\sum_i Z_i^p)/p\) over the integers before reduction, and set \(W=C(G)-C(E)\). Multiply the cofactor row of \(P_j\) by \(P_j\) to obtain a vector field \(\Delta_j\). The cofactor identity and differentiation of \(C\) give
\[
\begin{aligned}
\operatorname{div}\Delta_j&=\mathcal J,\qquad
\Delta_j E_i=\delta_{ij}\cdot\mathcal J\cdot E_i,\\
\Delta_j W&=\mathcal J\cdot E_j^p-\sum_i G_i^{p-1}\cdot\Delta_j G_i .
\end{aligned}
\]
Applying \(I\) to the divergence of \(W^a\cdot E^v\cdot\Delta_j\) shows that \(I(\mathcal J\cdot W^a\cdot E^v)=0\) whenever \(v_j+1\ne0\bmod p\). Induct on \(a\), since the correction decreases \(a\) by one and increases \(v_j\) by \(p\).

Now evaluate \(I(\mathcal J\cdot C(G)^{k-1}\cdot f^{p-k})\) in two ways. The degree in the \(G_i\) is \(k(p-1)=|hA|\), so truncation leaves only \(G^{hA}\). Replacing \(C(G)\) by \(C(E)+W\), any term using \(W\) has total \(E\)-degree below \(k(p-1)\), hence some \(v_j<p-1\). Only \(\prod_j E_j^{p-1}\) survives. The two coefficients for the corresponding exponent vectors \(v\) are
\[
\frac{(k(p-1))!}{p^{k-1}\cdot\prod_i v_i!} .
\]
Indeed the discarded pure \(p\)-th powers overshoot a coordinate, and the factorial in the numerator has valuation \(k-1\). Both coefficients are units. Since \(d\cdot hA+m=pA-\mathbf1\), the comparison yields \(T_t\alpha=\lambda\cdot\alpha^p\) for a nonzero constant \(\lambda\).

Thus the coefficient with every exponent \(p^j-1\) in \(\alpha\) is nonzero for all \(j\ge0\), by induction from the constant term. If \(\beta=\sum_i\delta_i g_i\), choose \(j\) with \(p^{j-1}\cdot g_i\in R'\) for all \(i\). The divided Taylor coefficient with every index \(p^j-1\) then belongs to \(pR'\), since the differentiated direction supplies a factor \(p^j\). It belongs to \(R\) as well, and \(R\cap pR'=pR\). This contradicts the nonzero coefficient. The larger ring allows arbitrary poles of the putative primitives at the marked point. ∎

For weights \(w_i\) and complementary weighted degrees summing to \(D\), take \(d_i=D/w_i\), \(0\le m_i\le d_i-2\) and \(\sum_i w_i\cdot(m_i+1)=kD\). At \(p\equiv1\pmod D\) use \(G_i=c_i\cdot X_i^{d_i}\) and \(h_i=(p-1)/d_i\). The truncation selects exponents \(h_i\cdot A_i\), still summing to \(k(p-1)\). All other steps are unchanged.

### A Pfaffian family of curves

The trace of a moving matrix factorization can also detect a specific family of curves. The construction will be used for the [paired exchanges in §3D.8](03d-hodge-loci.md#the-divisor-swept-out-by-pfaffian-curves). Let \(X=(F=0)\subset\mathbb P^5\) be a smooth complex sextic. Over the function field of a smooth projective surface \(\bar B\) suppose that
\[
 F=f+q\cdot Q,\qquad f=\operatorname{Pf}M,
\]
where \(M\) is an alternating six by six matrix of quadrics, \(q\) a quadric and \(Q\) a quartic. On a smooth affine open \(B\subset\bar B\) where the coefficients are regular, expand \(f=b^{\mathsf T}\cdot u\) in the last column \(u\) above the diagonal. The five entries of \(b\) are the signed maximal Pfaffians of the complementary block. Consider
\[
 Z=V(b_1,\ldots,b_5,q)\subset X\times B.
\]

Let \(P\) be the polynomial Pfaffian adjugate, so \(M\cdot P=P\cdot M=f\cdot\mathrm{id}\). Use all six affine coordinates \(x_i\) and two local parameters \(t_1,t_2\) on \(B\) in the differential
\[
 \Theta=\operatorname{Tr}\bigl((dM\wedge dP)^3\bigr)\wedge dq\wedge dQ
 =U\cdot dx_1\wedge\cdots\wedge dx_6\wedge dt_1\wedge dt_2 .
\]
The coefficient \(U\) has spatial degree eighteen. Write \(J_F\) for the gradient ideal of \(F\).

**Pfaffian criterion.** Suppose \(U\) survives modulo the gradient ideal of \(F\) and \(Z\) has codimension at least three in \(X\times B\). Then the closure of some codimension-three component of \(Z\) gives a correspondence from \(\bar B\) to \(X\) with nonzero map
\[
 H^{2,0}(\bar B)\longrightarrow H^{3,1}(X).
\]
One can test after applying a rational character projector for a finite group of linear symmetries of \(F\), including the volume character in the action on residues. The conclusion then holds after the same projection on the correspondence.

More precisely, let \(W\subset H^4(X)\) be the sum of the images of \(H^2(\bar B)\) under the closures of all codimension-three components, with the chosen projection. Then \(W^{1,3}\) contains every value of the projected \(U\bmod J_F\) in the Griffiths identification, and all its derivatives in local coordinates on \(B\).

*Proof.* **The trace.** The identities
\[
 d\Theta=0,\qquad dF\wedge\Theta=0
\]
hold already in the independent entries of \(M,q,Q\). The first follows from the formula. For the second put \(A=dM\cdot M^{-1}\) where \(f\ne0\). Then \(dM\wedge dP=A\wedge df-f\cdot A^2\), with exterior products understood. The term without \(df\) in the trace vanishes by graded cyclicity, since \(\operatorname{Tr}(A^6)=0\). The identity extends polynomially.

With \(E\) the spatial Euler field, \(\iota_E(\Theta/F^4)\) is horizontal and closed by the two identities and Cartan’s formula, since the weight of \(\Theta\) is \(24\). It defines a seven-form on \((\mathbb P^5\setminus X)\times B\). Take its cohomological residue in \(H^6(X\times B)\). In the Künneth summand \(H^4(X)_{\rm prim}\otimes H^2(B)\) its projection to type \((1,3)\) on \(X\) is represented, under the Griffiths identification, by
\[
 (U\bmod J_F)\cdot dt_1\wedge dt_2 .
\]
Indeed one expands \(U\) in spatial monomials and takes residue in the first factor. The degree-eighteen quotient records precisely the pole-four graded piece.

This two-form extends regularly to \(\bar B\). To see this, take the odd matrices
\[
 D_1=\begin{pmatrix}0&M\\P&0\end{pmatrix},\qquad
 D_2=\begin{pmatrix}0&q\\Q&0\end{pmatrix},\qquad
 D=D_1\otimes 1+\epsilon_1\otimes D_2
\]
where \(\epsilon_1\) is the first grading involution. Then \(D^2=F\cdot\mathrm{id}\) and \(\operatorname{str}((dD)^8)=112\cdot\Theta\). The two differentiated summands commute by the grading and exterior signs. Only two factors from the second summand contribute, giving \(\binom82\) choices and a factor of two from each supertrace. The [regularity theorem](#moving-matrix-factorizations) applies to each ordering of the spatial factors interleaved with the two alternating parameter derivatives. Its cyclicity proof works in any order, and a free summand still has zero parameter derivative. A nonzero regular two-form survives on \(B\), since the kernel of restriction in degree two is spanned by boundary divisor classes of type \((1,1)\).

**The support.** On \(Y=(\mathbb P^5\times B)\setminus Z\) pass to the affine bundle of solutions
\[
 b^{\mathsf T}\cdot g+q\cdot h=1,\qquad
 (g,h)\in\mathcal O(-4)^{\oplus5}\oplus\mathcal O(-2).
\]
Its pullback induces a cohomology isomorphism, also over \(X\). Move \(u,Q\) linearly to \(F\cdot g,F\cdot h\), keeping the complementary block and \(q\) fixed. This preserves \(F\). Use the total differential, including the path parameter, and extend \(E\) by the displayed weights. The same closed horizontal form exists throughout the path off \(F=0\), so the two endpoints give the same class there.

At the second endpoint first substitute \(u=t\cdot g,\ Q=t\cdot h\) with \(t\) an independent coordinate of weight six on the cone. The potential becomes \(t\). Under constant rescaling of the last row and column and of \(Q\) by a common scalar, \(\Theta\) scales by its fourth power. Indeed for the diagonal matrix \(L\) scaling the last coordinate, the adjugate transforms as \(\det(L)\cdot L^{-1}\cdot P\cdot L^{-1}\). Hence
\[
 \Theta=t^4\cdot C+t^3\cdot dt\wedge\beta
\]
with \(C,\beta\) independent of \(t,dt\). The two identities give \(C=0\) and \(d\beta=0\). Now substitute \(t=F\). The contracted form becomes
\[
 6\beta-\frac{dF}{F}\wedge\iota_E\beta .
\]
In a local trivialization its residue is \(-\iota_E\beta\). This is a closed horizontal form of weight zero on the whole affine bundle over \(Y\). Thus on \((X\times B)\setminus Z\) the original residue is the restriction of a class in \(H^6(Y)\).

Since \(Z\) has ambient codimension at least four, this class extends to \(\mathbb P^5\times B\). Subtract its restriction to \(X\times B\), which has zero primitive component in degree four on \(X\). What remains comes from \(H^6_Z(X\times B)\), spanned by the codimension-three component classes by duality with top Borel–Moore homology. Close the components in \(X\times\bar B\). By Poincaré duality on \(\bar B\), their projected degree-\((4,2)\) Künneth tensors lie in \(W\otimes H^2(\bar B)\). Projecting the first factor further to type \((1,3)\) leaves type \((2,0)\) in the second. Restriction is injective on this second factor, so the regular two-form already lies in
\[
 W^{1,3}\otimes H^0(\bar B,\Omega_{\bar B}^2).
\]
Its local coefficients and their derivatives therefore take values in the fixed space \(W^{1,3}\). Complex conjugation gives the asserted map. ∎

**Choice of block.** If the leading hyperplane is free to vary, the codimension hypothesis is automatic after a general constant determinant-one change of basis and shrinking \(B\). Indeed \(q\) is nonzero over the generic point by the trace test. On \(X\cap V(q)\) the matrix has rank at most four. The locus of rank at most two is finite, since there \(dF=Q\cdot dq\) in the spatial directions, and a positive-dimensional projective locus would meet \(Q=0\). At rank four, restriction to a hyperplane has rank at most two exactly when the hyperplane contains the two-dimensional kernel. This puts two conditions on the hyperplane, giving at most a curve on the threefold for a general choice. The trace is unchanged by the congruence.

## 3B.15 A degree-twelve pencil for three cubic decks

Let \((x,y,p)\) and \((a,b,c)\) be the two parity blocks. Write \(D=\mu_3^3\) for the independent rotations of \((p,b,c)\) and \(D_0\) for the kernel of their product character. A \(D_0\)-invariant monomial has its three deck exponents **equal modulo three**. They need not vanish modulo three.

**Three-deck theorem.** Let \(F\) be an even sextic defining a smooth complex fourfold \(X_F\).

* If \(F\) is \(D_0\)-invariant, then \(H^4(X_F,\mathbb Q)^{\tau,D_0}\) is supported on a divisor. Every odd \(D_0\)-invariant numerator of degree \(6q\) has a strict certificate for \(q\ge1\).
* If \(F\) is \(D\)-invariant, the conclusions hold for **all** of \(H^4(X_F,\mathbb Q)^\tau\) and every odd numerator of degree \(6q\).

One may interchange the two blocks. When the three independent decks all belong to the same block, parity forces a [block-sign splitting](03a-split-and-k3.md).

### Why a degree-twelve pencil occurs

Fix the ratio \(h=b\cdot c/p^2\) and put
\[
 (X,Y,Z,U,V)=(b\cdot x,b\cdot y,b\cdot a,b^3,p^3).
\]
Give these five variables weights \((2,2,2,3,3)\) and characters \((0,0,2,1,-1)\) modulo four. For a \(D_0\)-invariant monomial \(M=x^i\cdot y^j\cdot a^k\cdot p^l\cdot b^m\cdot c^n\) of degree \(6q\),
\[
 b^{6q}\cdot M=h^n\cdot X^i\cdot Y^j\cdot Z^k\cdot U^{(l+2m)/3}\cdot V^{(l+2n)/3}.
\]
Both final exponents are nonnegative integers. The weight is \(12q\), and the character is
\[
 2k+2(m-n)/3\equiv 2(k+m+n)\pmod4.
\]
Thus \(b^6\cdot F\) and \(b^{6q}\cdot A\) come from polynomials \(H,P\) of bidegrees \((12,0),(12q,2)\) over \(\mathbb C(h)\). The character of the five-variable volume is two, so the desired top form is invariant.

**Weighted divergence theorem.** Over any field of characteristic zero, for every nonzero \(H\) of bidegree \((12,0)\), every \(q\ge1\) and every \(P\) of bidegree \((12q,2)\), the fraction \(P/H^{q+1}\) is a rational divergence in the five variables. Singular equations are allowed.

*Proof.* The monomials of bidegree \((12,0)\) have \(U,V\)-degree \(0,2,4\), contributing \(16,14,3\) coefficients. Present the equation as
\[
 \mathcal Q(B)=B_0\cdot B_1+B_2\cdot B_3+B_4\cdot B_5
\]
with bidegrees \((4,0),(8,0),(6,0),(6,0),(6,2),(6,2)\). Take
\[
\begin{aligned}
 B_0&=2Z^2+2X\cdot Y,& B_1&=2Z^4-2X\cdot Y\cdot Z^2+2X^2\cdot Y^2,\\
 B_2&=2U\cdot V+2X^3+Y^3,& B_3&=2U\cdot V-2X^3-Y^3,\\
 B_4&=2U^2+2V^2,& B_5&=2U^2-4V^2.
\end{aligned}
\]
This gives \(-4X^6-Y^6+4Z^6+4U^4-8V^4\). The differential of \(\mathcal Q\) is onto. Its image is the \((12,0)\) piece of the ideal generated by the six factors. This ideal contains \(U^2,U\cdot V,V^2\). In the quotient, \(Z^2=-X\cdot Y\), so \(B_1\) gives \(X^2\cdot Y^2=0\). The remaining terms reduce to binary sextics modulo \((X^2\cdot Y^2,2X^3+Y^3)\), a complete intersection with socle degree five.

The tangent \(\dot B=(0,0,6U\cdot V,6U\cdot V,-4V^2,-8V^2)\) kills the equation. Direct expansion gives
\[
 \det(\partial_X B,\partial_Y B,\partial_Z B,\partial_U B,\partial_V B,\dot B)
 =18432Z\cdot V^2\cdot(X\cdot Y-Z^2)\cdot(2U^2+V^2)\cdot(2X^3-Y^3).
\]
The coefficient of \(X^3\cdot Z^3\cdot U^2\cdot V^2\) is \(-73728\), surviving modulo \((X^5,Y^5,Z^5,U^3,V^3)\). Also \(B_0,B_2\) remain relatively prime on a generic slice through this point. By weight \(B_0\) is independent of \(U,V\) and the coefficient of \(U\cdot V\) in \(B_2\) is a nonzero scalar. Thus the [moving presentation criterion](#the-moving-presentation-criterion) gives a nonzero relation at index two for the universal equation. Indeed the determinant has bidegree \((24,2)\), and we use the [pole symbols](01-certificates.md#twisted-divergence-and-singular-specialization) with \((\alpha,s)=(1,0)\), dividing the realization by the equation to obtain ordinary divergences.

To propagate the relation use primes \(\pm1\bmod 12\). The box of reduced exponents has upper corner \(d=(4,4,4,2,2)\) of bidegree \((36,0)\). Only indices one and two occur, exchanged by \(u\mapsto d-u\). At index one there are eight exponents with last pair \((0,0)\), four with \((1,1)\) and six each with \((2,0),(0,2)\). Indeed the first triple sums to six or three and its last entry is odd in the first two cases and even in the last two.

After identifying index two by complementation, two vertices on opposite sides are adjacent precisely when \(u+v\le d\) componentwise. Every vertex \(u\) on the first side has a common neighbor with \(e=(1,1,1,1,1)\). Take \(v=e\) if possible. Otherwise, up to swapping \(X,Y\) or \(U,V\), the following list suffices.
\[
\begin{array}{c|c}
 u&v\\\hline
 (4,1,1,0,0)&(0,3,3,0,0)\\
 (i,j,0,2,0),\quad i+j=3&(j,i,3,0,0)\\
 (i,j,2,2,0),\quad i+j=1&(3-i,3-j,1,0,0)
\end{array}
\]
By symmetry every vertex on the other side has a neighbor. The graph is connected, so two-prime propagation gives exactness throughout the frame. Reduction and [singular specialization](01-certificates.md#twisted-divergence-and-singular-specialization) give the assertion for every \(P,H\). ∎

### Pullback and complementary characters

*Proof of the three-deck theorem.* The Jacobian of \((X,Y,Z,U,V,h)\) with respect to \((x,y,p,a,b,c)\) is \(9b^6\). Thus these coordinates are algebraically independent. Wedge the exact relative top form with \(dh\) and pull back. Its coefficient in the original volume is
\[
 9b^6\cdot\frac{b^{6q}\cdot A}{(b^6\cdot F)^{q+1}}
 =9\frac{A}{F^{q+1}}.
\]
This proves rational exactness on the cone even for a singular nonzero sextic. In coordinates \(t\cdot(1,z_1,\ldots,z_5)\) the form is \(9\,dt/t\wedge\omega_A\). Taking the Laurent residue in \(t\) gives exactness of \(\omega_A\). For smooth \(X_F\), the [generic residue criterion](01-certificates.md#restriction-to-the-generic-point) gives strict certificates. The volume character on \(D_0\) is trivial, so averaging the primitive residue presentation gives precisely the odd \(D_0\)-invariant numerators. The ambient class is already supported.

For full \(D\), index residue characters by triples modulo three, adding \((1,1,1)\) for the volume. A zero entry gives invariance under rotation of that coordinate. Opposite nonzero entries give invariance under simultaneous rotation of those two coordinates by the **same** primitive cube root \(\exp(2\pi\cdot i/3)\). On the section where the rotated coordinates vanish, smoothness and the cube powers give transverse ages \(1/3\) and \(2/3\), respectively. Thus [finite quotients](03-geometric-support.md#finite-quotients-beyond-reflections) support these sectors. Only \((1,1,1)\) and \((2,2,2)\) remain, both trivial on \(D_0\). This proves full support. The certificate assertion follows for \(1\le q\le4\) by the generic residue criterion and for higher poles by [Jacobian reduction](01-certificates.md#jacobian-reduction-and-exact-verification), since the sextic Jacobian ring has socle degree \(24\). ∎

## 3B.16 Two moving parameters and a common quadratic form

Let \(X=(x,y,z)\), \(Y=(a,b,u)\). Take a sextic \(A(X,u)\) and a quadric \(T(X,u)\), both even in \(u\), and arbitrary binary forms \(B_i(a,b)\) of degree \(i\). Consider
\[
 f=A(X,u)+T(X,u)^2\cdot B_2(a,b)+T(X,u)\cdot B_4(a,b)+B_6(a,b).
\]

**Theorem.** On every smooth complex member the entire invariant fourth cohomology is divisor-supported. In particular every odd numerator has a certificate at every positive pole order.

*Proof.* The [reflection theorem](03-geometric-support.md#33-reflection-quotients) serves numerators odd in \(u\). We treat those even in \(u\) and odd in \((a,b)\) together. For these signs we prove more generally that \(P/f^{q+1}\) is a rational divergence for every nonzero member of the family and every \(P\) of degree \(6q\), \(q\ge1\). In the six-variable Fermat frame the reduced counts in degrees \(6,12,18\) are \(126,492,126\), obtained by counting exponents between zero and four with these parities. We will produce one nonzero relation at the last level.

### The presentation

Use binary linear forms \(R,\ell\) and a cubic \(h\) in \(x,y\), a quintic \(\psi(X)\), a quadratic \(Q\) and a cubic \(J\) in \(a,b\), and \(j(v)=j_0+j_2\cdot v+j_4\cdot v^2\) with coefficients of binary degrees \(4,2,0\) in \(a,b\). Write \(C(u)=u^2\cdot C_4(X)+u^4\cdot C_2(X)+c\cdot u^6\). Use the four pairs
\[
\begin{aligned}
 &(z-R,\ \psi),\qquad (T-Q,\ j(T)),\\
 &(h+J,\ 30(h-J)),\qquad
 \left(u-\ell,\ \frac{C(u)-C(\ell)}{u-\ell}\right).
\end{aligned}
\]
The sum of their products has the required shape, with \(j_4\cdot T^3\) included in \(A\). Retain all seven coefficients of \(T\) as parameters. The map from the \(74\) input coefficients to the \(72\) slots of \((T,A,B_2,B_4,B_6)\) has the following regular point modulo seven. Put \(U(s,t)=\sum_{i=0}^5 s^{5-i}\cdot t^i\) and take
\[
\begin{aligned}
 T&=z^2,& C(u)&=u^6,& R&=x+y,& \ell&=x-y,\\
 \psi&=U(z,R),& h&=4x^3+x\cdot y^2,& Q&=a^2-10b^2,& J&=a^2\cdot b-5b^3,\\
 j(v)&=v^2+Q\cdot v+Q^2 .
\end{aligned}
\]
The diagonal coefficients in order \(x,y,z,a,b,u\) are \(2,5,2,6,5,1\).

First fix \(T\). For the binary block, variations of \(j\) span all multiples of \(z^2-Q\) in the even ternary sextics. Modulo this factor the other variations give \(Q^2\) times all binary quadratics and \(J\) times all binary cubics, up to units. They span the binary sextics since \(Q,J\) are coprime. This gives the required mixed coefficients, leaving a possible \(z^6\) term for the first block. Variations of \(C\) supply all positive \(u\)-degrees there. Variations of \(\psi\) then leave only the restriction to \(z=R\). On it, variations of \(h,R,\ell\) supply, up to units,
\[
h\cdot(x^3,x^2\cdot y,x\cdot y^2,y^3),\qquad
R^5\cdot(x,y),\qquad \ell^5\cdot x .
\]
Their determinant in increasing \(y\)-degree is \(-1558\equiv3\bmod7\). This proves surjectivity, since \(T\) itself is a free output.

### Two motions and their determinant

Write \(U_2\) for the derivative in the second argument. The following variations fix the outputs modulo seven, with omitted variations set to zero.
\[
\begin{aligned}
 \dot R&=11x+y,& \dot\ell&=-11x+y,& \dot h&=6y^3,&
 \dot\psi&=U_2(z,R)\cdot\dot R,\\
 R'&=-6R,& Q'&=5Q,&
 \psi'&=U(z,R)-6R\cdot U_2(z,R),&
 j'(v)&=-v^2-10Q\cdot v-5Q^2 .
\end{aligned}
\]
Indeed the first variation gives \(-6R^5\cdot\dot R-6\ell^5\cdot\dot\ell+60h\cdot\dot h=0\) modulo seven. The second moves the first two products by \(z^6\) and \(-z^6\). The two columns are independent, so we may append two linear coordinates dual to them to obtain an invertible full Jacobian. Over the generic coefficient field the input field consequently has transcendence degree two, with commuting vertical derivations specializing to these columns.

Let \(Z=(x,y,z,a,b,u)\) and \(m=(4,1,4,1,4,4)\). To check the coefficient of the full determinant, put \(D(s,t)=6\sum_{i=0}^4s^{4-i}\cdot t^i\). With the two displayed tangent columns and the indicated integral lifts, the determinant factors as
\[
\begin{aligned}
 &60(2a^3+10a\cdot b^2)\cdot(68x^2\cdot y-10y^3)\cdot D(u,\ell)\\
 &\quad{}\cdot\left(
 -D(z,R)\cdot(z^4+15Q\cdot z^2+15Q^2)
 -6U(z,R)\cdot(z^3+Q\cdot z)\right).
\end{aligned}
\]
Indeed add \(U_2(z,R)\) times the first row to the second and \(z^2+2Q\) times the third to the fourth. These two new rows involve only \(z\) and the second motion. Subtracting \(30\) times the fifth row from the sixth then isolates the binary Jacobian of \(Q,J\). Subtract \(U_2(\ell,u)\) times the seventh row from the last and expand along \(u\). The remaining three rows in \(x,y\) and the first motion give the factor \((68x^2\cdot y-10y^3)\cdot D(u,\ell)\). Thus
\[
 [Z^m]\mathcal J
 =40800\cdot6\cdot(900+60)=235008000\equiv3\pmod7 ,
\]
using the \(10a\cdot b^2\) and \(68x^2\cdot y\) terms and the coefficient of \(b^2\) in \(Q\).

This coefficient detects the moving gradient quotient. In degree eighteen use columns
\[
 \prod_i\left[Z_i^{\nu_i\bmod5}\cdot
 \left((6c_i)^{-1}\cdot\partial_i f\right)^{\lfloor\nu_i/5\rfloor}\right],
 \qquad |\nu|=18,
\]
where \(c_i\) lift the displayed diagonal coefficients. These columns specialize to the monomial basis, as do their degree-thirteen analogues. The \(m\)-coordinate in this basis kills the gradient ideal, since multiplying a degree-thirteen column by a partial increases one index by five. It also kills the other parity sectors. The determinant criterion of §3B.14 therefore applies, either by regularity or by the Cartier test. For the homotopy, the entries \(z-R,u-\ell,T-Q\) have height three, since \(Q\) is nonzero and in separate variables. Projecting to the stated signs preserves the marked coordinate and carries divergences to divergences. This gives a degree-eighteen numerator outside the gradient ideal whose quotient by \(f^4\) is a rational divergence. Equivalently its symbol at index three has zero rational realization for twist one.

### Propagation

The rank test above took place at a diagonal reduction modulo seven. For §3B.12 use a different point, the ordinary Fermat equation with \((\alpha,s)=(1,0)\) and \(T=z^2\). In taking a least-order nonzero Taylor coefficient of the relation we may differentiate in every parameter, including those of \(T\). For the subsequent prime shifts keep \(T\) fixed. The individual coefficient directions in \(A,B_2,B_4,B_6\) are linear and at this point include every ternary sextic in \(X\), every degree-six monomial in \(z,a,b\) even in \(z\), and \(x^4\cdot u^2\).

For fixed exponents in \(a,b,u\) the \(X\)-sum is \(s\) or \(s+6\) for some \(s\in\{1,3,5\}\). Any two lower triples have a common upper triple, since their coordinatewise maximum has sum at most \(2s\le s+6\) and the total capacity is twelve. Every upper triple dominates a lower one. These are edges from the ternary sextics. In particular one can arrange \(z\)-exponent zero, then increase the binary exponents by any nonzero componentwise increment of even total within their bounds, filling the remaining degree with \(z\). The increment has total at most six since the odd binary sums range from one to seven. Each odd pair dominates \((1,0)\) or \((0,1)\), and \((1,2)\) dominates both. Finally one can arrange \(x\)-exponent zero and use \(x^4\cdot u^2\) to connect all three \(u\)-levels.

Connectivity propagates the relation through the entire frame. Specialize along a line in the parameter space, allowing \(T\) to vary as well. The equation varies polynomially along that line, so Laurent extraction for the ordinary divergence still applies. [Pole reduction on the cone](01-certificates.md#from-a-rational-divergence-to-a-certificate) gives certificates at every prime member. Reduction covers every positive index, in particular the two indices needed for the support theorem. On smooth members [Chapter 1B](01-certificates.md#the-hypersurface-and-its-targets) and [§3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order) now give the assertion. ∎
