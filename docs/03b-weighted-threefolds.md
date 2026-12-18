# 3B. Weighted threefolds and two-reflection sextics

[Previous: split sextics and K3 correspondences](03a-split-and-k3.md) · [Contents](README.md) · [Next: quadratic nets and pair correspondences](03c-quadratic-nets.md)

A smooth even sextic with one additional reflection in an \(X\)-coordinate and one in a \(Y\)-coordinate has its entire invariant fourth cohomology supported on a divisor. The individual reflection quotients are Fano and supply the sectors where either reflection acts positively. The remaining simultaneous negative sector comes from a family of weighted Calabi–Yau threefolds. This chapter proves the required threefold theorem and the passage from its fibers to the fourfold.

The proof constructs genus-four curves whose sums with their involution translates are complete intersections of two quadrics. Their normal sequence computes the Abel–Jacobi differential, and a finite exact spanning calculation supplies a surjective curve correspondence. Openness and a supported projector then extend the result to every smooth member. This retains the curve-correspondence strategy of [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), with an explicit contact construction supplying the curves. We work over \(\mathbb C\) with rational cohomology; coefficient descent is addressed at the end.

## 3B.1 The weighted threefold theorem

Let

\[
T\subset\mathbb P(1,1,1,1,2),\qquad
\sigma(x_0,x_1,y_0,y_1,u)=(x_0,x_1,-y_0,-y_1,u).
\]

**Weighted threefold theorem.** Suppose \(T\) is a quasismooth degree-six hypersurface with \(\sigma\)-invariant equation. Then

\[
H^3(T,\mathbb Q)^-\subset N^1H^3(T,\mathbb Q).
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

To apply the supported-projector specialization lemma of [Chapter 3, §3.6](03-geometric-support.md), we first produce the required cycle on the square of a divisor. The anti-projector acts on the single primitive degree \(H^3(T)^-\), and the preceding curve correspondences surject onto that degree on a nonempty Zariski open of the parameter space. Its transpose supplies the polarization adjoint.

In this case, replace \(\Gamma\) by \(P^-\circ\Gamma\), choose a \(\sigma\)-stable divisor \(D\) containing its image, and set \(S=\Gamma\circ{}^t\Gamma\). The polarization on \(H^1(\Lambda)(-1)\) and the primitive polarization on \(H^3(T)\) make \({}^t\Gamma\) the adjoint up to a fixed nonzero sign. Surjectivity makes \(S|_{H^3(T)^-}\) invertible. On all other cohomology it is zero. If its rational characteristic polynomial is \(t^m+a_{m-1}t^{m-1}+\cdots+a_0\), then \(a_0\ne0\) and

\[
[P^-]=-\frac{[S^m]+a_{m-1}[S^{m-1}]+\cdots+a_1[S]}{a_0}
\quad\text{in }H^6(T\times T,\mathbb Q).
\]

Every term has a cycle representative supported on \(D\times D\). Equality of all cohomological actions implies equality of classes by Künneth and Poincaré duality. Thus the inverse is a polynomial in an existing algebraic correspondence; no algebraic inverse conjecture is needed.

The family of smooth invariant weighted sextics is connected. The shared specialization lemma now applies: the projector is algebraic throughout the family, and it has a supported representative on a nonempty Zariski open, hence at very general fibers. Proper relative flag Hilbert schemes give such a representative at every smooth member. Fixed Hilbert polynomials keep the limiting support a divisor, and the flag conditions keep the limiting cycle on its square. Acting on cohomology proves the weighted threefold theorem.

This step includes the cyclic covers \(u^3=h(x_0,x_1,y_0,y_1)\). They lie in a special subfamily, so this inclusion uses the all-smooth specialization step rather than an openness assertion within the cyclic subfamily.

## 3B.7 The two-reflection support theorem

**Two-reflection support theorem.** Let \(X=(F=0)\subset\mathbb P^5\) be smooth, with coordinates \((X_0,X_1,s,Y_0,Y_1,t)\). Suppose \(F\) is invariant under

\[
\tau:(X,Y)\mapsto(X,-Y),\qquad
r_s:s\mapsto-s,\qquad r_t:t\mapsto-t.
\]

Then \(H^4(X,\mathbb Q)^\tau\subset N^1H^4(X,\mathbb Q)\).

**Proof.** The reflection theorem of [§3.3](03-geometric-support.md#33-reflection-quotients) supports \(H^4(X)^{r_s=+}\) and \(H^4(X)^{r_t=+}\): each quotient is a smooth Fano sextic in \(\mathbb P(1^5,2)\). Its weighted vertex is absent because the relevant pure sixth-power coefficient is nonzero; otherwise the corresponding coordinate-axis point would be singular on \(X\). The branch divisor is smooth and the quotient action is a reflection in its normal direction.

It remains to support the simultaneous character

\[
V_{--}=H^4(X)^{\tau=+,\ r_s=-,\ r_t=-}.
\]

Put \(\beta=r_sr_t\) and \(\sigma=\tau r_t\). On this subspace \(\beta=+\) and \(\sigma=-\). The latter involution negates precisely \(Y_0,Y_1\), fixing \(X_0,X_1,s,t\).

Write \(x=(X_0,X_1,Y_0,Y_1)\). The pencil \([s:t]\) has base

\[
S=X\cap(s=t=0)=\{h_6(x)=0\}\subset\mathbb P^3.
\]

Both binary derivatives vanish there by separate evenness. A singular point of \(S\) would therefore be singular on \(X\), so \(S\) is smooth. Blow up \(S\) to obtain a morphism to \(\mathbb P^1\). Bertini gives smooth general fibers

\[
V_\lambda=\{F(x,s,\lambda s)=0\}\subset\mathbb P^4.
\]

All pencil members are smooth along their base surface, where the core gradient is nonzero. Blowing up restricts to an isomorphism on a smooth fiber because \(S\) is a Cartier divisor in it.

The involution \(\beta\) fixes \(\lambda\) and acts on \(V_\lambda\) by \(s\mapsto-s\). With \(w=s^2\), its quotient is

\[
T_\lambda:
h_6(x)+w h_4(x,\lambda)+w^2h_2(x,\lambda)+w^3h_0(\lambda)=0
\subset\mathbb P(1,1,1,1,2).
\]

Each core coefficient is invariant under \(\sigma\). The binary restriction \(F(0,s,t)\) is nonzero and squarefree: separate evenness forces every core monomial degree to be even, so all core first derivatives vanish on the binary line; a zero restriction or a multiple root would make \(X\) singular. Excluding its roots makes \(h_0(\lambda)\ne0\), so the weighted vertex is absent. The only remaining fixed locus of \(\beta\) in a fiber is the smooth branch surface \(s=0\), where it is a reflection. Thus, after removing finitely many parameters and one affine-chart boundary, the quotients form a smooth projective family \(p:\mathcal T\to U\) of the weighted threefolds just treated.

The relative support lemma of [Chapter 3, §3.6](03-geometric-support.md) now applies. Its two requirements are

\[
(R^jp_*\mathbb Q)^-=0\quad(j\ne3),
\qquad
P^-_\lambda\text{ has a representative supported on }D_\lambda\times D_\lambda.
\]

The second is the weighted threefold theorem, including special members. For the first, finite quotient cohomology identifies \(H^j(T_\lambda)\) with the \(\beta\)-invariants in \(H^j(V_\lambda)\). Ordinary weak Lefschetz and duality on the smooth sextic \(V_\lambda\) make all its nonmiddle cohomology invariant under \(\sigma\).

The shared lemma therefore supports

\[
H^4(\mathcal T)^-=H^1(U,(R^3p_*\mathbb Q)^-)
\]

on a horizontal divisor. Its spread and finite-trace argument supplies the relative cycle; no choice of a continuously varying divisor is assumed here.

For \(\alpha\in V_{--}\), pull back to the blowup and restrict over \(U\). Its \(\beta\)-invariance identifies it with the pullback of a class on the finite quotient \(\mathcal T\), and its \(\sigma\)-character is negative. Hence it vanishes off the inverse image of the supporting divisor. Taking closures and adding the omitted fibers and exceptional divisor supports the pullback on the blowup. Proper birational pushforward supports \(\alpha\) on \(X\). Together with the two Fano-supported sectors, this exhausts \(H^4(X)^\tau\). ∎

## 3B.8 Scope, examples and certificates

The theorem covers the entire smooth locus of a 104-coefficient linear family, of projective dimension 103 before changes of coordinates. The spaces of core forms of degrees \(6,4,2,0\), even in \((Y_0,Y_1)\), have dimensions \(44,19,6,1\). The powers \(s^{2a}t^{2b}\) with \(a+b=m\) give \(m+1\) choices, so the coefficient count is

\[
44+2\cdot19+3\cdot6+4\cdot1=104.
\]

The coordinate orbit and comparison with other supported families are discussed in [Chapter 4](04-known-locus-and-frontier.md). The Fano quotient results remain part of the theorem: they supply the sectors with either reflection positive, while the weighted family supplies the simultaneous negative sector.

The two-reflection and [quadratic-net families](03c-quadratic-nets.md) are incomparable, even after block-linear changes. In the bidegree-\((4,2)\) part of a general two-reflection equation, the quadrics appearing as coefficients of \(X\)-quartics span the four-dimensional space
\[
\langle Y_0^2,Y_0Y_1,Y_1^2,t^2\rangle.
\]
A presentation through three \(Y\)-quadrics would bound this rank by three; the mirrored bidegree-\((2,4)\) calculation excludes an \(X\)-quadric presentation. Conversely, the 127-dimensional saturated net family cannot be contained in the 111-dimensional saturated two-reflection family. These dimensions are proved in Chapter 4.

For example, suppose two \(X\)-coordinates can be transposed and two \(Y\)-coordinates can be transposed independently. Passing to sums and differences in each pair gives the two reflections over \(\mathbb Q\).

Over a characteristic-zero field, the support-to-certificate equivalence and coefficient descent of [Chapter 1](01-certificates.md), together with the higher-pole reduction of [§3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order), give certificates for the admissible numerators at every positive pole order.

## 3B.9 Paired signs

The proof of the two-reflection theorem uses the two reflections only through the involutions \(\beta=r_sr_t\) and \(\sigma=\tau r_t\), each of which negates a pair of coordinates. The same proof therefore applies to three paired signs.

**Paired-sign proposition.** Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic and \(\mathbb C^6=P_0\oplus P_1\oplus P_2\) a decomposition into coordinate planes. Suppose \(F\) is invariant under the three involutions \(s_i\) acting by \(-1\) on \(P_i\) and by \(+1\) on the other two planes. Let \(\pi_P\) be the averaging projector of the group \(P=\{1,s_0,s_1,s_2\}\subset PGL_6\). Then

\[
(1-\pi_P)\,H^4(X,\mathbb Q)\subset N^1H^4(X,\mathbb Q).
\]

**Proof.** A nontrivial character of \(P\) is \(+1\) on exactly one \(s_i\). Call that involution \(\beta\), let \(\sigma\) be another one, write \((s,t)\) for the coordinates of the plane of \(\beta\) and \(x\) for the remaining four. On the corresponding isotypic part \(\beta=+\) and \(\sigma=-\), as for \(V_{--}\) in §3B.7, and each step of that proof holds with evenness in the pair \((s,t)\) and in each of the other two planes:

- on \(X\cap\{s=t=0\}\) the derivatives \(\partial_sF,\partial_tF\) vanish, being odd in \((s,t)\), so this surface is smooth;
- every monomial has even degree in each plane, so the four core derivatives vanish on the line \(x=0\); hence \(F(0,s,t)\) is nonzero and squarefree, and the weighted vertex is absent for general \(\lambda=t/s\);
- \(\beta\) fixes \(\lambda\) and acts on \(V_\lambda=X\cap\{t=\lambda s\}\) as the reflection \(s\mapsto-s\), so \(T_\lambda=V_\lambda/\beta\) is a quasismooth sextic in \(\mathbb P(1,1,1,1,2)\) with \(\sigma\)-invariant equation, and \(\sigma\) negates exactly two of its four coordinates of weight one.

The weighted threefold theorem and the relative support lemma apply as before. ∎

No further involution is assumed, and \(H^{4,0}(X)\) is \(P\)-invariant. When the planes are the pairs \((X_i,Y_i)\), the \(Y\)-even invariant sextics form the 74-coefficient family of [Chapter 4, §4.6](04-known-locus-and-frontier.md). On its smooth members the proposition supports the part of type \((150,636,150)\) of the \(Y\)-even primitive cohomology, and leaves the \(P\)-invariant part, of type \((58,230,58)\). A \(Y\)-odd numerator is served when it has odd degree in at least one pair \((X_i,Y_i)\). [Chapter 3D](03d-hodge-loci.md) supports part of the remaining sector in the presence of an order-three symmetry, and [§3D.8](03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family) together with the reflection theorem supports the entire remaining sector when two coordinate exchanges \(X_0\leftrightarrow Y_0\) and \(X_1\leftrightarrow Y_1\) also preserve the equation.

## 3B.10 Sextics with a binary summand

**Binary summand theorem.** Let \(X\subset\mathbb P^5\) be a smooth sextic whose equation in some linear coordinates is
\[
F=H(x_0,x_1,x_2,x_3)+B(s,t).
\]
For the binary sign \(\beta(x,s,t)=(x,-s,-t)\), one has \(H^4(X)^{\beta=-1}\subset N^1H^4(X)\). If the equation is invariant under an involution \(\tau\) of signature \((3,3)\), then \(H^4(X)^\tau\subset N^1H^4(X)\).

**Proof.** Let \(g\) multiply \((s,t)\) by \(\zeta=\exp(2\pi i/6)\). On the \(\beta\)-negative part its eigenvalues are \(\zeta,\zeta^3,\zeta^5\). The \(\zeta^3\)-eigenspace is fixed by \(g^2\). Along the surface \(s=t=H(x)=0\), the tangent eigenvalues of \(g^2\) are \(1,1,\zeta^2,\zeta^2\). Its age is \(2/3\), so the [quotient criterion of §3.3](03-geometric-support.md#finite-quotients-beyond-reflections) gives divisor support for this eigenspace.

For the other two eigenvalues use the factorization \(R_F=R_H\otimes R_B\) of the Jacobian ring. Smoothness makes \(B\) squarefree, so \(R_B\) is a complete intersection of two quintics with socle degree eight. A numerator of binary degree \(b\) has residue eigenvalue \(\zeta^{b+2}\), including the determinant on the binary variables. Thus the relevant degrees are \(b=3\) for \(\zeta^5\) and \(b=5\) for \(\zeta\).

For each presentation \(B=C^3+r^2\) by a quadratic and a cubic, put \(J=C_s r_t-C_t r_s\). The map \((x,s,t)\mapsto(x,C,r)\) has Jacobian determinant \(J\) and takes \(X\) to the sextic \(H(x)+u^3+v^2=0\) in \(\mathbb P(1,1,1,1,2,3)\). The [weighted Fano theorem of §3.4](03-geometric-support.md#34-nonlinear-polynomial-piola-maps-are-finite-fano-maps) supports the pullbacks of residues with numerators \(M(x)\) and \(M(x)u\) of the required weights. Their upstairs numerators are \(MJ\) and \(MCJ\). As the presentation varies, the [cubic](02a-binary-blocks.md#2a3-raw-wronskians-span-every-cubic) and [quintic](02a-binary-blocks.md#2a4-the-quintic-moment-theorem) Wronskian theorems give all of \((R_B)_3\) and \((R_B)_5\), respectively, as the spans of \(J\) and \(CJ\). Varying \(M\) spans the required graded pieces of \(R_H\). The leading classes of these supported residues therefore span every Hodge graded piece of the two eigenspaces. Induction on the filtration gives support for their whole sum. The sum is rational, as is the \(\zeta^3\)-eigenspace. This proves the binary-sign assertion.

To treat \(\tau\), we may choose a \(\tau\)-stable splitting of dimensions four and two. Indeed, let \(p\) be projection onto the binary plane along the given core and set \(p'=\tau p\tau^{-1}\). For the multilinear polarization \(T\) of \(F\), each projection can be moved from any argument to any other because its splitting has no mixed terms. Moving the two projections through three arguments gives
\[
T(pp'a,b,c,\ldots)=T(p'a,pb,c,\ldots)=T(a,pb,p'c,\ldots)=T(p'pa,b,c,\ldots).
\]
The radical of \(T\) vanishes by smoothness, so \(p\) and \(p'\) commute. Their simultaneous eigenspaces split \(F\) into summands, and \(\tau\) exchanges the two eigenvalue labels. Let \(k\) be the dimension of the intersection \(\operatorname{im}p\cap\operatorname{im}p'\). For \(k=2\) this image is a stable plane. For \(k=1\) the \((1,0)\) and \((0,1)\) eigenspaces together form a stable plane. For \(k=0\) their common kernel is a stable plane. In each case the remaining eigenspaces give its stable complement.

If the binary plane has one coordinate of each sign, \(\tau\)-invariance and the even degree of \(B\) make \(B\) even in each coordinate separately. The two-reflection theorem applies. If the two signs agree, replace \(\tau\) by its projectively identical negative if necessary so that both are negative. The core then has just one negative coordinate \(y\). Reflection \(r_y\) preserves \(H\), and \(\tau=\beta r_y\). In \(H^4(X)^\tau\), the \(r_y\)-positive part is supported by the [reflection quotient](03-geometric-support.md#33-reflection-quotients), and the \(r_y\)-negative part is \(\beta\)-negative. ∎

Consequently an even sextic with a binary summand admits certificates for every odd numerator at every positive pole order by [§3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order) and the coefficient descent of [Chapter 1](01-certificates.md).

## 3B.11 Moving lines on a cubic threefold and global residue cancellation

When a finite symmetry quotient leaves a residual cohomology sector beyond Fano quotients, quadratic nets, and elliptic companions, a rational certificate can still be constructed algebraically from a one-parameter family of moving lines on an auxiliary cubic threefold, closed by the global rational residue theorem on \(\mathbb P^1\).

### Quotient chart and vertical Poisson elimination

Suppose a finite-group quotient map (such as the \(S_3\times S_3\) invariant map on symmetric even sextics) transforms the ambient sextic into a five-coordinate hypersurface quadratic in two normal coordinates \((x,y)\) over a three-variable base \((S,Q,T)\):

\[
F_5(S,Q,T,x,y)=3Sx^2+3Ty^2+H_0(S,Q,T)=0,
\]

with \(H_0\) a ternary cubic. Passing to a radial normal chart on the quotient function field \(K_5=\operatorname{Frac}(\mathbb C[S,Q,T,x,y]/(F_5))\) reduces the six-variable ambient certificate equation to a four-variable divergence equation

\[
\operatorname{resDiv}_W(w)=\frac{N_A}{2W_2H_0}
\qquad\text{in }K_5.
\]

Because \(F_5\) is quadratic in \((x,y)\), explicit vertical Poisson brackets with denominators dividing \(H_0^2\) absorb every source component that depends on the vertical fiber, leaving a reduced horizontal residual \(P_{\mathrm{horiz}}\) that must be matched by a family of horizontal geometric correspondences.

### Moving lines on an auxiliary cubic threefold

Embed \(H_0(S,Q,T)\) as a hyperplane section of an auxiliary cubic threefold \(H_{\mathrm{cub}}(S,Q,T,1;U,V)=0\) by introducing two auxiliary coordinates \((U,V)\). A line through the moving base point \((S,Q,T,1)\) in direction \((a,b,1,0)\) at auxiliary coordinates \((U,V)\) is parametrized by \(t\mapsto(S+at,Q+bt,T+t,1;U,V)\). Requiring the line to lie on \(H_{\mathrm{cub}}=0\) imposes the four polynomial incidence equations

\[
E_0(U,V)=0,\qquad
E_1(a,b,U,V)=0,\qquad
E_2(a,b,U,V)=0,\qquad
E_3(a,b,U,V)=0,
\]

corresponding to the coefficients of \(t^0,t^1,t^2,t^3\). Because \(E_0\) is independent of \((a,b)\) and quadratic in \(W=UV\), eliminating \((a,b)\) takes place over the quadratic extension \(A_C=\operatorname{RatFunc}(K_5)[W]/(W^2+b_W(U)W+c_W(U))\). On \(A_C\), \(E_1=0\) solves linearly for \(a\) in terms of \(b\), leaving a quadratic \(q_2 b^2+q_1 b+q_0=0\) from \(E_2=0\) and a cubic \(e_3 b^3+e_2 b^2+e_1 b+e_0=0\) from \(E_3=0\). Taking the \(5\times5\) Sylvester resultant \(\operatorname{syl}_5(q,e)\in A_C\) and descending via the quadratic norm \(\operatorname{Nm}_{A_C/\operatorname{RatFunc}(K_5)}\) yields a univariate cover polynomial \(P_m(U)\in K_5[U]\) whose roots \(R_m\) in a splitting field \(L/K_5\) parametrize the \(m\) nondegenerate moving lines passing through the base point.

### Quadratic-cover trace and global residue cancellation

Along each nondegenerate sheet \((a(r),b(r),r,V(r))\) above a simple root \(r\in R_m\), the moving-line incidence calculus supplies a divergence vector field whose source equals \(-P_{18}/(81\det J_{\mathrm{fib}})\), where \(J_{\mathrm{fib}}\) is the \(4\times4\) incidence Jacobian. Using the Schur complement of \(J_{\mathrm{fib}}\) and division-free quadratic remainders modulo \(q_2 b^2+q_1 b+q_0\), this sheet value equals the simple-pole residue at \(U=r\) of an explicit rational one-form \(\eta=\operatorname{Tr}_{A_C/\operatorname{RatFunc}(K_5)}(\eta_{A_C})\in\operatorname{RatFunc}(K_5)\).

The global rational residue theorem on \(\mathbb P^1_U\) then equates the sum of the \(m\) inaccessible sheet residues to the negative sum of the complementary poles of \(\eta\):

\[
\sum_{r\in R_m}\operatorname{Res}_{U=r}(\eta)
=\operatorname{coeff}_\infty(\eta)
-\operatorname{Res}_{U=0}(\eta)
-\sum_{r\in R_{\mathrm{sp}}}\operatorname{Res}_{U=r}(\eta),
\]

where \(R_{\mathrm{sp}}\) is the finite locus of spurious elimination poles where the leading elimination denominators vanish. The essential gain is algebraic: while \(R_m\) lives in a high-degree splitting field, the three terms on the right depend only on local Laurent expansions at \(U=0\) and \(U=\infty\) and a symmetric Euler power-sum trace over \(R_{\mathrm{sp}}\), all lying in \(K_5\). Once their sum is proved equal to \(P_{\mathrm{horiz}}\) in \(K_5\), adding the vertical Poisson field cancels \(P_{\mathrm{horiz}}\) over \(L\), finite normalized-trace descent ([Chapter 1](01-certificates.md#combining-certificates-and-descending-coefficients)) returns a rational solution in \(K_5^4\), and the ambient Piola lift produces a certificate on the sextic fourfold. Because the moving-line coordinates \((W,a,b)\) above each simple root \(r\in R_m\) are rational in \(r\) over \(K_5\), the summed horizontal field \(w_H=\sum_{r\in R_m}w_{\mathrm{horiz}}(r)=\operatorname{Tr}_{K_5[U]/(P_m)}(w_{\mathrm{horiz}})\) is already Galois-invariant in \(K_5^4\) and constructively determines an explicit cleared witness \((N,D)\); descending the residue-divergence equation on the cover avoids multiplying out the degree-\(m\) norms of the sheet denominators across all \(m\) branches.

The worked formal realization of this mechanism is [`symmetric-sextic-residual`](../data/symmetric-sextic-residual/solution.md) (with \(m=34\) horizontal moving-line sheets and a degree-five spurious factor \(Q_5(U)\)); its target-independent quadratic-cover, Laurent-jet, and rational-residue infrastructure lives in [`QuadraticCovers`](../formal/lean/HodgeComputer/Constructions/QuadraticCovers/README.md), and the computational verification techniques for the resulting polynomial identities are developed in [Chapter 5, §5.8](05-computation.md#58-factored-kronecker-grid-verification-and-algebraic-residue-evaluation).

## 3B.12 Two-prime \(p\)-curvature simplicity and algebraic formalization

The geometric proofs of §§3B.1–3B.10 use three transcendental or derived inputs: complex conjugation in a variation of Hodge structure ([Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors)) to propagate support from one nonzero class to an entire sector, proper relative flag Hilbert schemes (§3B.6, [Chapter 3, §3.6](03-geometric-support.md#36-supported-projectors-in-families)) or discrete-valuation completion ([Chapter 1](01-certificates.md#specialization)) to specialize to arbitrary smooth fibers, and Poincaré duality with resolution of singularities to extract divisor-supported classes from curve correspondences. For formalization over a characteristic-zero base field without analytic comparison, Hodge metrics, or relative Hilbert schemes, each step admits a purely algebraic counterpart built directly on the algebraic coniveau kernel \(\mathcal N^1(H,\alpha)\) and the [unconditional singular specialization theorem of Chapter 1](01-certificates.md#kummer-twisted-de-rham-realization-and-unconditional-specialization).

### Coniveau modules and GKZ hypergeometric frames

**Definition (Coniveau \(\mathcal D\)-submodule and GKZ \(A\)-hypergeometric frame).** Let \(H_t(z)=\sum_{j=1}^N t_j\cdot z^{a_j}\) be a sparse family of polynomials in \(z=(z_1,\ldots,z_r)\) with support matrix \(A=(a_{ji})\in\mathbb Z^{r\times N}\) over the coefficient ring \(R=\mathbb C[t_1,\ldots,t_N]\) and generic parameter field \(K=\operatorname{Frac}(R)\), and fix \(\alpha\in\mathbb Q_{>0}\). Inside the normalized twisted pole-symbol module \(\mathcal S(K,H_t)\) of [Chapter 1](01-certificates.md#kummer-twisted-de-rham-realization-and-unconditional-specialization), the algebraic coniveau kernel \(\mathcal N^1(H_t,\alpha)=\ker(\rho_{H_t,\alpha})\) is stable under the Gauss–Manin connection \(\nabla_{\partial_{t_j}}\) and therefore forms a **coniveau \(\mathcal D_S\)-submodule** of the Gauss–Manin \(\mathcal D\)-module \(\mathcal H_{\mathrm{GM}}(A,\alpha)\). Lifting to the universal monomial coordinates \(s_j=t_j\cdot z^{a_j}\) with toric Euler derivations \(\delta_i=\sum_{j=1}^N a_{ji}\cdot s_j\cdot\partial_{s_j}\) identifies \(\mathcal H_{\mathrm{GM}}(A,\alpha)\) as a subquotient of the **GKZ \(A\)-hypergeometric \(\mathcal D\)-module** \(M_A(\beta)\), where column relations in \(\ker_{\mathbb Z}(A)\) generate Laurent-coset shifts and Euler homogeneity relations govern propagation on the \((N-r)\)-dimensional moduli torus \(\mathbb G_m^N/\mathbb G_m^r\).

Whenever a target isotypic component of \(\mathcal H_{\mathrm{GM}}(A,\alpha)\) is **irreducible as a \(\mathcal D_S\)-module**, exhibiting a single nonzero element of \(\mathcal N^1(H_t,\alpha)\) forces \(\mathcal N^1(H_t,\alpha)\) to fill the entire sector. Four propagation methods in this book establish \(\mathcal D_S\)-simplicity from different viewpoints: the infinitesimal Higgs lemma ([Chapter 3D, §3D.3](03d-hodge-loci.md#3d3-one-moving-class-and-the-higgs-field)), Picard–Lefschetz monodromy ([Chapter 3D, §3D.9](03d-hodge-loci.md#3d9-weierstrass-pencils-moving-curves-and-singular-pencil-specialization)), Euler-equation Laurent-coset propagation on the GKZ dual ([Chapter 3D, §3D.9](03d-hodge-loci.md#3d9-weierstrass-pencils-moving-curves-and-singular-pencil-specialization)), and **two-prime \(p\)-curvature simplicity**, developed next.

Let \(z=(z_1,\ldots,z_r)\) carry positive weights \((w_1,\ldots,w_r)\) dividing six, set \(d_i=6/w_i\), and consider a smooth family \(H_t(z)=H_0(z)+\sum_{e\in E}t_e\cdot z^e\) with Fermat origin \(H_0(z)=\sum_{i=1}^r z_i^{d_i}\) over \(A_{\mathrm{coeff}}=\mathbb C[t_e:e\in E]\), \(K=\operatorname{Frac}(A_{\mathrm{coeff}})\). Call a monomial \(z^a\) reduced if \(a_i\le d_i-2\) for every \(i\). For a level-one symmetry sector whose extreme reduced slices satisfy \(\mathcal U_0=\mathcal U_{18}=\emptyset\) (a [level-dropping descent](03-geometric-support.md#level-dropping-kummer-descents-and-the-boundary-residue-complex) in the sense of [Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors)), fix the finite reduced monomial frame \(\mathcal B=\mathcal B_{\mathrm{up}}\sqcup\mathcal B_{\mathrm{lo}}\) of size \(N=m+n\) placing the degree-\(6\) slice \(\mathcal B_{\mathrm{up}}\) at pole index \(k=1\) and the degree-\(12\) slice \(\mathcal B_{\mathrm{lo}}\) at pole index \(k=2\). On the principal Zariski open \(U=D(\Delta)\subset\operatorname{Spec}A_{\mathrm{coeff}}\) where the graded Jacobian multiplication matrices in the relevant degrees are invertible—with \(\Delta(t_{\mathrm{Fermat}})=1\)—Griffiths–Dwork reduction expresses every higher-pole symbol in the frame \(\mathcal B\), producing regular connection matrices \(B_e\in M_N(\mathcal O(U))\) for all \(e\in E\). Evaluating at \(H_0\) against the explicit monomial normal-form functional proves linear independence of the frame over both \(\mathcal O(U)\) and \(K\). The coordinate slice \(W_{\mathrm{rat}}=\mathcal N^1(H_t,\alpha)\cap\operatorname{span}_K(\mathcal B)\subset K^N\) is therefore stable under \(\nabla_{\partial_e}v=\partial_e v+B_e\cdot v\) for every \(e\in E\).

### Two-prime \(p\)-curvature simplicity

The two-prime \(p\)-curvature simplicity criterion shows that every \(\nabla\)-stable subspace \(W\subset K^N\) is either \(0\) or \(K^N\), provided the monomial edge graph between \(\mathcal B_{\mathrm{up}}\) and \(\mathcal B_{\mathrm{lo}}\) satisfies opposite strict-growth bounds. The proof runs in four purely algebraic steps.

**1. Regular lattice and differential minor stability.** Intersecting \(W\) with \(\mathcal O(U)^N\) gives a finitely generated \(\nabla\)-stable \(\mathcal O(U)\)-submodule generated by the columns of a matrix \(P\in M_{N\times\ell}(\mathcal O(U))\) satisfying

\[
\partial_e P=P C_e-B_e P
\qquad (e\in E)
\]

for matrices \(C_e\in M_\ell(\mathcal O(U))\). By the Leibniz rule for determinants, differentiating any \(k\times k\) minor of \(P\) produces an \(\mathcal O(U)\)-linear combination of \(k\times k\) minors of \(P\), so each determinantal ideal \(I_k(P)\subset\mathcal O(U)\) is stable under every \(\partial_e\). Because \(\mathcal O(U)\) is a localization of a polynomial ring over a characteristic-zero field, it has no proper nonzero \(\partial\)-stable ideal; thus \(I_k(P)\) is either \(0\) or \((1)\). Evaluating at \(t_{\mathrm{Fermat}}\) therefore preserves rank: \(\operatorname{rank}(P|_{t_{\mathrm{Fermat}}})=\dim_K W\).

**2. Finite-type descent and \(\mathrm{ACF}_0\) transfer.** Record each frame-connection equation \(\nabla_{\partial_e}(\text{basis})=B_e(\text{basis})\) by a finite raw relation certificate in the free module \(\bigoplus_k\mathcal O(U)[z]\), and form the three zero-padded matrices \((P_0,P_{\mathrm{up}},P_{\mathrm{lo}})\) obtained from \(P_0=P|_{t_{\mathrm{Fermat}}}\) by retaining all rows, the upper block \(\mathcal B_{\mathrm{up}}\), or the lower block \(\mathcal B_{\mathrm{lo}}\). By rank–nullity on the coordinate projections of \(W_0=\operatorname{im}(P_0)\subset\mathbb C^m\oplus\mathbb C^n\), the ranks of these three matrices determine the four-entry **rank profile**

\[
\bigl(\dim\pi_{\mathrm{up}}(W_0),\ \dim\pi_{\mathrm{lo}}(W_0),\ \dim(W_0\cap V_{\mathrm{up}}),\ \dim(W_0\cap V_{\mathrm{lo}})\bigr).
\]

All coefficients of \(P,B_e,C_e\), the finite relation witnesses, and the nonzero defining minors of \((P_0,P_{\mathrm{up}},P_{\mathrm{lo}})\) lie in a finitely generated \(\mathbb Z\)-subalgebra \(S\subset\mathbb C\). By completeness of the first-order theory of algebraically closed fields of characteristic zero and Dirichlet's theorem on primes in arithmetic progressions, there exist arbitrarily large primes in both congruence classes \(p\equiv1\pmod6\) and \(q\equiv5\pmod6\) admitting ring homomorphisms \(\theta_p:S\to\overline{\mathbb F}_p\) and \(\theta_q:S\to\overline{\mathbb F}_q\) that preserve the ranks of all three matrices. The specialized subspaces \(W_p\subset\overline{\mathbb F}_p^N\) and \(W_q\subset\overline{\mathbb F}_q^N\) therefore share the same four-entry rank profile as \(W_0\).

**3. Fermat \(p\)-curvature via one-dimensional strip arithmetic.** Over a field of prime characteristic \(p>6\), the scalar Leibniz cross-terms vanish modulo \(p\), so the \(p\)-fold iterate \(\Psi_p(\partial_e)=(\nabla_{\partial_e})^p\) at \(H_0\) is linear over scalars and preserves \(W_p\). It multiplies a reduced symbol \(\langle z^a,k\rangle\) by \((-1)^p z^{pe}\) while raising the pole index by \(p\). Repeated reduction against \(\partial_i H_0=d_i z_i^{d_i-1}\) factors coordinatewise: writing \(a_i+p e_i=d_i r_i+b_i\) with \(0\le b_i<d_i\), the \(i\)-th coordinate contributes \(0\) if \(b_i=d_i-1\) (since the remaining pole index is at least \(1\)) and otherwise

\[
\frac{1}{d_i^{r_i}}\prod_{j=0}^{r_i-1}(b_i+1+d_i j)\in\mathbb F_p.
\]

For \(a_i+1<d_i<p\), this product is nonzero modulo \(p\) if and only if \(d_i\nmid a_i+1+p h\) for every \(0\le h\le e_i\). Since every \(d_i\) divides \(6\), the condition splits cleanly by the residue of the prime modulo \(6\), while \(\mathcal U_0=\mathcal U_{18}=\emptyset\) excludes reduced outputs outside the two frame degrees:

- at a **split prime** \(p\equiv1\pmod6\), one has \(p\equiv1\pmod{d_i}\), so the entry is nonzero precisely when \(a_i+e_i+1<d_i\) for all \(i\), with terminal exponent \(b=a+e\) and net pole shift \(+1\); thus \(\Psi_p(\partial_e)\) annihilates \(V_{\mathrm{lo}}\) and maps \(V_{\mathrm{up}}\to V_{\mathrm{lo}}\) by reduced multiplication \(z^a\mapsto c_{e,a}\,z^{a+e}\) (\(c_{e,a}\in\mathbb F_p^\times\));
- at an **inert prime** \(q\equiv5\pmod6\), one has \(q\equiv-1\pmod{d_i}\), so the entry is nonzero precisely when \(e_i\le a_i\) for all \(i\), with terminal exponent \(b=a-e\) and net pole shift \(-1\); thus \(\Psi_q(\partial_e)\) annihilates \(V_{\mathrm{up}}\) and maps \(V_{\mathrm{lo}}\to V_{\mathrm{up}}\) by exact division \(z^a\mapsto c'_{e,a}\,z^{a-e}\) (\(c'_{e,a}\in\mathbb F_q^\times\)).

**4. Non-split strict-growth dichotomy.** Stability of \(W_p\) under the forward operators \(F_e=\Psi_p(\partial_e)|_{V_{\mathrm{up}}}\) forces \(F_e(\pi_{\mathrm{up}}(W_p))\subset W_p\cap V_{\mathrm{lo}}\), while stability of \(W_q\) under the reverse operators \(G_e=\Psi_q(\partial_e)|_{V_{\mathrm{lo}}}\) forces \(G_e(\pi_{\mathrm{lo}}(W_q))\subset W_q\cap V_{\mathrm{up}}\). Each \(F_e\) and \(G_e\) is strictly order-preserving in the lexicographic order on exponents, so pivot counting as in [Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors) bounds the image dimensions by the neighborhood sizes \(|N_{\mathrm{fwd}}(S)|\) and \(|N_{\mathrm{rev}}(T)|\) in the bipartite monomial graph joining \(a\in\mathcal B_{\mathrm{up}}\) to \(a+e\in\mathcal B_{\mathrm{lo}}\).

In a symmetric frame with \(m=n\) (such as the \((33,33)\) order-three weighted threefold of [Chapter 3D, §3D.4](03d-hodge-loci.md#3d4-order-three-weighted-sextics)), the condition \(|N(S)|>|S|\) on nonempty proper subsets yields \(\dim(W_q\cap V_{\mathrm{up}})>\dim\pi_{\mathrm{lo}}(W_q)\) whenever \(0<\dim\pi_{\mathrm{lo}}(W_q)<n\) (and analogously \(\dim(W_p\cap V_{\mathrm{lo}})>\dim\pi_{\mathrm{up}}(W_p)\) whenever \(0<\dim\pi_{\mathrm{up}}(W_p)<n\)), contradicting the shared rank profile unless \(W_p=W_q=0\) or both are full. The same argument handles asymmetric twisted frames of ratio \(2:1\) (such as the \((32,16)\) \(\sigma\)-odd four-variable cyclic-cover frame with \(\alpha=5/3\)): if a \(2\)-to-\(1\) fiber partition \(\pi:\mathcal B_{\mathrm{up}}\to\mathcal B_{\mathrm{lo}}\) with two edge sections \(\mu_1,\mu_2\) certifies \(|N_{\mathrm{fwd}}(S)|\ge\lceil|S|/2\rceil\) for all \(S\subset\mathcal B_{\mathrm{up}}\), and a third edge map \(\tau:\mathcal B_{\mathrm{lo}}\to\mathcal B_{\mathrm{up}}\) for which \(\pi\circ\tau\) is a single \(n\)-cycle certifies \(|N_{\mathrm{rev}}(T)|>2|T|\) for all nonempty proper \(T\subset\mathcal B_{\mathrm{lo}}\), then whenever \(0<\dim\pi_{\mathrm{lo}}(W_q)<n\) the shared rank profile gives

\[
2\dim\pi_{\mathrm{lo}}(W_q)
<\dim(W_q\cap V_{\mathrm{up}})
=\dim(W_p\cap V_{\mathrm{up}})
\le\dim\pi_{\mathrm{up}}(W_p)
\le 2\dim(W_p\cap V_{\mathrm{lo}})
\le 2\dim\pi_{\mathrm{lo}}(W_p),
\]

a contradiction since \(\dim\pi_{\mathrm{lo}}(W_p)=\dim\pi_{\mathrm{lo}}(W_q)\).

Consequently \(W\in\{0,K^N\}\). Applying this dichotomy to \(W=W_{\mathrm{rat}}\) reduces the existence of generic rational primitives across the entire sector to exhibiting a **single nonzero element** of \(W_{\mathrm{rat}}\). Once \(W_{\mathrm{rat}}=K^N\), every basis symbol lies in \(\operatorname{im}\mathcal D_{H_t}\), and higher-pole numerators follow by coefficient differentiation as in [Chapter 4, §4.5](04-known-locus-and-frontier.md#45-coefficient-variation-and-pole-order).

### Specialization and algebraic homogenization

Once \(W_{\mathrm{rat}}=K^N\) gives a generic element of \(\mathcal N^1(H_t,\alpha)\), restricting along a line \(H(s)=H_{\mathrm{target}}+s\cdot H'\) off the generic denominator and applying the [unconditional singular specialization theorem of Chapter 1](01-certificates.md#kummer-twisted-de-rham-realization-and-unconditional-specialization) immediately yields a rational primitive \(W_0\in\mathbb C(z)^r\) solving \(\mathcal D_{H_{\mathrm{target}},\alpha}(W_0)=A\) for every nonzero \(H_{\mathrm{target}}\ne0\), with no smoothness assumption on \(H_{\mathrm{target}}\).

When \(H_{\mathrm{target}}\) and \(A\) are homogeneous, substituting \(z\mapsto u\cdot z\) and extracting the required homogeneous Taylor coefficient via a polynomial derivative recursion yields a homogeneous rational core primitive of the exact degree required by the [cyclic suspension of Chapter 2, §2.8](02-explicit-constructions.md#suspending-a-weighted-core-primitive). On a separated sextic \(F=H_{\mathrm{target}}(x)+B(v_0,v_1)\), pure monicity in the binary coordinates proves coprimality of the suspended denominator with \(F\) directly, producing an ambient fourfold certificate with no smoothness assumption on \(H_{\mathrm{target}}\) in the specialization step.

### Parallel tracks: classical Hodge theory and algebraic formalization

Each non-elementary step in the geometric proof of §§3B.1–3B.10 has a general scheme-level or pure-algebraic replacement suited to formal verification over any characteristic-zero field \(K\). The table below summarizes the correspondence; the general finite-cover algebraic de Rham, purity, and Künneth library is formalized in [`CechDeRham`](../formal/lean/HodgeComputer/Constructions/CechDeRham/README.md).

| Proof stage | Classical Hodge-theoretic track | Concrete algebraic formalization track |
| --- | --- | --- |
| Cohomology with supports and excision | Derived sheaf cohomology \(R\Gamma_Z(X,\Omega^\bullet_X)\), injective resolutions, and Grothendieck duality | Finite-affine-cover Čech–de Rham bicomplexes \(\operatorname{Tot}(\check C^\bullet(\mathcal U,\Omega^\bullet_{X/K}))\), cover-independent mapping-fiber supported cohomology \(H^n_{X\setminus U}(X)\), octahedral fiber triangles, Zariski excision, and finite-cover Mayer–Vietoris ([`CechDeRham`](../formal/lean/HodgeComputer/Constructions/CechDeRham/README.md)) |
| Local and product purity | Analytic tubular neighborhoods, formal completion, and the Cohen structure theorem | Permutable-regular local purity (\(H^n_{V\setminus\bigcup D(t_i)}(V)=0\) for \(n<2c\) when \((t_1,\ldots,t_c)\) is permutably regular and \(dt_1,\ldots,dt_c\) extend to a free \(\Omega^1\)-basis), closed-triple stratification vanishing, and Künneth product purity (\(H^n_{(X\setminus U)\times(Y\setminus V)}(X\times_K Y)=0\) for \(n<a+b\)) ([`CechDeRham`](../formal/lean/HodgeComputer/Constructions/CechDeRham/README.md)) |
| Cycle-class extraction from correspondences | Transcendental Poincaré duality, Hodge polarization adjoints, and resolution of singularities (§3B.6) | Scheme-level Künneth isomorphism \(H^n_{\mathrm{dR}}(X\times_K Y)\cong\bigoplus_{p+q=n}H^p_{\mathrm{dR}}(X)\otimes_K H^q_{\mathrm{dR}}(Y)\), cup-product compatibility, slant pushforward, eigenspace collapse, and dual-functional extraction (`exists_ker_ne_zero_of_tensor_vanish`) ([`CechDeRham`](../formal/lean/HodgeComputer/Constructions/CechDeRham/README.md)) |
| Sector propagation and specialization | Real variation of Hodge structure, complex-conjugation strict growth ([§4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors)), and proper relative flag Hilbert schemes (§3B.6, [§3.6](03-geometric-support.md#36-supported-projectors-in-families)) | Two-prime \(p\)-curvature simplicity on normalized twisted pole symbols (above) and unconditional \(\nabla_s^m\) line specialization with algebraic homogenization |

Three features make the algebraic track modular across families. First, defining supported cohomology directly as the cohomology of the restriction mapping fiber \(\operatorname{Fib}(C^\bullet(\mathcal U)\to C^\bullet(\mathcal U|_U))\) avoids derived categories and injective resolutions while retaining cover independence, exact pair sequences, Zariski excision, and Mayer–Vietoris by elementary homological algebra. Second, permutable-regular local purity proves codimension-\(c\) vanishing \(H^n_{V\setminus U}(V)=0\) (\(n<2c\)) directly on each affine chart via an explicit quasi-isomorphism to the algebraic Čech–de Rham total complex of the \(t_i\)-localizations, bypassing formal completion; paired with Künneth product purity and finite-cover Mayer–Vietoris, it removes high-codimension singular or bad loci globally. Third, once a correspondence supplies a nonzero class in \(H^n_{\mathrm{dR}}(C\times_K X)\) that vanishes on \(C\times_K(X\setminus D)\), eigenspace collapse isolates a single Künneth summand \(t\in H^{n-q_0}_{\mathrm{dR}}(C)\otimes_K H^{q_0}_{\mathrm{dR}}(X)^\chi\) annihilated by \(\mathrm{id}\otimes r\), where \(r\) is restriction to \(X\setminus D\). Contracting \(t\) against a dual coordinate functional on \(H^{n-q_0}_{\mathrm{dR}}(C)\) yields a nonzero global class \(w\in\ker r\subset H^{q_0}_{\mathrm{dR}}(X)^\chi\) supported on \(D\) (`exists_ker_ne_zero_of_tensor_vanish`) without invoking Poincaré duality, polarizations, or resolution of singularities. Feeding this single nonzero supported class into two-prime \(p\)-curvature simplicity fills the entire generic frame \(W_{\mathrm{rat}}=K^N\), and \(\nabla_s^m\) specialization delivers explicit certificates at every target member of the family.

## 3B.13 Double octic threefolds, matrix factorizations, and deck-involution descent

Even when a sextic fourfold admits no low-age finite quotient, no block-splitting reflection, and no paired-sign involution acting nontrivially on a target sector, a finite subgroup quotient can introduce a **new deck involution** outside the linear symmetry group. Combining that deck involution with an anti-invariant linear symmetry descends the fourfold to a pencil of double octic threefolds whose anti-invariant middle cohomology is purely of level one and is supported unconditionally—both geometrically by a moving curve and purely algebraically by a \(4\times4\) scalar-square matrix factorization together with mod-\(8\) two-prime propagation.

### Dihedral quotients, deck-involution descent, and squared-Jacobian pullback

Suppose a smooth sextic fourfold \(X=V(F)\subset\mathbb P^5\) carries symmetries \(g,j,\tau\) preserving \(F\) such that \(r=g^2\) has order four, \(j^2=1\), \(jgj=g^{-1}\), and \(G=\langle r,j\rangle\cong D_4\) fixes the residue class \(\alpha=\operatorname{Res}_X(A\Omega/F^2)\) while \(g\) negates \(\alpha\) and \(\tau\) fixes \(\alpha\). In an eigenbasis \((a,x_+,x_-\mid b,y_+,y_-)\) of \(r\) with weights \((0,+1,-1\mid 0,+1,-1)\) where \(j\) exchanges the \(\pm\) eigenspaces and negates \(a,b\), invariance under \(r\) decomposes the sextic by angular weight into three pieces:

\[
F=F_0^\circ+F_++F_-\qquad(\text{weights }0,+4,-4),
\]

with \(j\) exchanging \(F_+\) and \(F_-\). Setting \(u=c'x_+x_-\), \(v=c'y_+y_-\), \(w=c(x_+y_-+x_-y_+)\), and \(m=c(x_+y_--x_-y_+)\) (so \(m^2=w^2-2uv\)), the equation \(F=0\) is quadratic in the weight-four coordinate \(l^4\), and the \(G\)-invariant element \(Z=m(F_+-F_-)\) of weight eight satisfies

\[
Z^2=(w^2-2uv)\,C_{12}(a,b,u,v,w),
\qquad C_{12}=(F_0^\circ)^2-4F_+F_-,
\]

giving a birational model of \(X/G\) as a double cover of a rational weighted projective space \(\mathbb P(1,1,2,2,2)\). Because the base is rational, the **deck involution** \(\delta:Z\mapsto-Z\) acts by \(-1\) on the descended class modulo divisor support, even though \(\delta\) does not arise from any linear automorphism of \(\mathbb P^5\).

Since \(g\) also acts by \(-1\), the composite involution \(\delta g\) fixes the class. Introducing the rational pencil parameter \(\lambda=(u-v)/(a^2-b^2)\) and coordinates \(A_0=(a+b)^2\), \(B_0=(a-b)^2\), \(U_0=u+v\), \(W_0=w\), the second quotient \((X/G)/\langle\delta g\rangle\) fibers over \(\mathbb A^1_\lambda\) as a pencil of **double octic threefolds**

\[
T_\lambda:\quad Z^2=H_\lambda(x,y,u,v)\subset\mathbb P(1,1,1,1,4),
\qquad
\beta=\delta\tau:(x,y,u,v,Z)\longmapsto(x,y,-u,-v,Z),
\]

where each branch octic \(H_\lambda\) is \(\beta\)-even and the target residue lands in the \(\beta\)-anti-invariant cohomology \(H^3(T_\lambda)^-\).

For formalization, the quotient geometry collapses to a purely algebraic Piola pullback criterion. Let \(F,A\in\mathbb C[z_0,\ldots,z_5]_6\) with \(F\) prime, and let \(U=(s,\lambda,p_0,p_1,p_2,p_3)\) be six rational functions in \(\mathbb C(z)\) regular at \((F)\) with \(s=F\) and Jacobian determinant \(j=\det(\partial U/\partial z)\) a unit in \(\mathcal O_{(F)}\). Writing \(k=\mathbb C(\lambda)\), suppose the tangent derivations of \(J^{-1}\) embed \(k(p)\hookrightarrow\mathcal O_{(F)}\) compatibly with spatial differentiation, and suppose there exist a \(\beta\)-even octic \(H\in k[p]_8^+\), a \(\beta\)-odd octic \(G\in k[p]_8^-\), and \(r_0,s_0\in\mathcal O_{(F)}\) such that

\[
j^2=H+F\,r_0,\qquad A\,r_0+2G=F\,s_0.
\]

If \(w=(w_0,w_1,w_2,w_3)\in k(p)^4\) satisfies the four-variable **twisted-divergence equation**

\[
\mathcal D_H(w):=\sum_{i=0}^3\left(\partial_i w_i-\frac{\partial_i H}{2H}\,w_i\right)=-\frac{G}{H},
\]

then the pulled-back vector field \(b=J^{-1}(A,0,w)\in\mathcal O_{(F)}^6\) satisfies \(b(F)=A\) and, by the Piola identity \(2j^2\operatorname{div}_z b=2j^2\operatorname{div}_U(A,0,w)-(A,0,w)(j^2)\),

\[
2j^2\operatorname{div}_z b
=F\bigl(2r_0\operatorname{div}_U(A,0,w)-(A,0,w)(r_0)-s_0\bigr)\in F\,\mathcal O_{(F)}.
\]

Clearing common denominators outside \((F)\) and homogenizing via [`HomogeneousCertificate`](../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) yields `HodgeComputer.HasCertificate F 1 A`. The same angular weight reduction extends the lift to every pole order \(q\ge1\): on any smooth member \(X_t\), weights exceeding \(4q\) in a \(j,g\)-invariant, \(\tau\)-odd form of degree \(6q\) lie in the ideal of the restricted binary quintic partials on the plus-weight line (socle degree eight), allowing downward weight reduction to \(|4k|\le4q\) before descending to the double-octic equation at pole order \(q\).

### Moving curves and matching irreducibility on double octics

Fix four variables \(p=(x,y,u,v)\) with the sign involution \(\beta(x,y,u,v)=(x,y,-u,-v)\), and write \(S_m^\pm\) for the \(\beta\)-eigenspaces of degree-\(m\) forms. Over the open set \(\mathcal F\subset S_8^+\) of smooth branch surfaces, the double octic threefold \(T_f=\{\zeta^2+f=0\}\subset\mathbb P(1,1,1,1,4)\) has trivial canonical bundle and \(\beta\)-invariant volume form. Passing to the finite quotient \(w\mapsto iw\) (\(\zeta=w^4\)) of the octic threefold \(w^8+f=0\subset\mathbb P^4\), Griffiths residues at the Fermat member \(f_0=\sum_i x_i^8\) show that \(H^3(T_f)^-\) has Hodge numbers **\((0,72,72,0)\)**—purely of level one—with \((2,1)\) and \((1,2)\) bases indexed by the \(72\)-element sets

\[
I_j=\{a\in\{0,\ldots,6\}^4:\ |a|=8j,\ a_2+a_3\text{ odd}\}\qquad(j=1,2),
\]

identified by complementation \(u=\mathbf 6-b\) (\(a+u\le\mathbf 6\) iff \(a\le b\) componentwise).

**Matching strict-growth lemma.** On two copies of \(I_1\) joined whenever \(a+u\le\mathbf 6\), every nonempty proper subset \(S\subset I_1\) satisfies \(|N(S)|>|S|\).

*Proof.* Every vertex \(u\in I_1\) splits into two pairs \((u_0,u_1)\) and \((u_2,u_3)\) of odd sums \((1,7)\) or \((3,5)\) in either order. Define an involution \(M:I_1\to I_1\) by replacing each pair with the entries of the other pair arranged larger-against-smaller. In both sum cases the smaller entries are at most \((0,3)\) or \((1,2)\), giving \(u+M(u)\le\mathbf 6\), so \(M\) is a perfect matching. The \(16\) vertices \(C=\{u\in I_1:u_i\le3\}\) form a complete bipartite block preserved by \(M\), and every \(u\in I_1\) has a neighbor in \(C\) (assign sum \(3\) opposite the larger pair and sum \(5\) opposite the smaller pair within capacities \(\min(3,6-u_i)\)). If \(N(S)=M(S)\) with \(S\neq\emptyset\), then \(N(S)\) meets \(C\), hence \(S\) meets \(C\), hence \(C\subset N(S)=M(S)\), hence \(C\subset S\), forcing \(N(S)=I_1\) and \(S=I_1\). ∎

Because the polarized infinitesimal period pairing \(H_d(a,u)\) at Fermat is nonzero precisely when \(a+u+d=\mathbf 6\), lexicographic leading-index elimination and Zariski closure of orthogonal Grassmannians imply that \(H^3(T_f)^-\) has **no proper nonzero rational subvariation** over any nonempty Zariski open of \(\mathcal F\).

To produce one nonzero correspondence class, parameterize even octics by the surjective polynomial map

\[
Y=(a,b,c,h,k)^{\mathsf T}\in S_4^-\times S_4^+\times S_4^+\times S_2^+\times S_6^+,
\qquad f=-a^2+bc+hk.
\]

For general \(Y\) with \(f\in\mathcal F\), the complete-intersection curve \(C=\{\zeta-a=b=h=0\}\subset T_f\) is smooth and connected, and the Artinian complete intersection \(R=\mathbb C[p]/(h,a,b,c)\) has odd socle degree ten. Choosing a nonzero socle functional \(\ell:R_{10}\to\mathbb C\), the pairing \((L,\sigma)\mapsto\ell(kL\sigma)\) on \(R_2^+\times R_2^-\) (dimensions \(5\) and \(4\)) has generic rank \(4\); thus the presentation map is submersive and a nonzero \(L\) in its left kernel lifts to a vertical tangent motion \(\dot h=L\) at fixed \(f\). In the normal sequence \(0\to N_{C/T_f}\to\mathcal O_C(4)\oplus\mathcal O_C(4)\oplus\mathcal O_C(2)\xrightarrow{(2a,c,k)}\mathcal O_C(8)\to0\), the Kodaira–Spencer pairing against \(A\in S_8^-\) reduces on the cover \(\{a\neq0\},\{c\neq0\}\) to the Čech class \([AL/(2ac)]\in H^1(C,K_C)\), which is nonzero whenever \(\ell(AL)\neq0\). Slicing the parameter space to a family of parameter curves \(L_f\) gives a nonzero rational correspondence \(H^1(L_f,\mathbb Q)(-1)\to H^3(T_f,\mathbb Q)^-\), which is therefore surjective by irreducibility.

### Moving matrix factorizations and the universal seed theorem

All purely algebraic seed constructions in this book—square Clifford factorizations on double octics, rectangular Koszul factorizations on cubic covers, and polynomial-vector-field presentations on Weierstrass pencils—are instances of one boundary-bulk Chern character mechanism.

**Definition (Moving matrix factorization and relative boundary-bulk Chern character).** Let \(H\in K[z_1,\ldots,z_r]\) be a polynomial over a field \(K\) of characteristic zero equipped with \(r\) commuting spatial \(K\)-derivations \(v_1,\ldots,v_r\), and let \(I\triangleleft K[z]\) be an ideal containing \(v_1(H),\ldots,v_r(H)\) with \(\sqrt{I}=(z_1,\ldots,z_r)\). A **moving matrix factorization** of \(H\) consists of a transcendence-degree-one extension \(L/K\) with nonzero \(K\)-derivation \(d:L\to L\) together with a \(\mathbb Z/2\)-graded matrix factorization \((P,Q)\) of \(H\) over \(L[z]\)—that is, matrices \(P\in M_{m\times n}(L[z])\), \(Q\in M_{n\times m}(L[z])\) satisfying \(P\cdot Q=H\cdot I_m\) and \(Q\cdot P=H\cdot I_n\) (specializing to a symmetric square factorization \(B^2=\pm H\cdot I_N\) when \(m=n=N\) and \(P=\pm Q=B\)). Its **relative boundary-bulk Chern character** is the alternating \((r+1)\)-fold supertrace
\[
\operatorname{ch}_{\mathrm{MF}}(P,Q;\,v_1,\ldots,v_r,d)\;:=\;\operatorname{str}\!\bigl(\text{alternating product of }v_1,\ldots,v_r,d\text{ applied to }(P,Q)\bigr)\;\in\;L[z]
\]
(for a symmetric square factorization in four variables, the trace \(\operatorname{tr}(v_1 B\cdot v_2 B\cdot v_3 B\cdot v_4 B\cdot d B)\); for a rectangular pair \((P,Q)\) in five variables, \(\operatorname{str}_6(v_1,\ldots,v_5,d)\)).

**Universal matrix-factorization seed theorem.** Let \((L/K,d,P,Q)\) be a moving matrix factorization of \(H\) relative to \((v_1,\ldots,v_r)\) and \(I\) as above (for \(r=4\) symmetric square or \(r=5\) rectangular Koszul pairs). If \(\operatorname{ch}_{\mathrm{MF}}(P,Q;\,v_1,\ldots,v_r,d)\notin I\cdot L[z]\), then no nonzero \(K\)-basis coordinate of \(\operatorname{ch}_{\mathrm{MF}}\bmod I\) lies in \(d(L)\). Consequently, there exists a \(K\)-linear functional \(m:L\to K\) annihilating \(d(L)\) such that \(P_0=m(\operatorname{ch}_{\mathrm{MF}})\notin I\); paired with an \(H\)-preserving polynomial homotopy, this yields a nonzero seed element in the algebraic coniveau kernel \(\mathcal N^1(H,\alpha)\).

*Proof mechanism (regular local syzygies at infinity).* Differentiating \(P\cdot Q=H\cdot I_m\) and \(Q\cdot P=H\cdot I_n\) makes the supertrace invariant under basis change modulo \(I\) and additive on block upper-triangular extensions. If a nonzero \(K\)-basis coordinate equaled \(d(g)\) for \(g\in L\), then \(g\) is transcendental over \(K\) with \(r_0=[L:K(g)]<\infty\); setting \(\delta=(g/d(g))\cdot d=-u\cdot d/du\) (\(u=1/g\)) and restricting scalars from \(L\) to \(K(g)\) produces a matrix factorization over \(A'=K(u)[z]_{(z)}\) whose invariant has a simple pole \(r_0/u\) at \(u=0\). Over \(A=K[u,z]_{(u,z)}\), taking \(r+1\) successive free covers over the hypersurface algebra \(E=A[w]/(w^2-H)\) (or graded pair covers in the rectangular case) kills the invariant on each free cover, negates it across each short exact sequence, and by reduction modulo the regular sequence \((u,z_1,\ldots,z_r)\) plus Nakayama's lemma forces the \((r+1)\)-st syzygy to be free over \(A\)—making its invariant regular at \(u=0\), contradicting the simple pole \(r_0/u\). ∎

This universal obstruction is formalized for symmetric four-variable Clifford factorizations with arbitrary compatible polynomial vector fields `Euler.Fields` in [`DoubleOctic`](../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) (`Separation.separate_fields`) and for five-variable rectangular Koszul pairs in [`KoszulTrace`](../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md) (`GradedNonexact.separate6`). Conversely, when a candidate moving presentation fails (as when Koszul homology forces \(\operatorname{ch}_{\mathrm{MF}}\in I\cdot L[z]\)), the theorem pinpoints the exact algebraic obstruction.

### Scalar-square matrix factorizations and mod-8 two-prime propagation

Specializing the universal seed theorem to the moving quadratic presentation \(f=-a^2+b\cdot c+h\cdot k\) yields a purely algebraic, fully formalizable proof of twisted-divergence exactness over any characteristic-zero field \(k\), with no Hodge theory, smoothness, or squarefreeness assumptions on the target octic \(H\).

**Theorem (Double-octic twisted divergence).** Over any characteristic-zero field \(k\), for every nonzero \(\beta\)-even octic \(H\in k[x_0,x_1,x_2,x_3]_8^+\), every integer \(q\ge1\), and every \(\beta\)-odd form \(A\in k[x_0,x_1,x_2,x_3]_{8q}^-\), there exists a rational vector field \(w\in k(x_0,x_1,x_2,x_3)^4\) with components homogeneous of degree one satisfying

\[
\mathcal D_{H,1/2}(w)=\sum_{i=0}^3\left(\partial_i w_i-\frac{\partial_i H}{2\cdot H}\cdot w_i\right)=-\frac{A}{H^q}.
\]

*Algebraic proof in three steps (formalized in [`DoubleOctic`](../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) and [`TwistedDeRham`](../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md)).*

1. **Moving Clifford factorization and relative Chern character.** Let \(K=\mathbb Q(t_e:e\in E)\) be the function field of the \(85\)-dimensional space of even octics with universal octic \(f=\tfrac18\sum_i x_i^8+\sum_{e\in E}t_e\cdot x^e\) and gradient ideal \(J_f=(\partial_0 f,\ldots,\partial_3 f)\). The \(104\)-parameter presentation \(Y=(a,b,c,h,k)^{\mathsf T}\mapsto -a^2+b\cdot c+h\cdot k\) has surjective differential (verified at \((y^3v,u^4,y^4+v^4,x^2,u^2v^4+y^2uv^3+xyu^3v)\)) and \(19\)-dimensional kernel; \(18\) skew relations leave a one-dimensional vertical slice \(L/K\) with nonzero derivation \(\partial\) and \(\det(\partial_0 Y,\ldots,\partial_3 Y,\partial Y)\not\equiv0\pmod{J_f}\). Encoding \(Y\) as the \(4\times4\) Clifford matrix
   \[
   B(Y)=\begin{pmatrix}
   a&0&b&h\\
   0&a&-k&c\\
   -c&h&-a&0\\
   -k&-b&0&-a
   \end{pmatrix}
   \]
   gives \(B(Y)^2=-f\cdot I_4\) and \(\operatorname{ch}_{\mathrm{MF}}(B;\partial_0,\ldots,\partial_3,\partial)=\operatorname{tr}(B_{x_0}B_{x_1}B_{x_2}B_{x_3}\partial B)=\det(\partial_0 Y,\ldots,\partial_3 Y,\partial Y)\notin J_f\cdot L[x]\).

2. **Separation and homotopy seed relation.** By the universal matrix-factorization seed theorem above, there is a \(K\)-linear functional \(\ell:L\to K\) killing \(\partial L\) with \(P_0=\ell(\operatorname{ch}_{\mathrm{MF}})\notin J_f\). Using generic coprimality \(U_0\cdot h+V_0\cdot b=1\) in \(L\otimes_K K(\mathbf x)\), deform \(Y\) along the \(f\)-preserving polynomial path
   \[
   Y_s=\bigl(s\cdot a,\ b,\ c+(s^2-1)\cdot a^2\cdot V_0,\ h,\ k+(s^2-1)\cdot a^2\cdot U_0\bigr)^{\mathsf T}.
   \]
   Writing \(C_j(s)\) for \(\det(D_0 Y_s,\ldots,D_4 Y_s)\) with column \(j\) replaced by \(\partial_s Y_s\) gives \(\partial_s R_s=\sum_{j=0}^4 D_j C_j(s)\) and \(\sum_{j=0}^3 C_j(s)\cdot\partial_j f=0\). Integrating \(s\in[0,1]\) polynomially and applying \(\ell\) kills the \(\partial\)-term and produces a rational tangent field \(T_0\) with \(\operatorname{div}T_0=P_0\) and \(T_0(f)=0\), hence a nonzero seed element \(\mathcal D_{f,1/2}(T_0/f^2)=P_0/f^2\) in \(\mathcal N^1(f,1/2)\).

3. **Mod-\(8\) two-prime propagation and unconditional specialization.** Applying §3B.12 at twist \(\alpha=1/2\) over the \(144\)-element frame \(I_1\sqcup I_2\) (degrees \(8\) and \(16\), \(72\) monomials each), primes \(p\equiv1\pmod8\) give forward shifts \(a\mapsto a+e\) from \(V_1\to V_2\) and primes \(p\equiv7\pmod8\) give reverse shifts \(a\mapsto a-e\) from \(V_2\to V_1\). Combined with the matching strict-growth lemma, the coniveau \(\mathcal D\)-submodule \(W_{\mathrm{rat}}\) is either \(0\) or \(K^{144}\); step 2 excludes \(0\), proving exactness generically for every pole order \(q\ge1\). The [unconditional singular specialization theorem of Chapter 1](01-certificates.md#kummer-twisted-de-rham-realization-and-unconditional-specialization) then descends the primitive to **every nonzero even octic \(H\)**, including reducible or singular targets. ∎

The worked formal realization of this theory is [`klein-conjugate-invariant`](../data/klein-conjugate-invariant/solution.md), where the dihedral \(D_4\) quotient and deck involution \(\delta\) inside \(\mathrm{PGL}_2(\mathbb F_7)\times\langle\tau\rangle\) form a level-dropping Kummer descent reducing the \((3,3,3)\) sector of the Klein sextic pencil (with Zariski-dense \(\mathrm{SO}(6,3)\) monodromy and terminal Kodaira-dimension-\(0\) quotient \(X_5/\tau\)) directly to this double-octic theorem; the reusable library lives in [`DoubleOctic`](../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) and [`TwistedDeRham`](../formal/lean/HodgeComputer/Constructions/TwistedDeRham/README.md).

### Six-factor Koszul matrix factorizations and cubic-cover projection

In five spatial variables, the universal matrix-factorization seed theorem specializes to rectangular graded Koszul pairs \((P,Q)\) with \(P\cdot Q=Q\cdot P=f\cdot I_4\) on \(\Lambda^{\mathrm{even}/\mathrm{odd}}(\mathbb Z^3)\) for the split quadratic form \(q(Y)=y_0\cdot y_1+y_2\cdot y_3+y_4\cdot y_5\) (formalized in [`KoszulTrace`](../formal/lean/HodgeComputer/Constructions/KoszulTrace/README.md)). Its four-factor supertrace vanishes identically, and its six-factor relative boundary-bulk Chern character satisfies
\[
\operatorname{ch}_{\mathrm{MF}}(P,Q;\,D)=\operatorname{str}_6(D Y):=\operatorname{tr}\bigl(Q(D_0 Y)\cdots P(D_5 Y)\bigr)-\operatorname{tr}\bigl(P(D_0 Y)\cdots Q(D_5 Y)\bigr)=\det(D Y).
\]
Applying `KoszulTrace.GradedNonexact.separate6` over \(A=K[t,x_0,\ldots,x_4]_{(t,x)}\) produces a \(d\)-annihilating projection \(m:L\to K\) with \(m(\det J(Y))\notin I\).

On the five-variable cyclic cubic cover \(f=u^3+H(x_0,x_1,y_0,y_1)\) of §3B.1, the norm-contact presentation \(H=Q_1^3+Q_2 g_2+A^2-B^2\) puts \(f=q(Y_6)\) directly with \(Y_6=(u+Q_1,\ u^2-uQ_1+Q_1^2,\ Q_2,\ g_2,\ A+B,\ A-B)\). Its \(6\times6\) Jacobian determinant \(R=\det J(Y_6)\) has \(u\)-degree at most \(1\) and satisfies \(R|_{u=0}=-3\det J(Z_5)\) for \(Z_5=(Q_1^2,Q_2,g_2,A,B)\), so Koszul detection modulo \(J_H\) and `separate6` modulo \(J_H+(u)\) produce \(P_0=m(R)|_{u=0}\notin J_H\). Running the six-variable constant-\((u^3+H)\) polynomial homotopy yields a tangent current \((T_0,\ldots,T_3,T_u)\in K(x)[u]^5\) with \(\sum_i\partial_i T_i+\partial_u T_u=m(R)\) and \(\sum_i (\partial_i H)T_i+3u^2T_u=0\), and the exact finite rational \(u\)-projection

\[
w_i:=2\sum_{m\ge0} f_m\,[u^{3m}]T_i\,H^{m-1},
\qquad
f_0=\frac{5}{9},
\quad
f_{m+1}=\frac{3m+1}{5-3m}f_m,
\]

cancels every \([u^{3j+1}]T_u\) coefficient identically and delivers the four-variable twisted-divergence relation \(\sum_i\partial_i w_i-\frac{5}{3H}\sum_i(\partial_i H)w_i=\frac{10}{9}P_0 H^{-1}\) with \(P_0\notin J_H\). Paired with the two-prime \(p\)-curvature simplicity and \(\nabla_s^m\) specialization of §3B.12, this provides a completely self-contained algebraic proof of the weighted-threefold certificate for [`four-plus-two-residual`](../data/four-plus-two-residual/solution.md) without invoking Čech–de Rham cohomology, purity, or Künneth decompositions.
