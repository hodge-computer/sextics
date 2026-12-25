# 4. Families, representations and deformation

[Previous: Hodge loci of surface sections](03d-hodge-loci.md) · [Contents](README.md) · [Next: computation](05-computation.md)

A support theorem can cover a large family of equations yet apply to only one representation in cohomology. We compare the dimensions of the families and their supported sectors, and show how a single supported class can propagate under variation of the coefficients. After examining the limitations of the quotient and extension methods we test individual classes by projection from a line on an arbitrary smooth sextic and by a genus-four fibration for even equations.

## 4.1 Coefficient spaces, Hodge structures and orbit dimensions

Write \(S=\mathbb C[X_{0},X_{1},X_{2},Y_{0},Y_{1},Y_{2}]\) and let \(\pm \) indicate total \(Y\)-parity. Counting by \(Y\)-degree gives

\[
\begin{gathered}
\operatorname{dim} S_{6}^{+} = 28+90+90+28 = 236,\\
\operatorname{dim} S_{6}^{-} = 63+100+63 = 226.
\end{gathered}
\]

Indeed, the summand of \(Y\)-degree \(j\) has dimension \(\binom{8-j}{2}\binom{j+2}{2}\). Hence the parameter space of even sextics is \(\mathbb P^{235}\). For smooth \(F\) its six quintic partial derivatives form a regular sequence: their affine common zero is only the origin, and a homogeneous system of parameters in a polynomial ring is regular. The Koszul resolution, with three even and three odd generators, gives the Hilbert and trace series

\[
\begin{gathered}
H(t) = (1+t+t^{2}+t^{3}+t^{4})^{6},\\
\Theta (t) = (1+t^{2}+t^{4}+t^{6}+t^{8})^{3},\\
\operatorname{dim} (R_F)_d^\pm  = ([t^{d}]H \pm  [t^{d}]\Theta )/2,\\
R_F = S/J(F).
\end{gathered}
\]

For example, the trace follows by dividing \((1-t^{5})^{3}(1+t^{5})^{3}\) by \((1-t)^{3}(1+t)^{3}\). Griffiths' residue identification from Chapter 1B therefore gives primitive invariant Hodge numbers \((208,866,208)\), in types \((3,1),(2,2),(1,3)\). In degree six, the same calculation is \(226-18=208\): the odd Jacobian directions are \(Y_{j}F_{X_{i}}\) and \(X_{i}F_{Y_{j}}\), and there are no linear syzygies among the quintic partials. The ambient \(h^{2}\) adds one algebraic middle direction.

Let \(G=GL_{3}(X)\times GL_{3}(Y)\), of dimension eighteen. For a linear coefficient family \(V\) preserved by a connected subgroup \(H\subset G\), the image of \(G\times V\to S_{6}\) has dimension at most \(\operatorname{dim} V+18-\operatorname{dim} H\): the action of \(H\) on the source, \((g,F)\mapsto(gh^{-1},hF)\), supplies fibres of dimension \(\operatorname{dim} H\). A matching differential rank at any point proves equality. At the Fermat member \(F_{0}=\sum Z_{i}^{6}\) the eighteen orbit derivatives are the distinct monomials \(6\cdot Z_{i}^{5}\cdot Z_{j}\), with \(i,j\) in the same parity block. Thus, for a monomial coefficient family containing \(F_{0}\), counting those derivatives outside \(V\) proves the required lower bound without a generic-rank assumption.

The same eighteen independent derivatives give affine orbit dimension eighteen at \(F_{0}\) and generically on each family below. Projectivization removes the common scalar direction, so the generic projective orbit has dimension seventeen. The equation-locus dimensions below include all block coordinate changes; their rational quotient dimensions are seventeen smaller. In particular, the ambient quotient has dimension 218.

Each family in the following table has \(H^4(X)^\tau\subset N^1H^4(X)\) throughout its smooth locus. The support mechanisms are proved in Chapters 3A–3D and §4.2 below.

| Smooth sextic family | Support mechanism | Projective equation locus | Quotient |
| --- | --- | ---: | ---: |
| \(G(X,Q_0(Y),Q_1(Y),Q_2(Y))\), or its \(X/Y\) mirror | Quadratic-net pair correspondence | 127 | 110 |
| One extra \(X\) reflection and one extra \(Y\) reflection | Fano quotients and weighted threefolds | 111 | 94 |
| Cyclic-six family of §4.2 | Deck/exchange descent | 91 | 74 |
| [Two blocks coupled through one quadratic form](03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) | Two-parameter determinant and reflection | 74 | 57 |
| Additive \(4+2\) splitting | Binary summand theorem | 60 | 43 |
| Block-sign split \(f(X)+g(Y)\) | Elliptic companions and contraction | 55 | 38 |
| Paired signs with two coordinate exchanges | Split quadric Hodge loci, paired signs and reflections | 53 | 36 |
| [Three independent cubic decks distributed across the blocks](03b-weighted-threefolds.md#3b15-a-degree-twelve-pencil-for-three-cubic-decks) | Degree-twelve pencil and finite quotients | 43 | 26 |
| [Dihedral family of §3B.13](03b-weighted-threefolds.md#dihedral-quotients-deck-involution-descent-and-squared-jacobian-pullback) | Paired signs and complementary double-octic pencils | 36 | 19 |
| Polarized split \(f(X+Y)+f(X-Y)\), with the order-three plane family | Algebraic Kuga–Satake correspondence | 24 | 7 |

The table concerns the entire invariant cohomology. For comparison, the [paired-sign sector theorem](04-known-locus-and-frontier.md#paired-signs-and-a-surface-quotient) supports a rank-118 primitive subspace in a 26-coefficient family.

The order-three family is \(f(z_0,z_1,z_2)=g_6(z_0,z_1)+z_2^3g_3(z_0,z_1)+a z_2^6\).

### Quadratic nets and recovery from the equation

Let \(N\subset S^2Y^*\) be a basepoint-free net. Its map of projective planes is finite and dominant, so the three quadratic generators are algebraically independent. For a fixed \(N\), the coefficient space is

\[
S^6X^*\oplus S^4X^*\otimes N
\oplus S^2X^*\otimes\operatorname{Sym}^2N
\oplus\operatorname{Sym}^3N,
\]

of dimension \(28+15\cdot3+6\cdot6+10=119\). These spaces form a rank-119 vector subbundle of the trivial sextic bundle over the basepoint-free open subset of \(\operatorname{Gr}(3,6)\), of dimension nine. Its projectivization has dimension \(119+9-1=127\).

This is the dimension of the image, rather than only of its presentations. On the open set where the bidegree-\((4,2)\) contraction \(S^4X\to S^2Y^*\) has rank three, its image recovers \(N\). The recovery is regular on that rank locus. Basepoint-freeness is open, and membership of the remaining coefficient pieces in \(S^2X^*\otimes\operatorname{Sym}^2N\) and \(\operatorname{Sym}^3N\) is a closed condition in quotient bundles. Thus the smooth rank-three presentation locus is a quasiprojective subvariety of \(\mathbb P^{235}\), isomorphic to the corresponding open subset of the projective bundle. Its smooth locus is nonempty by the observation in Chapter 3C. The family is already \(G\)-stable, and its quotient dimension is \(127-17=110\).

**Example: diagonal nets.** Separate evenness in the three \(Y_i\) is composition through \(N=\langle Y_0^2,Y_1^2,Y_2^2\rangle\). Its coefficient space has projective dimension 118. The only rank-one conics in this net are the three coordinate squares, so its stabilizer in \(GL_3(Y)\) has dimension three. The net orbit has dimension six; hence this special locus has projective dimension \(119+6-1=124\), quotient dimension 107. Its full support is the diagonal-net corollary of Chapter 3C.

### The other coefficient families

For the two-reflection family, take the reflected coordinates to be \(X_2,Y_2\). Chapter 3B counts 104 coefficients. The preserving subgroup \(GL_2(X_0,X_1)\times G_m(X_2)\times GL_2(Y_0,Y_1)\times G_m(Y_2)\) has dimension ten. Exactly eight Fermat orbit derivatives mix a reflected coordinate with an unreflected coordinate in the same block, and lie outside the coefficient family. Thus its saturated cone has dimension \(104+8=112\), proving the projective dimensions \((103,111,94)\).

The cyclic-six family has 88 coefficients. Its preserving subgroup \(GL_3(X)\times GL_1(y)\times GL_2(z_0,z_1)\) has dimension fourteen. At Fermat, the four orbit monomials mixing \(y\) with \(z_0,z_1\) lie outside its invariant coefficient space. Its projective normal form therefore has dimension 87, its saturation dimension \(88+4-1=91\), and its quotient dimension 74.

For [§3B.16](03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) fix the splitting \(Y=(a,b,u)\). There are \(50\) coefficients of \(A\), \(3+5+7=15\) binary coefficients and seven coefficients of \(T\). Scaling \(T\) can be absorbed into \(B_2,B_4\). If \(T^2\cdot B_2\ne0\), this part of degree two in \((a,b)\) recovers the line of \(T\) by unique factorization. Fixing its scale recovers the other forms, so the cone has dimension \(50+15+6=71\). Varying the line and complementary plane in the second block adds at most four dimensions. All four occur. At the Fermat equation plus \(z^4\cdot a^2\), the four orbit directions mixing \(u\) with \(a,b\) are independent by their Fermat terms and odd in \(u\). The parameter differential already has rank \(71\) in the even part, since the variation of \(T^2\cdot B_2\) can vanish only in the scaling direction for those two factors. Thus the saturated projective dimension is \(74\) and the quotient dimension is \(57\).

For the [binary summand theorem](03b-weighted-threefolds.md#3b10-sextics-with-a-binary-summand), put both binary variables in the same parity block first. There are seven binary coefficients and \(28+15+6+1=50\) core coefficients, counted by the exponent of the lone core variable in that parity block. This is the case \(B_2=B_4=0\) of §3B.16, which gives another proof of support. Varying the complementary line and plane in this three-space adds four dimensions. At Fermat the four orbit derivatives mixing the line and plane lie outside the coefficient space, giving projective dimension \(57+4-1=60\). When the binary variables have opposite parities, there are four binary coefficients and \(7+15+15+7=44\) core coefficients. Each parity block now has a line and a complementary plane. The eight mixing derivatives at Fermat give eight independent directions outside the coefficient space, so this stratum has projective dimension \(48+8-1=55\). It lies in the two-reflection family.

The block-sign split family has \(28+28=56\) coefficients and is already \(G\)-stable, giving projective dimension 55 and quotient dimension 38.

For the [paired-exchange family of Chapter 3D, §3D.8](03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family), the \(H\)-invariant sextics \(S_6^H\) have 40 coefficients. The torus \(\operatorname{diag}(t_0,t_1,t_2,t_0,t_1,t_3)\) of \(G\) preserves this space, so the saturated cone has dimension at most \(40+18-4=54\). At Fermat, the twelve off-diagonal orbit derivatives \(X_jX_i^5\) and \(Y_jY_i^5\) have odd degree in two of the pairs \((X_k,Y_k)\), and the two diagonal differences \(X_0^6-Y_0^6\) and \(X_1^6-Y_1^6\) change sign under an exchange. These fourteen sextics are therefore independent modulo \(S_6^H\), and the saturated cone has dimension \(54\). The projective normal-form, saturated and quotient dimensions are \((39,53,36)\).

The family is incomparable with the quadratic-net and two-reflection families. Those have larger dimension. Conversely, consider the member

\[
F_0+\sum_{i=0}^2\bigl(X_i^4Y_i^2+X_i^2Y_i^4\bigr)+X_0X_1Y_0Y_1(X_2^2+Y_2^2)+X_0X_2Y_0Y_2(X_1^2+Y_1^2)+X_1X_2Y_1Y_2(X_0^2+Y_0^2),
\]

with \(F_0\) the Fermat sextic. Its part of bidegree \((4,2)\) pairs the six quartics \(X_0^4\), \(X_1^4\), \(X_2^4\), \(X_0X_1X_2^2\), \(X_0X_1^2X_2\), \(X_0^2X_1X_2\) with the six quadrics \(Y_0^2\), \(Y_1^2\), \(Y_2^2\), \(Y_0Y_1\), \(Y_0Y_2\), \(Y_1Y_2\), one to one, so its contraction \(S^4X\to S^2Y^*\) has rank six. The same holds in bidegree \((2,4)\). The rank of a contraction is lower semicontinuous and invariant under \(G\), so both contractions of a general member have rank six. A quadratic-net presentation, in either orientation, bounds one of the two ranks by three. A reflection in the \(Y\) block that preserves the equation forces the image of the contraction of bidegree \((4,2)\) into the four-dimensional space of quadrics that it fixes, and a reflection in the \(X\) block does the same in bidegree \((2,4)\). A general member is therefore not in the orbit of a member of either family. The command `python3 scripts/verify-hodge-locus-span.py` recomputes the dimension \(54\) and the two ranks.

For [three cubic decks](03b-weighted-threefolds.md#3b15-a-degree-twelve-pencil-for-three-cubic-decks) write the blocks as \((x,y,p)\) and \((a,b,c)\). The core sextic in \((x,y,a)\) has \(16\) coefficients. The cubics multiplying \(p^3,b^3,c^3\) have \(6,4,4\) coefficients respectively, and the deck quadratics are \(p^6,b^6,c^6,b^3\cdot c^3\). Thus there are \(34\) coefficients. The preserving subgroup \(GL_2(x,y)\) times four independent scales has dimension eight. The ten other Fermat orbit monomials lie outside the coefficient space. This gives projective dimension \(34+10-1=43\) and quotient dimension \(26\).

Requiring invariance only under the product kernel \(D_0\) adds \(p\cdot b\cdot c\) times the six even core cubics, together with \(p^4\cdot b\cdot c\) and \((p\cdot b\cdot c)^2\). The same ten orbit directions still lie outside, giving dimensions \(51,34\). The pencil now supports a primitive sector of type \((32,108,32)\). Indeed at Fermat count reduced monomials of odd \((a,b,c)\)-degree with the three deck exponents equal modulo three. For common remainders \(0,1,2\), the counts in degrees \(6,12,18\) are respectively \((26,50,6),(6,50,26),(0,8,0)\). Their sum is constant over the smooth family by equivariant deformation. With independent decks the first two triples describe the two characters left by the finite quotients.

For the [dihedral family](03b-weighted-threefolds.md#proof-of-the-dihedral-sector-theorem) the invariant coefficient space has dimension 21. The centralizer in \(G\) of the symmetries \(g,j,\tau\) has dimension two. Commuting with \(g^2\) makes each block diagonal in the angular basis, \(j\) identifies the two angular scales within each block, and \(g\) matches the blocks. At any smooth member \(F\), the map from linear vector fields to sextics given by \(B\mapsto B(F)\) is injective because the quintic partials form a regular sequence and have no linear syzygy. Thus if \(B(F)\) is invariant, conjugation by each symmetry fixes \(B\). The overlap of the block orbit tangent with the invariant space is exactly the Lie algebra of the centralizer, giving saturated cone dimension \(21+18-2=37\), projective dimension 36 and quotient dimension 19.

For the polarized family, the twelve coefficients are \(7+4+1\). Put \(U=X+Y\) and \(V=X-Y\). At \(f=\sum z_{i}^{6}\) the family tangent consists of \(h(U)+h(V)\) for the twelve order-three monomials \(h\). A block-linear infinitesimal change in \(X,Y\) becomes

\[
\begin{gathered}
\delta U=C\cdot U+E\cdot V,     \delta V=C\cdot V+E\cdot U,\\
\delta F=6\sum _{i} [U_{i}^{5}(C\cdot U+E\cdot V)_{i}+V_{i}^{5}(C\cdot V+E\cdot U)_{i}],
\end{gathered}
\]

with arbitrary \(3\times 3\) matrices \(C,E\). The eighteen displayed directions are independent. The nine \(E\) directions have mixed \(U,V\) degree and do not meet the family tangent. Of the nine \(C\) directions, exactly five meet it: \(i,j\in \{0,1\}\), and \(i=j=2\). Thus the combined tangent dimension is \(12+18-5=25\). The simultaneous \(GL_{2}(z_{0},z_{1})\times G_{m}(z_{2})\), of dimension five, supplies the matching upper bound. Subtracting one for projectivization and seventeen for the generic orbit proves every entry in the table. For the polarized witness, the invertible \(U,V\) change reduces smoothness to Fermat. ∎

### Larger quadratic spaces

More generally, let \(N\subset S^2Y^*\) have dimension \(r\), and let \(b_r,c_r\) be the generic dimensions of its quadratic and cubic multiplication images. Sextics composed through \(N\) have coefficient-fiber dimension

\[
28+15r+6b_r+c_r.
\]

On the rank-\(r\) contraction locus the equation again recovers \(N\), so the projective image dimension is this number plus \(r(6-r)-1\). The resulting dimensions are

| \(r\) | \(b_r\) | \(c_r\) | Projective presentation locus |
| ---: | ---: | ---: | ---: |
| 3 | 6 | 10 | 127 |
| 4 | 10 | 20 | 175 |
| 5 | 15 | 28 | 225 |
| 6 | 15 | 28 | 235 |

The multiplication ranks have elementary witnesses. For \(r=4\), take \(N=\langle x^2,y^2,z^2,xy+xz+yz\rangle\). Over \(\mathbb C(x^2,y^2,z^2)\), the fourth generator has four distinct conjugates under sign changes modulo simultaneous sign, and therefore minimal polynomial of degree four. There is no relation of degree at most three among the four generators, proving \(b_4=10,c_4=20\). For \(r=5\), take
\[
N=\langle xy,xz,yz,x^2-y^2,y^2-z^2\rangle.
\]
Its pairwise products span every quartic monomial: the cross-products give \(x^2y^2,x^2z^2,y^2z^2,xyz^2\) and their permutations; products of the two square differences give the pure fourth powers; multiplying a square difference by \(xy,xz,yz\) gives the remaining monomials. Thus \(N^2=S^4Y^*\). It follows that \(N^3=N S^4Y^*=S^6Y^*\): use \(S^4Y^*=N^2\subset N S^2Y^*\) and multiply by \(S^2Y^*\). Maximal rank is open, giving the generic values. The cases \(r=3,6\) are immediate from algebraic independence and the full quadratic space.

These are dimensions of presentation loci. The support theorem in Chapter 3C uses the degree-four map supplied by a net; larger multiplication images do not supply that theorem's geometric hypotheses. Its final section explains the change in the auxiliary threefolds.

## 4.2 Representations and surface quotients

A finite quotient transfers the image of its averaging projector. Divisor support for the quotient therefore need not support every cohomology class of the covering fourfold. For a polynomial map \(\Phi\), the weighted-Fano theorem of Chapter 3 identifies its residue image by the density condition \(A=\det(d\Phi)b(\Phi)\). The group-algebra formulation in §3.1 describes the corresponding restriction for finite symmetries.

For arbitrary smooth ternary \(f\), the polarized split decomposition of [Chapter 3A](03a-split-and-k3.md) illustrates this distinction. It supports a rank-1073 substructure, including the ambient class, with primitive Hodge numbers \((189,694,189)\). The complementary rank-210 piece has Hodge numbers \((19,172,19)\) and is an exterior square of primitive K3 cohomology. Supporting this piece by the Kuga–Satake criterion requires algebraicity of that correspondence. The order-three family in §4.1 satisfies this additional hypothesis.

### A cyclic-six family and complementary quotients

The deck/exchange criterion of [Chapter 3, §3.1](03-geometric-support.md) can support an entire involution-invariant Hodge structure even when neither quotient alone supplies it. Let \(\zeta\) be a primitive sixth root and write the coordinates as \((X_0,X_1,X_2,y,z_0,z_1)\), with \(y,z_0,z_1\) the globally odd coordinates. Set

\[
g(X,y,z_0,z_1)=(X,\zeta y,\zeta^{-1}z_0,\zeta^{-1}z_1),
\qquad g^3=\tau.
\]

The complete \(g\)-invariant sextic family is

\[
F=f_6(X)+a y^6+P_6(z_0,z_1)
  +\sum_{m=1}^{3}y^mH_{6-2m,m}(X;z_0,z_1),
\]

where the subscripts record the degrees in the ternary and binary blocks. Indeed, a monomial with \(y\)-exponent \(k\) and binary degree \(\ell\) is invariant exactly when \(k-\ell\equiv0\pmod6\). With \(k+\ell\le6\), this gives \(k=\ell=0,1,2,3\) and the two pure degree-six cases. The coefficient dimension is

\[
28+1+7+15\cdot2+6\cdot3+4=88.
\]

**Cyclic-six support theorem.** Every smooth member \(X_F=V(F)\) satisfies

\[
H^4(X_F,\mathbb Q)^\tau\subseteq N^1H^4(X_F,\mathbb Q).
\]

**Proof.** Smoothness forces \(a\ne0\), squarefreeness of \(P_6\), and smoothness of \(f_6=0\). If one condition failed, the corresponding coordinate point or plane would contain a singular point of \(F\): all omitted transverse first derivatives vanish there. Thus

\[
C=\{P_6(\alpha,\beta)=aZ^6\}\subset\mathbb P^2
\]

is a smooth integral curve. Over its affine chart \(Z=1\), consider the family of sextic threefolds

\[
V_{\alpha,\beta}:
f_6(X)+a(y^6+T^6)
 +\sum_{m=1}^{3}(yT)^mH_{6-2m,m}(X;\alpha,\beta)=0
\quad\text{in }\mathbb P^4_{X,y,T}.
\]

It maps to \(X_F\) by

\[
p(X,y,T;\alpha,\beta)=(X,y,\alpha T,\beta T).
\]

This map has degree six: over a general target point, \(T^6=P_6(z_0,z_1)/a\). Its generic fiber over \(C\) is a smooth, geometrically integral threefold. Indeed, it is a base change of a general hyperplane section in the pencil \([z_0:z_1]\). The pencil base \(f_6(X)+ay^6=0\) in \(\mathbb P^3\) is smooth, and its nonzero core gradient makes every pencil member smooth along the base. Bertini gives smoothness elsewhere; connectedness of ample hyperplane sections gives geometric integrality.

On this cover define

\[
\begin{aligned}
d &: (X,y,T;\alpha,\beta)
 \longmapsto(X,y,\zeta T;\zeta^{-1}\alpha,\zeta^{-1}\beta),\\
\sigma &: (X,y,T;\alpha,\beta)
 \longmapsto(X,T,y;\alpha,\beta),\\
r &: (X,y,T;\alpha,\beta)
 \longmapsto(X,-y,-T;\alpha,\beta),\\
e=\sigma d\sigma &: (X,y,T;\alpha,\beta)
 \longmapsto(X,\zeta y,T;\zeta^{-1}\alpha,\zeta^{-1}\beta).
\end{aligned}
\]

Homogeneity verifies that they preserve the equation and that

\[
pd=p,\qquad pe=gp,\qquad pr=\tau p,
\qquad r=d^3e^3,\qquad r\sigma=\sigma r.
\]

The independent multipliers of \(y,T\) make \(\langle d,e\rangle\cong(\mathbb Z/6)^2\), and \(\sigma\) exchanges these two factors. The group is therefore the finite semidirect product \((\mathbb Z/6)^2\rtimes\mathbb Z/2\), of order 72. Compactify and resolve the cover and its projection equivariantly under this finite group. The resulting smooth projective fourfold \(\mathcal V\), its degree-six morphism \(p\), and the displayed actions meet the algebraic hypotheses of the deck/exchange criterion.

We check its two quotient hypotheses. First, \(r,\sigma\) fix the parameter curve. On a smooth general fiber their invariant ring in \(y,T\) is generated by

\[
S=y^2+T^2,\qquad P=yT,
\]

and the quotient equation is

\[
f_6(X)+a(S^3-3SP^2)
 +\sum_{m=1}^{3}P^mH_{6-2m,m}(X;\alpha,\beta)=0
\quad\text{in }\mathbb P(1^3,2^2).
\]

Its Fano property follows directly from the finite quotient. The smooth sextic threefold \(V\subset\mathbb P^4\) has \(K_V=\mathcal O_V(1)\). The only divisorial ramification of \(\pi:V\to V/\langle r,\sigma\rangle\) is along \(y=T\) and \(y=-T\), each a hyperplane section of ramification index two; \(r\) has no divisorial fixed locus. Hurwitz gives

\[
\pi^*(-K_{V/\langle r,\sigma\rangle})=\mathcal O_V(1).
\]

The quotient is normal with quotient singularities and ample rational anticanonical divisor. Thus the smooth projective model of a general quotient fiber is uniruled, so its \(H^3_\eta\) vanishes by §3.2. The [relative support corollary](01a-generic-fiber.md#fiberwise-support) gives \(H^4_\eta=0\) on a smooth projective model of \(\mathcal V/\langle r,\sigma\rangle\).

For the second quotient, choose any of the six simple projective roots of \(P_6\). It gives a fixed point of \(g\) on \(X_F\) with \(X=y=0\). In a chart with a nonzero binary coordinate, the three \(X\)-directions have eigenvalue \(\zeta\), the \(y\)-direction has eigenvalue \(\zeta^2\), and the binary-ratio direction has eigenvalue one. The simple-root derivative eliminates this last direction from the tangent space to \(X_F\). Hence the tangent age is

\[
\operatorname{age}(g)=\frac{1+1+1+2}{6}=\frac56<1.
\]

Since \(X_F\) is smooth projective with trivial canonical bundle, [Kollár–Larsen, Theorem 2](https://arxiv.org/pdf/math/0701466) makes \(X_F/\langle g\rangle\) uniruled. Its smooth projective models also have divisor-supported fourth cohomology. Both quotient hypotheses now hold, and the deck/exchange criterion proves the theorem. ∎

This family is not contained in the quadratic-net family in the \(Y\) orientation. For a general member, its bidegree-\((4,2)\) contraction has image \(\langle yz_0,yz_1\rangle\). No basepoint-free three-dimensional net can contain this pencil: on \(y=0\), both forms vanish and any third homogeneous quadric has a projective zero. The net theorem and the present deck/exchange theorem therefore have distinct hypotheses.

### Paired signs and a surface quotient

Let \(P\) be generated by the paired signs \(s_i:(X_i,Y_i)\mapsto(-X_i,-Y_i)\), and let
\[
h=\operatorname{diag}(\zeta^2,\zeta,1,\zeta^3,\zeta^2,\zeta),
\qquad \zeta=e^{2\pi i/6}.
\]
Projectively \(P\cong(\mathbb Z/2)^2\), since \(s_0s_1s_2\) is scalar. Its intersection with \(\langle h\rangle\) is trivial, and \(\tau=s_1h^3\). Thus \(\Gamma=P\times\langle h\rangle\) has order 24 and contains the prescribed involution. The \(\Gamma\)-invariant sextics form a 26-coefficient space: a monomial exponent \(e\) satisfies \(e_i+e_{i+3}\equiv0\pmod2\) for each pair and has \(h\)-weight zero modulo six. These conditions also imply global \(Y\)-evenness.

**Paired-sign sector theorem.** Suppose \(F\) lies in this space and \(X=V(F)\) is smooth. Then
\[
H^4(X,\mathbb Q)^\Gamma\subseteq N^1H^4(X,\mathbb Q).
\]
The supported primitive sector has Hodge dimensions \((22,74,22)\), hence rank 118; the ambient class raises the invariant rank to 119.

*Proof.* On the coordinate open put
\[
[u_0:u_1:u_2]=[X_0^2:X_1^2:X_2^2],\qquad
v=Y_0/X_0,\qquad c_i=(Y_i/X_i)/v\quad(i=1,2).
\]
These generate the \(P\)-invariant function field. Substitution \(Y_i=vc_iX_i\), with \(c_0=1\), turns the sextic into a ternary cubic in the \(u_i\): the pair-degree conditions make every exponent of \(X_i\) even, and their total degree is six. Its coefficients are polynomials in \(v\) and the two parameters \(c_i\). The diagonal action fixes \(c_1,c_2\) and sends
\[
v\mapsto\zeta v,\qquad
(u_0,u_1,u_2)\mapsto(\zeta^4u_0,\zeta^2u_1,u_2).
\]
Quotienting also by \(\tau\) replaces \(v\) by \(b=v^2\). Over \(K=\mathbb C(c_1,c_2)\), homogenization gives
\[
S=\{H=0\}\subset\mathbb P^2_u\times\mathbb P^1_{(b:r)},
\qquad H=\sum_{j=0}^3 b^jr^{3-j}C_j(u).
\]
Here \(C_0,C_3\) lie in the span of \(u_0^3,u_1^3,u_2^3,u_0u_1u_2\), \(C_1\) in the span of \(u_0^2u_1,u_1^2u_2,u_2^2u_0\), and \(C_2\) in the span of \(u_0u_1^2,u_1u_2^2,u_2u_0^2\). In particular \(S\) has bidegree \((3,3)\). The remaining order-three action, with \(\omega=\zeta^2\), is
\[
\phi:(b:r;u_0:u_1:u_2)\mapsto
(\omega b:r;\omega^2u_0:\omega u_1:u_2).
\]
It preserves \(H\), and \(X/\Gamma\) is birational over the passive surface to the family \(T=S/\langle\phi\rangle\).

**The surface cohomology.** First assume \(S\) geometrically smooth. Adjunction and the hypersurface exact sequence give
\[
K_S=\mathcal O_S(0,1),\qquad q(S)=0,\qquad p_g(S)=2.
\]
For example, \(H^1(\mathcal O_S)=0\) follows from Künneth applied to \(\mathcal O(-3,-3)\), and the two canonical sections are represented on \(r=1\) by residues with numerators \(1,b\). The determinant of the action on \(u\) is one, while \(db\) has character \(\omega\). The two holomorphic forms therefore have characters \(\omega,\omega^2\).

Consequently \(H^2_\eta(S)^\phi=0\) on general complex fibers. Apply the [surface corollary](03-geometric-support.md#surface-fibers-with-algebraic-second-cohomology) over the \((c_1,c_2)\)-plane to a smooth projective model of \(X/\langle P,\tau\rangle\). It gives \(H^4_\eta(X)^\Gamma=0\) by finite-quotient transfer. Neither the irregularity nor the fixed points enter this proof.

The quotient geometry is instructive. The action is free. A fixed point would lie over \(b=0\) or \(r=0\) and at one of the three coordinate vertices in \(\mathbb P^2\). None is on \(S\): the six pure sixth-power coefficients are nonzero, since otherwise the corresponding coordinate vertex would be singular on \(X\). Thus \(T\) is smooth and
\[
p_g(T)=q(T)=0.
\]
It has \(\chi(\mathcal O_T)=1\) and \(b_2(T)=10\), since the free cover has degree three, \(\chi(\mathcal O_S)=3\), and \(K_S^2=0\).

Since \(S\to T\) is étale, \(K_S\) is the pullback of \(K_T\), and \(T\) has Kodaira dimension one. Its genus-one fibration has multiple fibers of order three over the images of \(b=0,\infty\). Thus the surface-fibration corollary applies even to this example of Kodaira dimension one.

**Specialization.** At the Fermat member,
\[
H=\sum_{i=0}^2(r^3+c_i^6b^3)u_i^3,\qquad c_0=1.
\]
Choose nonzero \(c_i\) with distinct sixth powers. The zero sets of the three coefficients on \(\mathbb P^1\) are disjoint and reduced. At a putative singular point, the \(u\)-partials force all but one coordinate to vanish; the derivative of its nonzero coordinate's coefficient then excludes singularity. At \(b=0,\infty\), the fiber is a smooth diagonal cubic. Properness and openness of smoothness give a nonempty coefficient open on which \(S\) is geometrically smooth over \(K\).

To pass to any smooth member choose a countable field of definition containing its coefficients and \(\zeta\). At a complex point of the 26-dimensional coefficient space generic over this field, the preceding argument gives certificates for all monomial residues of trivial character at \(q=1,2,3\). The character condition on the numerator is independent of the coefficients. Apply the [specialization corollary](01-certificates.md#specialization) to each such monomial over this coefficient space. These residues span the invariant primitive cohomology by the residue description and averaging, since neither extreme Hodge piece is invariant. The ambient class is supported on a hyperplane section. This proves the theorem even when the auxiliary surface degenerates. ∎

**Dimensions.** The equivariant Koszul series is constant on the smooth coefficient locus, so the Hodge dimensions may be counted in the Fermat ring \(\mathbb C[Z]/(Z_0^5,\ldots,Z_5^5)\). The projective volume has \(h\)-weight nine, hence numerator weight three modulo six is required. The exact count is

```python
from itertools import product

w = (2, 1, 0, 3, 2, 1)
def character(e, weight):
    return (all((e[i]+e[i+3]) % 2 == 0 for i in range(3))
            and sum(a*b for a, b in zip(e, w)) % 6 == weight)

assert sum(sum(e) == 6 and character(e, 0)
           for e in product(range(7), repeat=6)) == 26
assert [sum(sum(e) == d and character(e, 3)
            for e in product(range(5), repeat=6))
        for d in (6, 12, 18)] == [22, 74, 22]
```

These are the \((3,1),(2,2),(1,3)\) dimensions of the primitive representation. The normal-form projective dimension is 25. Its block-linear saturation has dimension 37: the diagonal six-dimensional torus preserves the coefficient space and the twelve off-diagonal Fermat orbit derivatives lie outside it. The corresponding quotient dimension is 20. The representation has rank 118, compared with rank 1282 for the full invariant primitive cohomology.

## 4.3 Cyclic-seven symmetry

Let \(\sigma\) act on \((x,y,z)=(X_0,X_1,X_2)\) with weights \((1,2,4)\) modulo seven and fix \(Y\). The complete \(\sigma\)-invariant, \(Y\)-even sextic family is

\[
F=a\cdot x^{5}\cdot y+b\cdot y^{5}\cdot z+c\cdot z^{5}\cdot x+d\cdot x^{2}\cdot y^{2}\cdot z^{2}+x\cdot y^{3}\cdot Q_{0}(Y)+x^{3}\cdot z\cdot Q_{1}(Y)+y\cdot z^{3}\cdot Q_{2}(Y)+g(Y).
\]

where \(Q_i\) are arbitrary ternary quadratics and \(g\) is an arbitrary ternary sextic. This is a fifty-dimensional coefficient space.

**Cyclic-seven sector theorem.** Every smooth member of this family has \(H^4(X)^{\tau,\sigma}\subset N^1H^4(X)\). Its invariant primitive Hodge numbers are \((19,128,19)\).

**Proof.** Introduce the rational coordinates

\[
\begin{gathered}
U=x^{2}\cdot y/z,     V=y^{2}\cdot z/x,     W=z^{2}\cdot x/y,\\
p=aU^{2}W+bV^{2}U+cW^{2}V+dUVW,\\
P=p+UVQ_{0}+UWQ_{1}+VWQ_{2}+g.
\end{gathered}
\]

Substitution gives \(F=P\). The target is the weighted fourfold \(\mathcal W=\{P=0\}\subset \mathbb P(2,2,2,1,1,1)\). On a chart \(Y_{j}=1\) and \(x\cdot y\cdot z\ne0\), the exponent matrix for \((x,y,z)\mapsto (U,V,W)\) is

\[
\begin{gathered}
\begin{pmatrix}2&1&-1\\-1&2&1\\1&-1&2\end{pmatrix},
\qquad \det=14.
\end{gathered}
\]

Its kernel consists of \(\sigma \) and the simultaneous sign change of \(x,y,z\), the latter being \(\tau \) projectively on this chart. Thus the rational map has degree fourteen and identifies the function field of \(\mathcal W\) with the invariant function field of \(X\). The full inverse image of \(P=0\) is \(F=0\), which is irreducible because a reducible projective hypersurface of this dimension is singular along an intersection of components.

We check quasismoothness on every coordinate stratum. Smoothness of \(F\) implies smoothness of its plane restrictions \(F(X,0)\) and \(g(Y)\), because derivatives in the omitted coordinates vanish there. It also forces \(ab\cdot c\ne0\) by examining the three \(X\)-coordinate points. On \(U\cdot V\cdot W\ne 0\), the coordinate map is étale, with Jacobian \(14\cdot x\cdot y\cdot z\), so a singular cone point of \(P\) would lift to one of \(F\). If \(U=0\) and \(V\cdot W\ne 0\), then \(P_V=W(cW+Q_{2})\) and \(P_W=V(2\cdot cW+Q_{2})\); these cannot both vanish. The other two such strata follow cyclically. If \(U\ne 0,V=W=0\), the equation reduces to \(g=0\): for \(Y\ne 0\) use \(\nabla g\ne 0\), while for \(Y=0\) use \(P_W=aU^{2}\ne 0\). Treat the \(V\)-only and \(W\)-only strata in the same way. If \(U=V=W=0\), use smoothness of \(g\) once more. These exhaust the nonzero cone points.

The singular locus of the weighted ambient space meets \(\mathcal W\) along the smooth plane cubic \(p=0\) at \(Y=0\). Transversely the singularities are \(\frac12(1,1,1)\), since the three \(Y\) directions are the odd stabilizer directions. Their age is \(\frac32\), so they are terminal. Weighted adjunction gives \(-K_\mathcal W=\mathcal O(3)\). The [uniruledness corollary](03-geometric-support.md#fano-varieties) gives divisor-supported \(H^4\) on a resolution. Quotient transfer then supports \(H^4(X)^{\tau,\sigma}\), including the boundary terms introduced when resolving the rational map. ∎

**Character dimensions.** The residue volume is invariant under \(\sigma\) and anti-invariant under \(\tau\). The corresponding degree-six numerator space is

\[
x\cdot y\cdot z\cdot k[Y_{0},Y_{1},Y_{2}]_{3} \oplus  \operatorname{span}\{x^{3}\cdot y^{2},y^{3}\cdot z^{2},z^{3}\cdot x^{2}\}\cdot k[Y_{0},Y_{1},Y_{2}]_{1}.
\]

There are \(10+9=19\) directions. The degree-six odd Jacobian generators \(Y_jF_{X_i}\) and \(X_iF_{Y_j}\) have nonzero \(\sigma\)-characters \(-w_i\) and \(w_i\), with \(w_i\in\{1,2,4\}\). None of the nineteen invariant directions is therefore Jacobian-trivial.

For any character \(\zeta^k\), its Hodge dimensions follow from one equivariant Koszul series. In the ring with \(u^{7}=v^{2}=1\), take the coefficient of \(t^{6q}u^kv\) in

\[
\begin{gathered}
\prod _{i} (1-t^{5}\cdot u^{-w_{i}}v^{e_{i}})/(1-t\cdot u^{w_{i}}v^{e_{i}}),\\
w=(1,2,4,0,0,0),     e=(0,0,0,1,1,1).
\end{gathered}
\]

The odd-numerator dimensions are as follows. The rows of degrees \(6,12,18\) give the Hodge types \((3,1),(2,2),(1,3)\), respectively.

| Degree | \(k=0\) | \(k=1\) | \(k=2\) | \(k=3\) | \(k=4\) | \(k=5\) | \(k=6\) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| \(6\) | \(19\) | \(37\) | \(37\) | \(26\) | \(37\) | \(26\) | \(26\) |
| \(12\) | \(128\) | \(123\) | \(123\) | \(123\) | \(123\) | \(123\) | \(123\) |
| \(18\) | \(19\) | \(26\) | \(26\) | \(37\) | \(26\) | \(37\) | \(37\) |

For the invariant character, the middle entry is \(395-276+9=128\), the three terms being the polynomial, first Koszul and second Koszul contributions. The same monomial count in \(S_6\) gives fifty coefficients. Diagonal \(X\) changes and all \(Y\) changes preserve the family, so its projective saturation has dimension at most \(49+6=55\). At the smooth split Klein member, the six off-diagonal \(X\) orbit derivatives are nonzero and have the six distinct nontrivial \(\sigma\)-characters. They supply six independent directions outside the invariant family, proving equality. The member is smooth: a zero coordinate at a common zero of the ternary Klein gradient forces all coordinates to vanish; on the coordinate torus, multiplying its three derivative equations gives \(1=(-5)^3\), a contradiction. Thus the family has projective dimension 49 and saturated dimension 55, while the supported invariant primitive representation has rank 166.

### Rational character sectors

Write \(H=H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) and \(e_0=\frac17\sum_{j=0}^6\sigma^{j*}\). The rational group algebra is \(\mathbb Q[C_7]\simeq\mathbb Q\times\mathbb Q(\zeta)\), so its two isotypic projectors give

\[
H=e_0H\oplus(1-e_0)H,\qquad
h(e_0H)=(19,128,19),\qquad
h((1-e_0)H)=(189,738,189).
\]

All six nontrivial characters belong to one orbit under \(\operatorname{Gal}(\mathbb Q(\zeta)/\mathbb Q)\). The inverse-character pairs \(\{1,6\},\{2,5\},\{3,4\}\) define three real summands, each of type \((63,246,63)\); their projectors have coefficients in \(\mathbb Q(\zeta+\zeta^{-1})\), rather than \(\mathbb Q\). This is a statement about the rational character decomposition. Irreducibility as a rational variation requires the Higgs calculation below.

### Irreducibility of the nontrivial sector

Let \(\mathcal B\) be the smooth locus of the fifty-dimensional coefficient family, and let \(\mathbb V=(1-e_0)H^4(\mathcal X/\mathcal B,\mathbb Q)^\tau_{\mathrm{prim}}\). Then the pullback of \(\mathbb V\) to every smooth connected variety dominating \(\mathcal B\) has no proper nonzero rational sub-variation.

**Proof.** At the split member

\[
F_K=X_0^5X_1+X_1^5X_2+X_2^5X_0+Y_0^6+Y_1^6+Y_2^6,
\]

the six partial derivatives reduce modulo five to a permutation of \(Z_0^5,\ldots,Z_5^5\). Thus \(F_K\) has smooth reduction and its Jacobian ring there is \(\mathbb F_5[Z]/(Z_0^5,\ldots,Z_5^5)\). Write \(R_d^{\pm,k}\) for numerator parity \(\pm\) and \(\sigma\)-weight \(k\), and put \(T=R_6^{+,0}\) and \(U=\bigoplus_{k=1}^6R_6^{-,k}\). The standard monomials have exponents between zero and four. The verifier [`verify-klein-characters.py`](../scripts/verify-klein-characters.py) computes the following exact results in this ring:

| Calculation | Result |
| --- | --- |
| \(\dim T\), \(\dim U\), \(\dim R_{12}^{+,0}\) | \(38,189,111\) |
| \(T\cdot T\) | all of \(R_{12}^{+,0}\) |
| \(T\cdot R_6^{-,k}\), for each \(k\ne0\) | all \(123\) dimensions of \(R_{12}^{-,k}\) |
| Common kernel of \(T:R_{12}^{-,k}\to R_{18}^{-,k}\) | zero, for each \(k\ne0\) |
| \(\Xi^{\mathsf T}B_m=B_m\Xi\) on \(U\), for every \(m\in R_{12}^{+,0}\) | dimension three, consisting of scalars on each inverse-character pair |

Here \(B_m(a,b)=\operatorname{soc}(mab)\), with the socle functional normalized by \(Z_0^4\cdots Z_5^4\). Each monomial \(m\) gives a partial permutation matrix: an entry is one precisely when the exponents of \(m,a,b\) sum to \((4,\ldots,4)\). The self-adjoint equations therefore equate two entries of \(\Xi\) or set one entry to zero. They force every off-diagonal entry to vanish and identify the diagonal entries exactly within the three inverse-character pairs. In particular, the calculation checks maps between different pairs as well as maps within one pair.

The graded Jacobian components are free over \(\mathbb Z_{(5)}\), and the standard monomials lift bases. Multiplication and the normalized socle pairing consequently lift over \(\mathbb Z_{(5)}\), so these ranks are lower bounds in characteristic zero. The three operators \(1,\sigma^*+(\sigma^*)^{-1},(\sigma^*)^2+(\sigma^*)^{-2}\) always give independent solutions to the self-adjoint equations on \(U\). Hence the solution space has dimension exactly three in characteristic zero. The products of tangent directions span every \(B_m\), and the [cyclotomic Higgs lemma of §3D.8](03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family) proves the assertion. ∎

**Divisor-support consequence.** Suppose a family of divisor supports is defined over a smooth connected base dominating \(\mathcal B\). Resolve its components and shrink the base so that their Gysin images form sub-variations. A nonzero image after projection to \(\mathbb V\) is the whole of \(\mathbb V\). Strictness of the Hodge filtration therefore gives, for the original resolved components \(E_i\),

\[
\sum_i h^{2,0}(E_i)\ge189.
\]

The rational projector \(\frac12(1+\tau^*)(1-e_0)\) preserves divisor support, using the union of the translates of the original divisor. If the unprojected Gysin image already contains a nonzero class of \(\mathbb V_{\mathbb C}\), its intersection with \(\mathbb V\) is a nonzero rational sub-variation and is therefore all of \(\mathbb V\); in that case the original divisor supports the entire sector. These conclusions require dominance over \(\mathcal B\). A class supported on an isolated member, or a construction over a proper subfamily, does not by itself satisfy that hypothesis.

## 4.4 A generic support criterion

We take Betti cohomology at a geometric generic point by embedding the algebraic closure of the coefficient function field over \(\mathbb Q\) into \(\mathbb C\). We also consider a **very general** complex member, meaning outside a countable union of proper closed algebraic subsets of the smooth parameter space. For the latter we can control all rational Hodge substructures by excluding [exceptional Hodge loci](#the-generalized-hodge-conjecture-at-a-very-general-member).

**Theorem.** On the geometric generic even sextic let
\[
 V=H^4(X,\mathbb Q)_{\rm prim}^{\tau=1}.
\]
A divisor supporting any nonzero class of \(V_{\mathbb C}\) supports all of \(V\) on that same divisor. Over every smooth connected dominant base change of the smooth even-sextic family, every flat Hodge endomorphism of \(V\) is scalar, even with real coefficients.

The infinitesimal statement behind the theorem holds at **every smooth even sextic**, using the full space of even deformations. The subspace supported on a divisor of a single fiber need not extend to a subvariation, even when the divisor deforms. For a test on a fixed fiber see [Chapter 3, §3.8](03-geometric-support.md#38-galois-spans-and-individual-supports).

### Multiplication at a smooth member

Partition the six variables into blocks, two of which, \(P,Q\), have at least two variables each. Let \(F\) be even in each block and \(X\) smooth. Use \(0\) for even parity in every block and \(\rho\) for odd parity in \(P,Q\) and even parity elsewhere. Write \(R=S/J(F)\). The numerator spaces
\[
 R_6^\rho,\qquad R_{12}^\rho,\qquad R_{18}^\rho
\]
are the three Hodge pieces of a rational sector, by the residue character formula of [§3.3](03-geometric-support.md#finite-quotients-beyond-reflections). For the two blocks of three this is \(V\). The Higgs maps are multiplication by \(t\in S_6^0\), up to a nonzero scalar at each step, by differentiation of the residue in direction \(t\).

**Lemma.** Suppose endomorphisms \(A\) of \(R_6^\rho\) and \(B\) of \(R_{12}^\rho\) satisfy
\[
 B(t\cdot u)=t\cdot A(u)\qquad(t\in S_6^0,\ u\in R_6^\rho).
\]
Then both are the same scalar. In particular every graded endomorphism commuting with the Higgs maps on all three pieces is scalar.

*Proof.* We recover \(A\) from a functional on the one-dimensional socle \(R_{24}\). The complete intersection pairing is perfect and the socle has parity \(0\), as is seen from the Hessian determinant.

Let \(L=(P)\cap(Q)\) be the monomial ideal of terms involving both distinguished blocks. We need
\[
 L_{17}\twoheadrightarrow R_{17},\qquad
 (L/J(F)L)_{24}\ \xrightarrow{\ \sim\ }\ R_{24}.
\]
To see this, restrict the Koszul complex \(K\) of the six partials to a coordinate subspace obtained by omitting whole blocks. The omitted partials vanish there by parity. The remaining partials have no common projective zero by smoothness, so form a regular sequence. With \(m\) variables left, the homology in position \(j\) is a sum of copies of their Jacobian ring shifted by \(5j\), hence vanishes in degrees above \(4m+5j\). This includes the origin with ring \(\mathbb C\). Tensor \(K\) termwise with
\[
 0\longrightarrow S/L\longrightarrow S/(P)\oplus S/(Q)
 \longrightarrow S/(P,Q)\longrightarrow0 .
\]
The middle rings have at most four variables and the last at most two. The long exact sequence gives \(H_j(K\otimes S/L)_d=0\) for \(d>16+5j\), since \(8+5(j+1)\le16+5j\). Now use \(0\to L\to S\to S/L\to0\) in positions zero and one to obtain the two assertions.

Write a bar for reduction modulo \(J(F)\) and choose a socle functional \(\ell:R_{24}\xrightarrow{\sim}\mathbb C\). On a monomial of \(L_{24}\) choose a degree-six divisor \(u\) of parity \(\rho\) and set
\[
 \lambda(u\cdot v)=\ell\bigl(A(\bar u)\cdot\bar v\bigr).
\]
Such a divisor consists of one variable from each of \(P,Q\) and two pairs of variables, each pair in a single block. There are at most four blocks. After reserving the two variables, at most one variable per block need go unpaired. The same count gives such a divisor in degree nineteen and a degree-twelve divisor of parity \(\rho\) in degrees sixteen and seventeen.

The choices of \(u\) are connected by exchanging one variable within a block or one pair for a pair in another block. Indeed transfer pairs to match the block degrees, then exchange individual variables. For one exchange write the common monomial as
\[
 u\cdot a\cdot r=u'\cdot a'\cdot r,\qquad \deg a=\deg a'\in\{1,2\}.
\]
Only total parity \(0\) matters, since otherwise both values vanish. For a pair exchange \(r\) already has parity \(\rho\) and degree sixteen. For a single exchange \(r\) has degree seventeen and in \(R\) we may represent it by terms of \(L_{17}\) of the same parity. Thus in either case \(\bar r\) is a sum of products \(\bar p\cdot\bar q\) with \(q\) of degree twelve and parity \(\rho\). Both \(p\cdot a\) and \(p\cdot a'\) are even sextics in every block. Applying \(B\) to their common product with \(u,u'\), respectively, gives
\[
 \bar p\cdot\bar a\cdot A(\bar u)=
 \bar p\cdot\bar a'\cdot A(\bar u').
\]
Multiply by \(\bar q\) and sum to prove independence.

The resulting functional kills \(J(F)_5\cdot L_{19}\), by choosing \(u\) from the degree-nineteen factor. Thus it descends to \(R_{24}\) and is a scalar multiple of \(\ell\). Pairing against all of \(R_{18}^\rho\) gives the same scalar for \(A\). In degrees twelve and eighteen a monomial of parity \(\rho\) can shed three same-block pairs, so multiplication from the preceding piece spans each piece. This propagates the scalar to both. ∎

### From variation to support

A flat Hodge endomorphism commutes on the graded pieces with every Higgs map. At a submersive point of a dominant base change the lemma applies in all directions. Scalarity there gives scalarity everywhere by flatness. A real subvariation has a flat orthogonal projector of Hodge type \((0,0)\) by polarization, so it is zero or the whole sector.

A divisor at the geometric generic point spreads over a dominant finite-type base change. The same argument works for any complex divisor after the chosen embedding. Include the finitely many extra coefficients in the field to be spread out. Resolve the pair and shrink the base so the resolved components form smooth projective families. By [§3.1](03-geometric-support.md#31-divisor-support-and-its-source) the supported space is the sum of the component Gysin images. Intersect it with the sector. Images and intersections are rational subvariations, so one nonzero class in the intersection forces the whole sector. This proves the theorem and the same assertion for the block families of the lemma. No stability of the divisor under the group is required.

A nonzero **projection** of a Gysin image to a sector also surjects. For projected classes one may need to adjoin translates and a hyperplane to the support. In particular, if the supported space contains the sector, some single component projects onto it. Strictness then gives
\[
 h^{2,0}(\widetilde D_i)\ge \dim V^{3,1}=208
\]
in the full even case. Components contracted into codimension at least two have zero \((3,1)\) image.

A generic certificate uses only finitely many algebraic coefficients and its support spreads in this way. By [Chapter 1B](01-certificates.md#the-hypersurface-and-its-targets), a certificate for any nonzero invariant primitive residue on the geometric generic even sextic therefore implies certificates for every odd numerator at both pole orders. For example, an odd sextic monomial with exponents at most four survives in the Fermat Jacobian ring and hence generically.

### The generalized Hodge conjecture at a very general member

For the two blocks of three coordinates write
\[
 H^4(X,\mathbb Q)=\mathbb Q h^2\oplus V_+\oplus V_-,
 \qquad V_\pm=H^4(X,\mathbb Q)_{\rm prim}^{\tau=\pm1}.
\]
Here \(h\) is the hyperplane class and \(V_+=V\) above.

**Theorem.** On a very general smooth even sextic fourfold,
\[
 N^1_{\rm Hdg}H^4(X,\mathbb Q)=H^4(X,\mathbb Q)^\tau
 =\mathbb Q h^2\oplus V_+ .
\]
The following are equivalent.

1. The rational generalized Hodge conjecture holds on \(X\).
2. The invariant fourth cohomology is supported on a divisor.
3. Some divisor supports a nonzero class in \(V_{+,\mathbb C}\).
4. The pole-two target \(A=X_0^3\cdot Y_0^3\) has a certificate on \(X\).
5. On **every smooth even sextic** the invariant fourth cohomology is supported on a divisor.

In the first four conditions \(X\) is the given very general member. The divisor in the last condition may depend on the member.

*Proof.* First consider the anti-invariant part. Since the residue volume changes sign, its Hodge pieces in decreasing first index are
\[
 R_0^+,\quad R_6^+,\quad R_{12}^+,\quad R_{18}^+,\quad R_{24}^+ ,
\]
where \(+\) on the Jacobian ring denotes **even numerator parity**. The holomorphic four-form corresponds to \(1\in R_0^+\). Iterated Higgs maps in the even directions generate all five pieces from this one vector. Indeed the products
\[
 \operatorname{Sym}^j R_6^+\longrightarrow R_{6j}^+
\]
are surjective already at the level of polynomials. Each block contributes an even number of variables to the monomial, counted with multiplicity. Pair them within their blocks, then group the pairs in threes. Thus any graded endomorphism commuting with the Higgs maps is determined by its scalar on \(R_0^+\). For \(V_+\) the [multiplication lemma](#multiplication-at-a-smooth-member) gives the same scalarity conclusion.

To pass from flat endomorphisms to those of a single fiber, apply [Cattani–Deligne–Kaplan, Theorem 1.1](https://arxiv.org/pdf/alg-geom/9402009#page=2) to the two polarized variations of weight zero \(\operatorname{End}(V_\pm)\), using the lattices from integral cohomology. For each integer bound on the polarization norm, the space of integral \((0,0)\) classes of bounded norm is algebraic and finite over the base. Discard the images of nondominant components and the exceptional loci where the reduced dominant components fail to be étale. Over the remaining open every such class extends locally as a flat Hodge endomorphism. Taking all bounds and clearing denominators gives this conclusion for every rational Hodge endomorphism at a very general point.

A local flat Hodge endomorphism commutes on the graded pieces with every Higgs map. Since it preserves the Hodge decomposition, scalarity there gives
\[
 \operatorname{End}_{\rm Hdg}(V_+)=\mathbb Q,\qquad
 \operatorname{End}_{\rm Hdg}(V_-)=\mathbb Q .
\]
Both structures are simple by polarization and they are nonisomorphic since only \(V_-\) contains the holomorphic four-form. Hence every Hodge substructure of coniveau at least one projects to zero in \(V_-\). The entire invariant part has Hodge coniveau at least one, proving the displayed equality.

By the [degree-four criterion](03-geometric-support.md#degree-four-hodge-classes), this equality gives the equivalence of 1 and 2. For 3, intersect the rational kernel of restriction off the divisor with \(V_+\). Its complexification contains the given class, so simplicity forces it to equal \(V_+\) over \(\mathbb Q\). The same divisor supports \(h^2\), since its class is a nonzero multiple of \(h\). This proves 2, and the converse is immediate.

The chosen monomial survives in the Fermat Jacobian ring, hence on a nonempty open set by constancy of the graded dimensions. Its residue therefore gives a nonzero invariant primitive class on \(X\). The [generic residue criterion](01-certificates.md#the-hypersurface-and-its-targets) now gives 4 from 2 and 3 from 4.

For the step from 2 to 5, let \(B\) be the smooth locus in the affine space of even equations over \(\mathbb Q\). Enlarge the exceptional set by the countably many proper closed subsets of \(B\) defined over \(\mathbb Q\). Evaluation at the chosen equation embeds \(\mathbb Q(B)\) in \(\mathbb C\). By [reduction to pole order three](01-certificates.md#the-hypersurface-and-its-targets), every odd degree-twelve monomial has a certificate on \(X\). Apply [coefficient descent](01-certificates.md#combining-certificates-and-descending-coefficients) to each of these fixed targets over \(\mathbb Q(B)\). After extension to \(\mathbb C(B)\), the [specialization corollary](01-certificates.md#specialization) gives certificates at every smooth complex member. The same pole-order reduction gives 5, which implies 2 immediately. ∎

What specializes is support of the invariant part. The identification of that part with the entire substructure of Hodge coniveau one can fail on special fibers. The [criterion on the square](03-geometric-support.md#when-the-hodge-conjecture-on-the-square-suffices) gives a different way to control the anti-invariant part there.

### A fixed divisor on the Fermat member

The infinitesimal lemma holds at Fermat, yet the following divisor supports exactly **ten of the 208 invariant \((3,1)\) directions**. Take
\[
 X=\left\{\sum_{i=0}^2(X_i^6+Y_i^6)=0\right\},\qquad
 D_\pm=X\cap\{X_0=\pm\lambda\cdot Y_0\},\qquad \lambda^6=-1.
\]
The components of \(D=D_+\cup D_-\) are cones over their common smooth sextic surface \(S=X\cap\{X_0=Y_0=0\}\). We claim that
\[
 V\cap\ker\bigl(H^4(X)\longrightarrow H^4(X\setminus D)\bigr)
 \simeq H^2(S)_{\rm prim}(-1).
\]

*Proof.* Blow up the two vertices by \(\pi:\widetilde X\to X\), with exceptional divisors \(E_\pm\). Each strict transform \(j_\pm:T_\pm\hookrightarrow\widetilde X\) is a projective line bundle \(p_\pm:T_\pm\to S\). The two transforms meet transversely along the section \(S\). Each also meets its own exceptional divisor transversely along a second section. Write \(h,h_S\) for the hyperplane classes. The cone has multiplicity six at its vertex, so
\[
 [T_\pm]=\pi^*h-6[E_\pm].
\]
In particular its normal bundle has degree \(-5\) on each ruling.

Put \(A_\pm=(j_\pm)_*\circ p_\pm^*\). On two copies of \(H^2(S)\) the matrix of compositions is
\[
 \bigl((p_i)_*\circ j_i^*\circ A_j\bigr)_{i,j=\pm}
 =\begin{pmatrix}-5&1\\1&-5\end{pmatrix}\otimes\operatorname{id}.
\]
The diagonal entries follow by self-intersection and the other two by the common section. Thus the two maps together inject the direct sum into \(H^4(\widetilde X)\).

For \(\alpha\in H^2(S)_{\rm prim}\), restriction of \(A_\pm(\alpha)\) to \(E_\pm\simeq\mathbb P^3\) is the pushforward of \(\alpha\) along \(S\hookrightarrow\mathbb P^3\), zero by pairing with the hyperplane. Restriction to the other exceptional divisor is zero as well. By the blowup formula these classes therefore survive injectively under \(\pi_*\). They are primitive on \(X\), since \((p_\pm)_*j_\pm^*\pi^*(h^2)=h_S\) by the section cut out by a hyperplane through \(S\) avoiding the vertex.

This accounts for the entire supported primitive space by [§3.1](03-geometric-support.md#31-divisor-support-and-its-source). Indeed \(p_\pm^*h_S=j_\pm^*(\pi^*h-[E_\pm])\) by projection from the vertex. The projective bundle formula thus leaves only the pullback of the hyperplane and the exceptional section besides the primitive classes. Their images on \(X\) are \(h^2\) and zero, respectively. The exceptional divisors also contribute zero on \(X\). Finally \(\tau\) exchanges the two primitive summands, so the invariant subspace projects isomorphically onto one copy. ∎

Adjunction gives \(p_g(S)=10\) and \(e(S)=108\), so the supported invariant primitive space has Hodge numbers \((10,85,10)\). The anti-invariant part of the supported space has the same Hodge numbers, since it too projects isomorphically onto one copy. Thus at Fermat even geometric coniveau one extends beyond the invariant part. For a visible class in the invariant middle piece take a plane \(\Pi\) given by \(X_i=\lambda_i\cdot Y_i\), with \(\lambda_0=\lambda\) and \(\lambda_i^6=-1\). The two planes \(\Pi,\tau\Pi\) lie in \(D\), which also supports \(h^2\) since \([D]=2h\). Thus
\[
 [\Pi]+[\tau\Pi]-\tfrac13 h^2
\]
is primitive and supported on \(D\). It is nonzero since \(\tfrac13 h^2\) pairs with \(\Pi\) to give \(1/3\), whereas the sum of the two plane classes is integral.

The same two hyperplanes cut out a divisor throughout the even family. On a general member both sections are smooth by Bertini, since the even sextics restrict to basepoint-free systems on the hyperplanes. Their union then supports no nonzero primitive class by [§3.1](03-geometric-support.md#31-divisor-support-and-its-source). Thus the divisor deforms while its primitive Gysin image disappears.

### Curve families and the parity of deformations

**Corollary.** Let an algebraic family of smooth curves on even sextics have a smooth incidence chart dominating the full even-sextic coefficient space. At a point where the coefficient projection is submersive, suppose two actual motions of the curve in the fixed fourfold have

\[
\operatorname{Tr}_C\bigl(s\wedge t\wedge\delta_C(A|_C)\bigr)\ne0
\]

for an odd sextic \(A\). Then the invariant primitive fourth cohomology of the geometric generic even sextic is divisor-supported.

**Proof.** The normal pairing is the curve-family two-form of [Chapter 3, §3.2](03-geometric-support.md). Close the family in the relative Hilbert scheme, choose a geometric generic component after finite base change if necessary, resolve, and take relative surface sections. Shrinking the base gives a smooth projective surface family with its universal curve correspondence. Nonvanishing of the pairing on a smooth chart is an open condition, so it holds generically on the dominating component. Average the correspondence under \(\tau\) and project away from the ambient hyperplane-square class. Since \(A\) represents an invariant \((3,1)\) class, the resulting primitive image is nonzero. This image is a polarizable subvariation, so the theorem makes it the whole invariant primitive variation. The correspondence is divisor-supported by Chapter 3. ∎

If \(T\) is the resulting smooth projective parameter surface, strictness gives \(h^{2,0}(T)\ge208\). The same argument requires at least 126 holomorphic two-forms for a parameter surface whose correspondence serves the residual variation in the one-reflection criterion below. These bounds concern a construction dominating the specified coefficient family; a surface with fewer two-forms may still detect classes on special fourfolds.

The parity distinction explains why dominance and the nonzero pairing are compatible. The residue volume form is \(\tau\)-odd, so invariant \(H^{3,1}(X)\) has odd numerators. Allowed embedded deformations have even numerators. Submersivity of the curve incidence projection therefore gives

\[
\delta_C(B|_C)=0\qquad(B\in S_6^+),
\]

while permitting \(\delta_C(A|_C)\ne0\) for odd \(A\). Indeed, a lift of the deformation of \(X\) to the incidence gives an ambient normal section of \(C\) mapping to \(B|_C\). Its connecting class is zero.

There is a useful restriction test before computing the trace. Put \(E_C^\pm=\operatorname{im}(S_6^\pm\to H^0(C,\mathcal O_C(6)))\). At such a submersive incidence point, the odd-numerator pairing factors through

\[
E_C^-/(E_C^-\cap E_C^+).
\]

In particular, it vanishes for every odd target if \(E_C^-\subseteq E_C^+\). One geometric sufficient condition is

\[
C\cap\tau C=\varnothing,
\qquad
H^1\bigl(\mathbb P^5,\mathcal I_{C\cup\tau C}(6)\bigr)=0.
\]

To prove this, prescribe a section on the disjoint union by \(A|_C\) on \(C\) and its \(\tau\)-translate on \(\tau C\). The cohomology vanishing extends that invariant section to a sextic on \(\mathbb P^5\); averaging the extension gives an even sextic with the same restriction to \(C\). Hence every odd restriction lies in \(E_C^+\). Thus a nonzero pairing in a dominating curve construction requires either intersection with the conjugate curve or failure of this degree-six interpolation condition.

**Example: an injective block projection.** Write the coordinate space as \(V_X\oplus V_Y\). If \(C\subset\mathbb P(W)\) and either projection \(W\to V_X\) or \(W\to V_Y\) is injective, every sextic on \(\mathbb P(W)\) extends to a pure-block sextic, which is even. Thus \(E_C^-\subseteq E_C^+\). The pairing vanishes at a submersive even-incidence point for every curve in such a linear subspace, independently of its degree and genus.

For equations \(E(c,u)=0\) defining a verified smooth incidence chart, with coefficient variables \(c\) and curve variables \(u\), submersivity is the finite rank condition

\[
\operatorname{im}(\partial_cE)\subseteq\operatorname{im}(\partial_uE),
\qquad
\operatorname{rank}[\partial_uE\ \partial_cE]
=\operatorname{rank}(\partial_uE).
\]

The relative kernel supplies actual curve motions through the chart. A tangent-rank calculation on an unverified or nonreduced incidence scheme does not establish the smoothness hypothesis.

### The one-reflection criterion

Retain the \(Y_2\) reflection \(r\) as well as \(\tau\). Take \(P=(X_0,X_1,X_2)\), \(Q=(Y_0,Y_1)\) and the singleton block \(Y_2\). The numerators of parity \(\rho\) correspond to the residual sector of characters \(\tau=1,\ r=-1\). Counting reduced monomials gives Hodge numbers \((126,492,126)\).

**Corollary.** A divisor supporting one nonzero residual class at the geometric generic point of the one-reflection family supports all \(744\) residual directions. At least one of its components has \(h^{2,0}\ge126\) on a resolution. Adjoining the Fano support for the \(r\)-invariants from [Chapter 3](03-geometric-support.md) gives support for \(H^4(X)^\tau\).

The coefficient dimension of this family is 158, by counting even-\(Y\), even-\(Y_{2}\) sextics. The preserving subgroup \(GL_{3}(X)\times GL_{2}(Y_{0},Y_{1})\times G_{m}(Y_{2})\) has dimension fourteen. Four outside Fermat orbit monomials, \(Y_{2}^{5}\cdot Y_{0},Y_{2}^{5}\cdot Y_{1},Y_{1}^{5}\cdot Y_{2},Y_{0}^{5}\cdot Y_{2}\), attain the upper bound \(158+18-14=162\). Its projective normal-form, saturated and quotient dimensions are therefore \((157,161,144)\). The two-reflection theorem of Chapter 3B imposes an additional \(X\) reflection. The [common quadratic theorem](03b-weighted-threefolds.md#3b16-two-moving-parameters-and-a-common-quadratic-form) reaches all \(744\) residual directions by a moving determinant without imposing that additional reflection. Its projective locus has dimension \(74\). None of this family, the two-reflection family or the \(127\)-dimensional quadratic-net family dominates the \(161\)-dimensional one-reflection locus.

### Strict growth and sectors

For other symmetry groups one can test the Higgs maps at a single member. The following criterion applies to weighted threefolds as well as fourfolds.

Use the [strict-growth lemma](03b-weighted-threefolds.md#strict-growth) with equal dimensions. In ordered bases indexed by \(I,J\), each multiplication below takes surviving indices to distinct indices in increasing order. In the graph of all these multiplications it suffices to cover the output indices and to have
\[
|N(S)|>|S|\qquad(\varnothing\ne S\subsetneq I).
\]
Then the images of every nonzero proper subspace span a space of strictly larger dimension.

One matching verifies the hypothesis. Suppose the graph has a perfect matching \(\mu:I\to J\), and draw an arrow \(i\to i'\) on \(I\) whenever \(i\) is joined to \(\mu(i')\). If this directed graph is strongly connected, the hypothesis holds. Indeed \(\mu(S)\) consists of \(|S|\) neighbors of \(S\), and if \(S\) had no other neighbor, no arrow would leave \(S\). When \(I=J\) and the relation is symmetric, a closed path of odd length through every vertex exactly once is such a certificate. Take \(\mu\) to be its successor map. The arrows then include the two-step translation along the path, which is transitive because the length is odd.

**Sectors at the Fermat member.** Let \(P\) be \(\mathbb P^5\) or \(\mathbb P(1,1,1,1,2)\), with coordinates \(z_i\) of weights \(w_i\), and let \(F_0=\sum_iz_i^{6/w_i}\). Call a monomial *reduced* if no exponent exceeds four and the exponent of a variable of weight two is at most one. The reduced monomials are a basis of the Jacobian ring of \(F_0\), and in the lexicographic order of exponents multiplication by a monomial is strictly increasing.

Let \(G\) be a finite group of diagonal matrices fixing \(F_0\), let \(\mathcal B_G\) be the family of smooth \(G\)-invariant sextics, and let \(\chi:G\to\{\pm1\}\) be a character. Write \(V_\chi\) for the part of the primitive middle cohomology of the members on which \(G\) acts through \(\chi\). It is a rational sub-variation over \(\mathcal B_G\). Let \(\delta\) be the character of the product of the coordinates. By the character formulas of [Chapter 3, §3.3](03-geometric-support.md#finite-quotients-beyond-reflections) and [Chapter 3D, §3D.1](03d-hodge-loci.md#3d1-invariant-sections-and-the-dimension-count), the residue of a monomial numerator lies in \(V_\chi\) exactly when the monomial has character \(\chi\delta^{-1}\). Let \(\mathcal U_k\) be the set of reduced monomials of weighted degree \(k\) with this character, and let \(\mathcal T\) be the set of reduced \(G\)-invariant monomials of degree six.

At \(F_0\) the Hodge pieces of \(V_\chi\) have the bases \(\mathcal U_0,\mathcal U_6,\mathcal U_{12},\ldots\), in order of decreasing first Hodge index. The two extreme pieces are nonzero only when \(\chi=\delta\): one is spanned by the constant monomial, the other by the socle monomial, whose character is \(\delta^{-2}\), and \(\chi\) is its own inverse. For a threefold, \(\chi\ne\delta\) gives \(H^{3,0}[\chi]=0\). The [threefold criterion](03-geometric-support.md#threefold-fibers) still requires geometric support. The remaining pieces have types \((2,1),(1,2)\) for a threefold and \((3,1),(2,2),(1,3)\) for a fourfold. Call the first of them the upper piece and the last the lower piece. Their bases are \(\mathcal U_6\) and, respectively, \(\mathcal U_{12}\) or \(\mathcal U_{18}\), and division into the socle monomial is a bijection between the two. The Higgs maps of \(\mathcal B_G\) at \(F_0\) are spanned by the multiplications by the monomials of \(\mathcal T\), up to nonzero scalars, a product that is not reduced being zero.

**Sector alternative.** Suppose \(\chi\ne\delta\). Join an upper monomial to every lower monomial obtained by multiplying it by one element of \(\mathcal T\) for a threefold or two for a fourfold. For a fourfold suppose also that every middle monomial is a product \(u\cdot t\) with \(u\in\mathcal U_6\) and \(t\in\mathcal T\). If the graph satisfies the strict-growth condition, the only graded endomorphisms commuting with the Higgs maps at \(F_0\) are scalars. After any smooth connected dominant base change of \(\mathcal B_G\) every flat Hodge endomorphism of \(V_\chi\) is scalar and every real subvariation is zero or the whole sector.

*Proof.* The zero sector is immediate. Otherwise subtract an eigenvalue on the upper piece from a commuting endomorphism. If the resulting upper map is nonzero, its kernel and image are both nonzero proper subspaces. The upper-to-lower products carry them into the kernel and the image of the lower map, respectively. By strict growth both dimensions would increase, contrary to rank-nullity since the end pieces have equal dimension. Hence the upper map vanishes. Generation gives vanishing on the remaining pieces.

Strict growth persists on a Zariski-open neighborhood of \(F_0\). Indeed failure in rank \(r\), for \(0<r<n=|\mathcal U_6|\), means that all products send some \(r\)-plane into an \(r\)-plane. This is a closed incidence in the product of two relative Grassmannians of the graded Jacobian bundles, proper over the base. Failure to span a piece is also closed. At a submersive point over this open set the scalar argument applies. Alternatively, a real subvariation has equal upper and lower ranks by Hodge symmetry, hence both are zero or both are full by strict growth. In the fourfold case generation of the middle and its dual, injectivity into the collection of lower pieces under all Higgs maps, give the same alternative there. ∎

The following sectors satisfy the hypotheses. Here \(\tau\) is the global involution, \(r\) the reflection of \(Y_2\), and \(s_i\) the paired sign of \((X_i,Y_i)\).

| Ambient space | Generators of \(G\) | \(\chi\) on the generators | Hodge numbers of \(V_\chi\) | \(\lvert\mathcal T\rvert\) |
| --- | --- | --- | --- | ---: |
| \(\mathbb P(1,1,1,1,2)\) | \(\sigma=(1,1,-1,-1;1)\) | \(-1\) | \((48,48)\) | 55 |
| \(\mathbb P(1,1,1,1,2)\) | \(g=(\omega^2,\omega^2,\omega,1;1)\) | \(1\) | \((33,33)\) | 35 |
| \(\mathbb P^5\) | \(\tau\) | \(1\) | \((208,866,208)\) | 218 |
| \(\mathbb P^5\) | \(\tau,\ r\) | \(1,\ -1\) | \((126,492,126)\) | 144 |
| \(\mathbb P^5\) | \(\tau,\ s_0,\ s_1,\ s_2\) | \(1,\ 1,\ 1,\ 1\) | \((58,230,58)\) | 68 |
| \(\mathbb P^5\) | \(\tau,\ s_2\) | \(1,\ -1\) | \((100,424,100)\) | 118 |
| \(\mathbb P^5\) | \(\tau,\ s_2\) | \(1,\ 1\) | \((108,442,108)\) | 118 |

The first two rows are the sectors of the weighted threefold theorem of [Chapter 3B](03b-weighted-threefolds.md#3b1-the-weighted-threefold-theorem) and of the order-three theorem of [Chapter 3D, §3D.4](03d-hodge-loci.md#3d4-order-three-weighted-sextics). For the second, the alternative gives the conclusion of the [Higgs lemma of §3D.3](03d-hodge-loci.md#3d3-one-moving-class-and-the-higgs-field). The third and fourth rows are the sectors of the theorem and of the one-reflection corollary above. The fifth is the part of the \(Y\)-even cohomology that the paired-sign corollary of [§3B.9](03b-weighted-threefolds.md#3b9-paired-signs) leaves. The last two rows together make up \(H^4(X)_{\rm prim}^\tau\) for an even sextic that is also even in the pair \((X_2,Y_2)\).

The script below checks the matching, the strong connectivity, generation of the middle piece for fourfolds, and the counts in the table. The arguments of `sector` are the weights, the largest reduced exponents, the conditions defining \(\mathcal U_k\) and \(\mathcal T\), and the number of Higgs maps composed.

```python
from itertools import product

def sector(weights, caps, kappa, invariant, steps):
    def monomials(k, test):
        return [e for e in product(*(range(c + 1) for c in caps))
                if sum(w * x for w, x in zip(weights, e)) == k and test(e)]
    mul = lambda a, b: tuple(x + y for x, y in zip(a, b))
    T = monomials(6, invariant)
    U = {k: monomials(k, kappa) for k in (6, 12, 18)}
    maps = set(T) if steps == 1 else {mul(s, t) for s in T for t in T}
    J = {u: j for j, u in enumerate(U[6 * steps + 6])}
    joined = [sorted({J[mul(u, m)] for m in maps if mul(u, m) in J}) for u in U[6]]
    n, mate = len(joined), {}
    def augment(i, seen):
        for j in joined[i]:
            if j not in seen:
                seen.add(j)
                if j not in mate or augment(mate[j], seen):
                    mate[j] = i
                    return True
        return False
    assert len(J) == n and all(augment(i, set()) for i in range(n))
    arrows = [{mate[j] for j in joined[i]} for i in range(n)]
    reverse = [{i for i in range(n) if k in arrows[i]} for k in range(n)]
    for graph in (arrows, reverse):
        seen, stack = {0}, [0]
        while stack:
            for k in graph[stack.pop()] - seen:
                seen.add(k)
                stack.append(k)
        assert len(seen) == n
    if steps == 2:
        assert set(U[12]) <= {mul(u, t) for u in U[6] for t in T}
    return n, len(U[12]), len(T)

odd = lambda *index: lambda e: sum(e[i] for i in index) % 2 == 1
even = lambda *index: lambda e: sum(e[i] for i in index) % 2 == 0
both = lambda *tests: lambda e: all(test(e) for test in tests)
cubic = lambda c: lambda e: (2 * e[0] + 2 * e[1] + e[2]) % 3 == c

threefold = ((1, 1, 1, 1, 2), (4, 4, 4, 4, 1))
assert sector(*threefold, odd(2, 3), even(2, 3), 1) == (48, 48, 55)
assert sector(*threefold, cubic(1), cubic(0), 1) == (33, 33, 35)

fourfold = ((1,) * 6, (4,) * 6)
Y, pairs = (3, 4, 5), both(even(0, 3), even(1, 4), even(2, 5))
assert sector(*fourfold, odd(*Y), even(*Y), 2) == (208, 866, 218)
assert sector(*fourfold, both(odd(*Y), even(5)), both(even(*Y), even(5)), 2) == (126, 492, 144)
assert sector(*fourfold, both(odd(*Y), pairs), both(even(*Y), pairs), 2) == (58, 230, 68)
assert sector(*fourfold, both(odd(*Y), odd(2, 5)), both(even(*Y), even(2, 5)), 2) == (100, 424, 118)
assert sector(*fourfold, both(odd(*Y), even(2, 5)), both(even(*Y), even(2, 5)), 2) == (108, 442, 118)
```

For every fourfold row, a divisor supporting one nonzero class in the complexification of \(V_\chi\) at the geometric generic point supports the whole sector by the intersection argument above. The [rational realization argument](03b-weighted-threefolds.md#regular-frames-and-rational-primitives) uses a differential module in place of the variation.

### Varying the diagonal coefficients

The same conclusion holds for some families of much smaller dimension. Let \(D\) be a fixed \(G\)-invariant sextic of the appropriate weights. Consider the smooth members of
\[
 \sum_i a_i\cdot z_i^{6/w_i}+c\cdot D(z).
\]
Suppose that at Fermat the multiplications by the reduced monomials occurring in \(D\) have only scalar commuting graded endomorphisms on the sector. Then every flat Hodge endomorphism on a smooth connected dominant base change is scalar. In particular it suffices for \(D\) to contain every element of \(\mathcal T\) in a row of the table.

*Proof.* A local analytic section at a submersive point gives a flat Hodge endomorphism on an open ball in the coefficient family. Continue along a path in its smooth locus to a neighborhood of \(a_i=1,\ c=0\). Preservation of the Hodge filtration continues by the holomorphic identity theorem, and likewise for the conjugate filtration.

Along \(c=0\), choose roots locally and put \(z_i=a_i^{-w_i/6}\cdot x_i\). This identifies the family with the constant Fermat family, so the endomorphism is constant. The \(c\)-directions become \(D((a_i^{-w_i/6}\cdot x_i)_i)\). Their span contains each monomial of \(D\), since distinct monomials give distinct characters of the scaling torus. The constant endomorphism thus commutes with every indicated multiplication, proving scalarity. ∎

**The two blocks of three.** In the full even sector it suffices to have the \(38\) reduced pure-block sextics and **one** reduced mixed even monomial. Here is a direct verification. Let \(u,v\) be distinct reduced odd sextics. Choose \(i\) with \(u_i>v_i\). In the block containing \(i\) take a pure sextic \(t\) with \(t_i=4-v_i\) and all \(t_j\le4-v_j\). There is room since that block of \(v\) has degree at most five. Then \(t\cdot u=0\) and \(t\cdot v\ne0\). Surviving products under \(t\) are distinct. Preservation of all these kernels forces the upper endomorphism to be diagonal.

Within a fixed bidegree the monomials are connected by moving one factor within a block. Two such neighbors have a common reduced multiple obtained from each by a pure sextic in that block. Indeed their maximum in the block has degree \(d+1\) and can be filled to \(d+6\le11\) under the three caps of four. Their diagonal entries therefore agree. Write the mixed monomial in bidegree \((2,4)\), interchanging blocks if necessary. For each \(d=1,3\) it has a surviving product with some upper monomial of bidegree \((d,6-d)\), since the remaining capacities are ten and eight. The same product is obtainable from an upper monomial of first degree \(d+2\) by a pure sextic in the second block. This identifies the scalars for \(1,3,5\). Pure sextics alone generate the next two pieces from their predecessors, since one block of every such monomial has degree at least seven.

## 4.5 Coefficient variation and pole order

The coefficient-raising identity of [Chapter 2](02-explicit-constructions.md) gives a second propagation argument over the generic coefficient field. Differentiating in an even sextic direction \(C\) takes a certificate for \((q,A)\) to one for \((q+1,AC)\), preserving the reduced denominator support.

Over the universal coefficient field, the direction \(\dot{F}=C\) is a derivation. It extends uniquely to every finite separable coefficient extension in characteristic zero. Applying the identity there and then the normalized trace of Chapter 1B produces a certificate over the original field. Thus an analytic choice of solutions is unnecessary, but a generic family is necessary.

Every odd monomial of degree \(6\cdot q\) is a product of an odd sextic and \(q-1\) even sextics. To prove this, let its total \(Y\)-degree be \(s\), and choose \(b\in \{1,3,5\}\) congruent to \(s\) modulo six. Select \(b Y\) factors and \(6-b X\) factors for the odd sextic; there are enough since both remaining totals are nonnegative multiples of six. Group the remaining \(Y\) factors into all-\(Y\) sextics and the remaining \(X\) factors into all-\(X\) sextics. Iterating the raising identity and taking linear combinations proves the all-positive-\(q\) assertion.

## 4.6 Quotient representations and extension obstructions

An auxiliary quotient must both have divisor-supported cohomology and reach the required representation of the covering variety. The averaging ideal of §3.1 separates these two conditions: a new correspondence can enlarge the supported image, whereas changing a residue representative within an existing quotient does not enlarge its averaging ideal.

To apply §4.4 to a given coefficient space, the support construction must dominate that space. The following calculations determine the dimensions and cohomological images of the paired-sign and natural cubic-cover constructions, then compare the source and target dimensions of a direct Fano-extension density test.

### The transcendental part of the surface fibers

The dimension gap is explicit. Paired signs and global \(Y\)-evenness leave 74 coefficients, since for pair degrees \(2k_i\) their monomial count is
\[
\frac12\sum_{k_0+k_1+k_2=3}
\left(\prod_i(2k_i+1)+1\right)=74.
\]
The diagonal torus preserves this space and the twelve off-diagonal Fermat orbit derivatives lie outside it, so its block-linear saturation has affine dimension \(74+12=86\), against 236 for all even sextics. No construction confined to these symmetries can dominate the full coefficient space.

The fibers show what is lost geometrically. Write an arbitrary even sextic as
\[
F=\sum_{j=0}^3F_{6-2j,2j}(X,Y).
\]
Fix \(c_i=(Y_i/X_i)/(Y_0/X_0)\), with \(c_0=1\), and quotient by \(\tau\). With \(b=(Y_0/X_0)^2\), the surface over these passive parameters compactifies to
\[
\sum_{j=0}^3 b^jr^{3-j}F_{6-2j,2j}(X,cX)=0
\quad\text{in}\quad\mathbb P^2_X\times\mathbb P^1_{(b:r)}.
\]
Its bidegree is \((6,3)\). For general coefficients it is smooth, with
\[
K=\mathcal O(3,1),\qquad q=0,\qquad p_g=20.
\]
Indeed, at fixed nonzero \(c_i\) every degree-six \(X\)-monomial occurs in each coefficient of \(b^jr^{3-j}\), so the original coefficient space surjects onto the complete \((6,3)\) linear system. Bertini and adjunction apply. Paired signs replace \(X_i\) by \(u_i=X_i^2\), giving bidegree \((3,3)\) and \(p_g=2\). The additional order-three quotient of §4.2 removes the two holomorphic forms, giving \(p_g=0\). The sequence
\[
20\quad\longrightarrow\quad2\quad\longrightarrow\quad0
\]
records the dimensions of holomorphic two-forms after the successive quotients.

Even on the smooth \((3,3)\) surface, the nontrivial order-three characters remain substantial. Its Euler number is 36 and \(b_2=34\), while its free quotient has \(b_2=10\). Each nontrivial complex eigenspace therefore has dimension twelve; the characters of the holomorphic forms give Hodge dimensions \((1,10,1)\). The ten-dimensional invariant eigenspace is entirely algebraic; the other two contain holomorphic two-forms. Thus \(P=H^2_\eta(S)\) retains both nontrivial characters. This excludes a proof by vanishing of the whole fiber sector. By [Chapter 1A](01a-generic-fiber.md#1a2-the-middle-degree-theorem), a particular class may still vanish after taking cohomology in the two base variables or passing to the image in rational cohomology.

Without the extra diagonal symmetry, the paired cubic has coefficients of degree at most three in \(b\); its Jacobian coefficients have degrees at most twelve and eighteen. A minimal Weierstrass model with fundamental line bundle \(\mathcal O_{\mathbb P^1}(n)\) has \(\chi(\mathcal O)=n\) and canonical bundle pulled back from \(\mathcal O(n-2)\); see [Schütt–Shioda, §§6.6 and 8.2](https://arxiv.org/abs/0907.0298). The minimal degree-\((12,18)\) case has \(n=3\) and Kodaira dimension one, so the surface is not dominated by a family of rational curves with passive parameters fixed. Coprime coefficients and an exact degree-eighteen coefficient give a useful minimality criterion: they exclude nonminimality at finite places and infinity, respectively.

### The natural cubic cover and its standard representation

There is a second useful reduction for every even sextic. Let
\[
B=\mathbb P^2_X\times\mathbb P^2_Y,\qquad
(a,b,c,d)=(F_{6,0},F_{4,2},F_{2,4},F_{0,6}).
\]
Along the line \([\lambda X:\mu Y]\), the quotient \(Q=X/\tau\) has equation
\[
a+bt+ct^2+dt^3=0,\qquad t=(\mu/\lambda)^2,
\]
on the corresponding trivializations. Its discriminant is the section of \(\mathcal O_B(12,12)\)
\[
\Delta=b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd.
\]
For a general sextic, the cubic cover has monodromy \(S_3\): it is connected, and its general branch points have simple ramification. On the open \(B^\circ\) where it is étale, its rank-three permutation local system splits as
\[
\mathbb Q\oplus V_{\mathrm{std}},
\]
where \(V_{\mathrm{std}}\) is the rank-two standard representation. The weight-four part contributed by the constant summand comes from \(H^4(B)\), hence is algebraic. Up to boundary-supported classes, the primitive problem therefore requires the standard summand. The discriminant double cover carries the sign representation, and \(V_{\mathrm{std}}^{A_3}=0\). Pulling the standard local system to that cover splits it over \(\mathbb C\) into two nontrivial cubic characters; it does not make it constant.

The quotient \(Q\) itself is not uniruled. The fixed locus of \(\tau\) consists of the two smooth plane sextic curves \(X\cap\{X=0\}\) and \(X\cap\{Y=0\}\). The tangent eigenvalues there are \((1,-1,-1,-1)\), of age \(3/2\); elsewhere the action is free. Thus the quotient has terminal transverse singularities \(\frac12(1,1,1)\) and torsion canonical class. [Kollár–Larsen, Theorem 2](https://arxiv.org/pdf/math/0701466) gives Kodaira dimension zero and nonuniruledness of a smooth projective model.

Let \(Z\) be a smooth equivariant projective model of the \(S_3\)-Galois closure. The subgroup quotients which could serve the standard representation are determined without computing their equations:

| Subgroup \(K\subset S_3\), up to conjugacy | \(\dim V_{\mathrm{std}}^K\) | Quotient |
| --- | ---: | --- |
| \(1\) | 2 | \(Z\), which dominates \(Q\) generically finitely |
| \(C_2\) | 1 | A model of \(Q\) |
| \(A_3\) | 0 | The discriminant double cover |
| \(S_3\) | 0 | The rational base \(B\) |

The first two quotients are not uniruled: uniruledness of \(Z\) would descend through its generically finite map to \(Q\). The other two have no standard invariants. Consequently no collection of uniruled intermediate quotients of this natural Galois closure can serve \(V_{\mathrm{std}}\) through the averaging ideal of §3.1. This is a restriction on that quotient strategy. As the surface-fibration corollary shows, nonuniruledness itself is compatible with divisor support.

### A dimension obstruction to the direct Fano-extension density test

Another possible source of cycles is a containing Fano variety: vary it while keeping the section fixed, find rational Hodge classes on it, and restrict their algebraic representatives. This is the strategy of [Voisin's threefold argument](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). Its direct ordinary extension to a sextic fourfold has a dimension obstruction. A one-coordinate extension is a fivefold, whose middle cohomology has odd weight and supplies no middle \(p,p\) classes. Consider instead the two-coordinate extension

\[
X=Y\cap\{u=v=0\},\qquad Y=\{G=0\}\subset\mathbb P^7,
\]

where \(Y\) is a smooth sextic sixfold, \(G|_{u=v=0}=F\), and the involution has the original three positive and three negative eigendirections plus signs \((\epsilon_u,\epsilon_v)\). Let \(R(G)\) be its Jacobian ring. The residue identification includes the determinant character:

\[
H^{6-p,p}(Y)_{\mathrm{prim}}^\sigma
\simeq R(G)_{6(p+1)-8}^{\det\sigma},
\qquad \det\sigma=-\epsilon_u\epsilon_v.
\]

Thus an invariant \((3,3)\) class is represented by \(Q\in R_{16}^{\det\sigma}\), and its first-order Hodge condition in a fixed-section direction \(g\) is multiplication

\[
g\longmapsto Qg\in R_{22}^{\det\sigma}
\simeq H^{2,4}(Y)^\sigma.
\]

The required surjectivity is impossible by dimension. Exact monomial counts give:

| Signs on \((u,v)\) | Invariant sextic coefficients | Fixed-section directions | After pointwise-fixing coordinate changes | \(h^{2,4}(Y)^\sigma\) |
| --- | ---: | ---: | ---: | ---: |
| \((+,+)\) or \((-,-)\) | 883 | 647 | at most 637 | 6503 |
| \((+,-)\) | 868 | 632 | at most 624 | 6596 |

There are 236 invariant sextic coefficients on the fixed \(\mathbb P^5\), explaining the subtraction in the third column. The equivariant projective transformations fixing that \(\mathbb P^5\) pointwise have dimension ten for equal normal signs and eight for opposite signs. They contribute trivial Hodge variation. Even the unquotiented dimensions 647 and 632 are already too small, so the conclusion does not depend on this refinement.

For reproducibility, if \(a+b=8\) are the positive and negative coordinate counts, the first numeric column is

\[
\sum_{\substack{0\le j\le6\\j\text{ even}}}
\binom{j+b-1}{b-1}\binom{6-j+a-1}{a-1}.
\]

The last column counts degree-ten monomials with each exponent at most four and polynomial character \((-1)^b\), rather than invariably taking polynomial character \(+1\). This is the determinant twist above; complex conjugation identifies the \((4,2)\) and \((2,4)\) dimensions. The equivariant Koszul formula makes these counts constant on the smooth invariant locus. The same calculation gives \(h^{5,1}(Y)^\sigma=155\) and 170, respectively. The command `python3 scripts/verify-extension-dimensions.py` reconstructs these counts by exact monomial enumeration.

Consequently this fixed-section sixfold construction cannot provide the full invariant Hodge-bundle submersion used to obtain dense rational middle Hodge classes in the Voisin argument. The dimension bound concerns that density map: it gives no obstruction to divisor support from independently supplied cycles, smaller subvariations or different ambient geometry.

A similar deficit persists for moving weighted-Fano fourfold extensions of a general even sextic, where the Hodge conjecture for rational \((2,2)\)-classes holds directly by [Chapter 3, §3.2](03-geometric-support.md) and the section inside \(X\) is allowed to move:

- The double cover \(W_6=\{H_1(Z)=0,\;F(Z)+tA_3(Z)+t^2=0\}\subset\mathbb P(1^5,3)\) of a moving hyperplane is a smooth Fano fourfold of index two with \((h^{3,1},h^{2,2})=(70,382)\). The moving pairs \((H_1,A_3)\) have dimension \(40\) against \(h^{3,1}=70\); restricting to \(\tau\)-equivariant families gives \(18\) parameters against \(h^{3,1}(W_6)^\tau=32\), or \(21\) against \(38\), according to the \(\tau\)-parities of \(H_1\) and \(t\).
- The double cover \(W_{(2,6)}=\{Q_2(Z)=0,\;F(Z)+tA_3(Z)+t^2=0\}\subset\mathbb P(1^6,3)\) of a moving quadric fourfold is a smooth Fano fourfold of index one with \((h^{3,1},h^{2,2})=(196,912)\). The moving pairs \((Q_2,A_3)\) modulo \(Q_2S_1\) have dimension \(20+50=70\) against \(h^{3,1}=196\); restricting to \(\tau\)-equivariant families gives \(36\) parameters (for \(\tau\)-even \(Q_2\)) or \(33\) (for \(\tau\)-odd \(Q_2\)) against \(h^{3,1}(W_{(2,6)})^\tau=98\).

Both counts are reconstructed by `python3 scripts/verify-extension-dimensions.py`.

The same comparison of dimensions can be favorable for the threefold fibers of a pencil. For a weighted Calabi–Yau threefold with a symmetry moving its holomorphic form, [Chapter 3D](03d-hodge-loci.md) computes the count for a divisor class on an invariant surface section and proves support of the invariant sector when the count is positive, one such class moves with nonzero Abel–Jacobi derivative, and the Higgs field admits only scalar symmetries.

### A dimension count for surface sections of the fourfold

The count of Chapter 3D can also be made on the fourfold itself, and there it is unfavorable. Let \(h_1,h_2\) be forms of degrees \(e_1\le e_2\) and \(Y\)-parities \(\kappa_1,\kappa_2\), cutting a smooth surface \(D=X\cap\{h_1=h_2=0\}\) on a smooth even sextic. Then \(N_{D/X}=\mathcal O_D(e_1)\oplus\mathcal O_D(e_2)\) and \(K_D=\mathcal O_D(e_1+e_2)\). Put \(A=\mathbb C[Z]/(F,h_1,h_2)\). The motions of \(D\) through \(\tau\)-stable sections of the fixed fourfold, and the \(\tau\)-invariant two-forms, are

\[
A_{e_1}^{\kappa_1}\oplus A_{e_2}^{\kappa_2}
\qquad\text{and}\qquad
H^{2,0}(D)^\tau\simeq A_{e_1+e_2}^{-\kappa_1\kappa_2}.
\]

The second identification is through the residues of \(\sigma\,\Omega/(Fh_1h_2)\), and its sign is the action of \(\tau\) on \(\Omega\). A \(\tau\)-invariant divisor class on \(D\) stays of type \((1,1)\) to first order along the kernel of a map from the first space to the dual of the second. Where the locus of pairs \((X,D)\) carrying the class is cut out transversally, its fibers over the even sextics have dimension equal to the difference of the two dimensions, and it does not dominate the even sextics when the difference is negative.

Curves of one class on \(D\) form a linear system, which carries no two-forms. A parameter surface for the curve-family corollary of §4.4 therefore needs two independent motions of \(D\), so the difference must be at least two. The parity-graded Hilbert series of \(A\) is

\[
\frac{(1-t^6)(1-s^{a_1}t^{e_1})(1-s^{a_2}t^{e_2})}{(1-t)^3(1-st)^3},
\]

where \(s\) marks odd degree in \(Y\) and \(a_i\) is \(0\) or \(1\) as \(h_i\) is \(Y\)-even or \(Y\)-odd. The difference is negative for all \(e_1\le e_2\le4\). Its largest value over the parities is:

| \((e_1,e_2)\) | \((1,1)\) | \((1,2)\) | \((1,3)\) | \((1,4)\) | \((2,2)\) | \((2,3)\) | \((2,4)\) | \((3,3)\) | \((3,4)\) | \((4,4)\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Motions minus invariant two-forms | \(-1\) | \(-6\) | \(-12\) | \(-24\) | \(-22\) | \(-54\) | \(-93\) | \(-118\) | \(-216\) | \(-379\) |

The best case is two linear forms of the same parity: two motions against three invariant two-forms. For linear sections that are not \(\tau\)-stable, \(h^0(N_{D/X})=8\) and \(p_g(D)=10\). The command `python3 scripts/verify-extension-dimensions.py` reconstructs the table.

This count concerns classes whose locus is cut out transversally, on complete-intersection surfaces of these degrees. It gives no obstruction to loci of excess dimension, to surfaces that are not complete intersections, to curve families constructed directly as in [Chapter 3B](03b-weighted-threefolds.md), or to Hodge loci on a second fourfold cut by singular quadric sections as in [Chapter 3D, §3D.8](03d-hodge-loci.md#3d8-split-quadric-sections-and-a-paired-exchange-fourfold-family).

## 4.7 Plane sections and moving points

Projection from a line contained in a smooth sextic fourfold gives a rank-twelve test for an individual class. For an even sextic the center can be chosen invariant, and the test for invariant classes descends to a rational function field in three variables.

### Lines on the sextic

The scheme of lines on every sextic fourfold in \(\mathbb P^5\) is nonempty and connected by [Debarre and Manivel, Theorem 2.1(b)–(c)](https://arxiv.org/pdf/alg-geom/9611033#page=2), since \(\delta_-=\min\{8-7,5-2-1\}=1\). When the line scheme has the expected dimension, [Borcea, Theorem 4.1](https://msp.org/pjm/1990/143-1/pjm-v143-n1-p03-p.pdf#page=10) proves connectedness using the Koszul resolution on the Grassmannian.

For an even equation there is a direct construction. The line joining \([a:0]\) to \([0:b]\) lies on \(X\) precisely when the four bihomogeneous parts of \(F\) vanish at \((a,b)\). On \(\mathbb P^2\times\mathbb P^2\) with hyperplane classes \(h,k\) their intersection product is
\[
6h\cdot(4h+2k)\cdot(2h+4k)\cdot6k=720h^2\cdot k^2.
\]
This forces a common zero for every even equation. For a general even equation the four sections vary independently in base point free systems, so Bertini gives 720 reduced points. These are all the \(\tau\)-fixed lines on a general member, since a stable two-dimensional subspace either splits between the blocks or lies in one block, and the two fixed plane sextics contain no lines.

**Proposition.** On a general even sextic the lines form a smooth connected curve and sweep out a surface.

*Proof.* Away from the joins, one of the projections of the two-dimensional subspace to a coordinate block is injective. Pure sextics in that block then restrict onto all seven binary coefficients. Thus the incidence there is a projective bundle over an open of the Grassmannian, and generic smoothness gives smooth fibers of dimension \(8-7=1\) wherever nonempty.

At a join with coordinates \(x,y\) in the two blocks, the four normal partials of \(F\) restrict to two arbitrary \(y\)-even and two arbitrary \(y\)-odd binary quintics. This follows by taking the four terms linear in the normal coordinates. The differential of restriction sends four linear forms to the sum of their products with the corresponding quintics. It is onto for the choice
\[
x^5,\quad x^3\cdot y^2,\quad x^2\cdot y^3,\quad y^5.
\]
The four conditions at a join are independent, so the incidence of joins is a projective bundle over \(\mathbb P^2\times\mathbb P^2\) of the same dimension as the coefficient space. Its rank-deficient locus therefore misses a general equation. This proves smoothness of the curve also at the fixed lines. A curve of distinct lines sweeps a surface. ∎

In particular, the union of the lines has codimension two and cannot support a nonzero \((3,1)\) class. The [index-one construction](02-explicit-constructions.md#24b-the-lines-on-a-complete-intersection-of-index-one) uses the union as a divisor. Here we use a single line as a center of projection.

### The residual quintic

For any smooth sextic \(X\), choose a line \(\ell\subset X\) and write the coordinates as \((x,y,z_0,z_1,z_2,z_3)\) with \(\ell=\{z=0\}\). Projection gives
\[
f:\widehat X=\operatorname{Bl}_\ell X\longrightarrow\mathbb P^3.
\]
The ambient blowup is a plane bundle. Over \(L=(1,u,v,w)\), write \(z=t\cdot L\) in its plane with coordinates \([x:y:t]\). Smoothness along \(\ell\) gives multiplicity one there, so the strict transform has equation
\[
G(x,y,t)=F(x,y,t\cdot L)/t=0 .
\]
The map is dominant since every residual plane quintic is nonempty. Generic smoothness and Bézout give a smooth geometrically integral plane quintic \(C\) over \(E=\mathbb C(u,v,w)\). Its genus is six, so \(V=H^1_{\mathrm{dR}}(C/E)\) has rank twelve.

**Corollary (plane-section criterion).** For \(\alpha\in H^4(X,\mathbb C)\) let \(\xi_\ell(\alpha)\) denote restriction of its pullback to the generic curve, in \(H^3_\nabla(E,V)\). Then

- \(\xi_\ell(\alpha)=0\) exactly when the pullback is supported over a proper closed subset of \(\mathbb P^3\).
- \(\alpha\) is divisor-supported exactly when
  \[
  \xi_\ell(\alpha)=\partial[(\eta_p)_p]
  \]
  for a finite tuple of closed two-forms on the point fields with trace sum zero. For type \((3,1)\) one may require holomorphic two-forms on smooth projective models.
- For a rational class of type \((2,2)\), algebraicity is equivalent to \(\xi_\ell(\alpha)=0\).

*Proof.* Apply the [corollary on curve fibrations](03-geometric-support.md#curve-fibrations-of-fourfolds). Its trace hypothesis holds for every class since \(H^2(\mathbb P^3)\) is generated by the hyperplane class. Divisor support is unchanged by pullback to the blowup by §3.1. The displayed formula is the [moving-point criterion](01a-generic-fiber.md#1a3-moving-points-on-a-curve). ∎

One can also project from a line transverse to \(X\). Blowing up the six points of intersection gives six sections and the generic fiber is a smooth plane sextic by Bertini and transversality. Its genus is ten and the same criterion applies with rank twenty.

### Which points can contribute?

For the contained line, the exceptional divisor \(B\) is a \(\mathbb P^2\)-bundle over \(\ell\). On \(C\) it cuts out the single closed point \(p_\infty\) of degree five given by \(t=0\). Indeed the binary quintic \(G(x,y,0)\) is nonzero over \(E\), and the generic fiber of the integral divisor \(B\) is integral.

**Proposition.** The Picard group of \(C\) over \(E\) is generated by \(\mathcal O_C(1)\). Every closed point is cut out on \(C\) by a plane curve of degree \(m\) and has degree \(5m\). In the moving-point criterion each coefficient can be taken to have trace zero separately.

*Proof.* A divisor on \(C\) extends by closure to a Cartier divisor on the smooth \(\widehat X\). By Lefschetz and the blowup formula, \(\operatorname{Pic}(\widehat X)\) is generated by the pullback \(H\) of the hyperplane class and by \(B\). Their difference is \(f^*\mathcal O(1)\), so both restrict to the plane class. A point \(p\) is therefore linearly equivalent to \(m\cdot p_\infty\), and the restriction sequence of the plane quintic lifts its defining section to a form of degree \(m\).

For a tuple \((\eta_p)_p\) with trace sum zero, put \(\beta_p=\operatorname{Tr}_{E_p/E}(\eta_p)/[E_p:E]\), where \(E_p=\kappa(p)\). Subtract the pullback of \(\beta_p\) at each \(p\). The removed tuple is
\[
\sum_p\beta_p\cdot(p-m_p\cdot p_\infty),\qquad m_p=[E_p:E]/5,
\]
since \(\sum_p m_p\cdot\beta_p=0\). Writing \(p-m_p\cdot p_\infty=\operatorname{div}(g_p)\), the closed absolute forms \(\beta_p\wedge d\log g_p\) lift these residues. Their [boundary](01a-generic-fiber.md#which-motions-contribute) is zero. ∎

For a class coming from \(X\), it suffices to use point fields whose smooth projective models carry nonzero holomorphic two-forms. Indeed, if the class is supported, the [Gysin description](03-geometric-support.md#31-divisor-support-and-its-source) supplies coefficients from the \(H^2\) of resolutions of horizontal divisors. Images of dimension at most two miss the generic fiber. If \(h^{2,0}=0\), the whole \(H^2\) is algebraic by Lefschetz and vanishes on the function field. Thus one may omit \(p_\infty\), since \(B\) is rational. The trace sum of the retained representatives is exact by the fiber trace. If the tuple is nonempty, subtract this sum divided by the degree at one retained point, pulling back from \(E\). This makes the trace sum zero as forms without changing the boundary. In type \((3,1)\) the coefficients themselves can be holomorphic, and each trace already vanishes because \(\mathbb P^3\) has no holomorphic two-forms.

### The residue in the connection

Use the volume form in the indicated coordinate order, and write \(\Omega_2\) for the projective volume form in \(x,y,t\). For \(\alpha=\operatorname{Res}_X(A\cdot\Omega/F^{q+1})\), \(q=1,2\), the class \(\xi_\ell(\alpha)\) is represented by
\[
du\wedge dv\wedge dw\ \otimes\
\operatorname{Res}_C\frac{t^{2-q}\cdot A(x,y,t\cdot L)\cdot\Omega_2}{G^{q+1}}.
\]
Indeed the volume pulls back to \(t^3\cdot du\wedge dv\wedge dw\wedge\Omega_2\), while the denominator contributes \(t^{q+1}\). Hence the transformed form has no exceptional pole. Its residue agrees with the pullback off \(B\). Their difference comes from \(H^2(B)\) by Gysin and is algebraic, so vanishes over the generic point of the base. Taking the relative residue with the three base differentials first gives the formula in the last column of [§1A.2](01a-generic-fiber.md#1a2-the-middle-degree-theorem).

For a rational class of type \((2,2)\) the algebraicity test is to express the relative residue as
\[
\nabla_{\partial_u} b_1+\nabla_{\partial_v} b_2+\nabla_{\partial_w} b_3,
\qquad b_i\in V.
\]
A numerator with rational coefficients need not give a rational Betti class of type \((2,2)\). For arbitrary classes the moving-point terms remain available, with no degree bound on the points.

### Descent for invariant classes

For an even sextic choose a join and take \(x,z_0,z_1\) in the first block and \(y,z_2,z_3\) in the second. Then \(\tau\) negates \(y,v,w\). Put
\[
s=v^2,\qquad r=w/v,\qquad K=E^\tau=\mathbb C(u,s,r),\qquad y=v\cdot Y.
\]
For \(Z'=(x,v\cdot Y,t,t\cdot u,t\cdot v,t\cdot v\cdot r)\) and odd \(A\), both
\[
G_0=F(Z')/t,\qquad A_0=v\cdot A(Z')
\]
have coefficients in \(K\). The quintic descends to \(C_0=\{G_0=0\}\) over \(K\), and the invariant class is represented by
\[
\frac12\,du\wedge ds\wedge dr\ \otimes\
\operatorname{Res}_{C_0}
\frac{t^{2-q}\cdot A_0\cdot\Omega_{x,Y,t}}{G_0^{q+1}}.
\]
Indeed \(dv\wedge dw=ds\wedge dr/2\) and the relative volume acquires the factor \(v\).

The connection still has rank twelve. Extension from \(K\) to \(E\) identifies its de Rham complex and the residue sequence of [§1A.3](01a-generic-fiber.md#1a3-moving-points-on-a-curve) over \(K\) with the invariant parts over \(E\). This follows by finite étale base change and grouping points over the same closed point of \(C_0\). Averaging is exact, so both the derivative test and the boundary test may be made over \(K\). The point-degree and trace conclusions persist, since \(\operatorname{Pic}(C_0)\) injects into \(\operatorname{Pic}(C)\) by Hilbert 90 and the plane class descends.

### A single point in a dominating family

Suppose a family of divisor supports as in [§4.4](#44-a-generic-support-criterion) carries a nonzero invariant primitive class at the geometric generic point. After a generically finite extension to choose a join and separate components, either all invariant primitive classes have \(\xi_\ell=0\), or **one closed point of \(C_0\)** suffices for their boundaries, with varying two-form coefficients.

Indeed, after shrinking the parameter space, project the Gysin maps of the resolved components to the invariant primitive part. At least one of these maps has nonzero \((3,1)\) image. Its image is a polarizable subvariation, hence the whole invariant primitive variation by §4.4.

To restrict to the generic curve, take a common resolution of this component and its strict transform. The two Gysin classes on \(\widehat X\), obtained by pullback and by pushforward from the strict transform, agree off \(B\). The difference comes from \(H^2(B)\) and vanishes on the generic curve. The ambient correction vanishes there since a hyperplane square is vertically supported. If the strict transform is vertical, the restriction is zero. Otherwise the strict transform cuts out one closed point on \(C\), and averaging its Gysin image uses only the orbit of this point. This orbit descends to one point on \(C_0\). The trace of the coefficient vanishes in field cohomology by the fiber trace, so one can subtract its exact mean to obtain a trace-zero representative.

## 4.8 A genus-four projection

For an even equation we can use the involution on each plane section. Project the first block from a fixed point and the second block to its direction. In adapted coordinates put
\[
 X=(x,r\cdot x,z),\qquad Y=s\cdot(1,u,v),\qquad t=s^2,\qquad E=\mathbb C(r,u,v).
\]
For an odd sextic \(A\) write
\[
 G=F(X,Y),\qquad N=x\cdot s\cdot A(X,Y),\qquad C=(G=0)\subset\mathbb P_E(1,1,2).
\]
The weights of \(G,N\) in \(x,z,t\) are six and eight.

**Theorem.** For every smooth even sextic the curve \(C\) is smooth of genus four. Put \(V=H^1_{\mathrm{dR}}(C/E)\). The residue of \(A\cdot\Omega/F^2\) is supported on a divisor if and only if
\[
 dr\wedge du\wedge dv\ \otimes\ \operatorname{Res}_C\frac{N\cdot\Omega_w}{G^2}
 \quad\text{in } H^3_\nabla(E,V)
\]
is a [moving-point boundary](01a-generic-fiber.md#1a3-moving-points-on-a-curve), where \(\Omega_w\) is the weighted projective volume form.

For a Zariski-general even equation, with the center fixed, the following also hold.

1. For every \(A\) the relative residue is congruent to a holomorphic differential modulo \(\nabla_{\partial_r}V\).
2. The complex local system of rank eight remains irreducible after every generically finite base change.
3. Each of the 120 isolated tritangent planes of the canonical curve has three distinct contacts. Subtract one contact from the other two in each triple. The 240 differences are jointly independent modulo torsion in the geometric generic Jacobian. Over a finite extension \(K/E\) ordering the contacts their boundaries are linearly independent over \(\mathbb C\) in \(H^1_\nabla(K,V_K)\).

### The plane section and its quotient

Fix a general direction \(W=(1,u,v)\). The surface \(F(X,s\cdot W)=0\) in ordinary projective three-space is smooth away from \(s=0\) by generic smoothness of projection to \([Y]\). Along \(s=0\), parity and smoothness of the fourfold imply smoothness of the plane curve \(F(X,0)=0\). The same argument with blocks exchanged gives \(F(0,W)\ne0\) for general \(W\). Hence the axis \(X_0=X_1=0\) of the pencil meets the surface in only finitely many points. At each of them at most one member is the tangent plane. Bertini gives smoothness elsewhere.

The resulting plane sextic has genus ten. Its involution fixes the six transverse intersections with \(s=0\) and the other fixed point of the plane lies off the curve. Riemann–Hurwitz gives genus four for the smooth quotient \(C\). The substitution before quotienting is birational on projective charts and contributes a factor \(x\cdot s^2\) to the volume up to sign. The pullback of \(\Omega_w\) is \(2s\) times the ordinary plane volume, giving the displayed numerator up to a common nonzero constant. Residue commutes with the pullback along the smooth generic section. Finite trace detects exactness on the quotient, so the assertion follows from [§1A.2](01a-generic-fiber.md#1a2-the-middle-degree-theorem) and [§1A.3](01a-generic-fiber.md#1a3-moving-points-on-a-curve).

### Reduction by one derivative

Let \(S=E[x,z,t]\) with the indicated weights, and \(R=S/(G_x,G_z,G_t)\). We claim that for a general equation
\[
 S_3\oplus S_3\oplus S_4\oplus S_2\longrightarrow S_8,\qquad
 (a,b,c,Q)\longmapsto a\cdot G_x+b\cdot G_z+c\cdot G_t+Q\cdot G_r
\]
is an isomorphism. Both dimensions are 25. The three partials form a regular sequence with no syzygy in weight eight. Thus the claim amounts to invertibility of multiplication by \(G_r\) from \(R_2\) to \(R_8\).

At \(r=u=v=0\) one can prescribe \(G\) and \(G_r\in x\cdot S_5\) independently over \(\mathbb C\), using the terms independent of and linear in \(X_1\). For general \(G\) monic in \(t\), the space \(x\cdot S_5\) surjects onto \(R_6\). Indeed, modulo \(x\) set \(z=1\), identifying weight six with polynomials of degree at most three in \(t\). Write \(\gamma=G(0,1,t)\). Modulo \(\gamma'\) we have two dimensions left. The image of \(z\cdot G_z\) is \(6\gamma\) by Euler's formula and is nonzero for general \(\gamma\). The image of \(z\cdot G_x\) comes from an independently arbitrary quadratic, proving surjectivity.

The socle degree is ten, so \(G_r\) can induce any functional on \(R_4=S_4/\langle G_t\rangle\) by the perfect pairing. Choose four points of \(G_t=0\) with affine lifts whose evaluations form a basis of \(S_2^*\). Such points exist since the general quartic \(G_t\) is reduced and no nonzero form of weight two vanishes on it. The sum of the four evaluations in weight four descends to \(R_4\). On products of elements of \(R_2=S_2\) it gives the ordinary dot product in these evaluation coordinates. This proves the claim by openness, since the open rank condition meets the dense open of smooth fourfolds.

Take the inverse image of \(N\). Pole reduction gives the simple-pole numerator
\[
 a_x+b_z+c_t+Q_r,
\]
up to the derivative of the simple-pole class with numerator \(-Q\). Indeed, on the ordinary plane cover use the three components \(s\cdot a,s\cdot b,c/2\), and use \(Q\cdot G_r/G^2=Q_r/G-\partial_r(Q/G)\). Weight two gives a holomorphic differential by adjunction.

### Monodromy with the fourfold fixed

Let \(\mathcal W\simeq\mathbb A^{15}\) parametrize monic equations
\[
 t^3+B_2\cdot t^2+B_4\cdot t+B_6
\]
with binary coefficients of the indicated degrees. We first show that for any fixed nonempty \(\mathrm{GL}_2\)-stable open \(U\subset\mathcal W\), the part in \(U\) of a general pencil \(G=J(x,r\cdot x,z,t)\) surjects on \(\pi_1(U)\). Here \(J\) varies among monic weighted sextics in three ordinary variables and \(t\). Every such \(J\) occurs by fixing \(u=v=0\) and scaling the equation.

Indeed, \((J,r)\mapsto(G,r)\) is an affine bundle, by surjectivity of restriction with a section independent of \(X_1\). Each divisorial component of the complement of \(U\) is stable under the connected group \(\mathrm{GL}_2\). Its inverse image in the space of pairs \((J,r)\) is irreducible and dominates the space of \(J\)'s. To see dominance, at a smooth point of the component choose binary coordinates in which some element of \(x\cdot S_5\) is transverse. This is possible since \(x\cdot S_5+z\cdot S_5\) is the whole tangent space to \(\mathcal W\). Realize this direction as \(G_r\) at \(r=0\) as above. The projection to \(J\) is then submersive there.

After shrinking the space of \(J\)'s, the excluded slopes form a finite étale cover meeting every divisorial component transversely and avoiding all loci of codimension at least two in the resulting stratification. Thus the good slopes form a topological bundle of punctured affine lines. The total space still surjects on \(\pi_1(U)\), since restricting a smooth complex variety to a nonempty Zariski open surjects on fundamental groups. The image of a fiber is therefore normal in \(\pi_1(U)\) and contains a meridian of each excluded divisor. These meridians normally generate, by filling loops with discs in affine space transverse to the divisors. This proves the assertion.

Apply this first to the smooth locus. The discriminant is irreducible with general member having just one ordinary node. Indeed, marking a singular point off the vertex imposes three independent affine conditions. In local coordinates on a ruling chart one can prescribe the quadratic terms as well, and Bertini gives smoothness away from the marked point. The vertex never lies on a monic curve. The resulting Picard–Lefschetz transvections are conjugate and generate the monodromy. There is no common fixed vector. For a squarefree binary sextic \(f\), the loop \(t^3+e^{i\theta}\cdot f\), \(0\le\theta\le2\pi\), acts by a generator of the cyclic cover with quotient \(\mathbb P^1\).

The vanishing cycles therefore span, since their orthogonal complement is fixed. A nonzero invariant subspace pairs nontrivially with some vanishing cycle, hence contains that cycle and all its conjugates. This proves irreducibility already on the pencil. A finite-index subgroup contains a positive power of each transvection, and stability under such a power implies stability under the transvection itself. This gives the base change assertion.

### Separating the contacts

The canonical coordinates \(x^2,x\cdot z,z^2,t\) embed the curve on a quadric cone. Its [120 odd theta characteristics](https://arxiv.org/abs/1712.06274) each have one section up to scale by Clifford's theorem. A plane through the vertex cuts two rulings, so can cut twice a divisor only for a double ruling, giving the even pencil. Conversely, any moving half-canonical divisor spans a line by Riemann–Roch, necessarily a ruling since it meets the quadric in length three. Thus the isolated tritangents are exactly the graphs \(t=Q(x,z)\) with
\[
 G=(t-Q)\cdot H+L^2,
\]
where \(Q,L\) are binary forms of degrees two and three and \(H\) is monic of weight four. They form a finite étale cover of the smooth locus by the theta characteristics. In these coordinates the only ambiguity for a marked graph is the sign of \(L\). Indeed \(G_t(Q)\) and \(L\) are coprime by smoothness, so the linearization \(G_t(Q)\cdot\delta Q=2L\cdot\delta L\) at fixed \(G\) has trivial kernel.

Restrict to the open where every \(L\) has distinct roots. Marking a graph and ordering its three contacts gives an irreducible space, by the parametrization above with the three linear factors of \(L\) ordered. Thus monodromy is transitive on graphs and the stabilizer of a graph induces \(S_3\) on its contacts.

The locus of a repeated root on a marked graph has dimension \(3+3+8=14\). Its general member has a double and a simple root and is smooth by Bertini off the graph and nonvanishing of \(H\) at the contacts. Two different graphs with repeated roots occur in dimension at most thirteen. Indeed \(Q_1-Q_2\) divides \(L_1^2-L_2^2\). If the latter is nonzero, choosing \(L_1,L_2,Q_1\) leaves only a scale and finitely many choices for the difference. Two monic equations realizing these restrictions differ by \((t-Q_1)\cdot(t-Q_2)\) times a binary quadratic. The bound is \(3+3+3+1+3=13\). For equal squares the bound is \(3+3+3+3=12\), allowing both quadratics freely.

Apply the pencil argument to this smaller open. A general pencil meets the simple collision divisor transversely. A small loop transposes just the two colliding roots, since \(L\) varies freely in the marked space. Conjugation now gives independent copies of \(S_3\) on all 120 triples, with the fourfold fixed.

The difference of the colliding points specializes to zero on the local ordered cover. It cannot be torsion, since the \(n\)-torsion of the smooth Jacobian is finite étale and distinct points of a positive-genus curve are never linearly equivalent. By conjugation this holds for every pair within a triple. Any rational relation modulo torsion belongs to the direct sum of the sum-zero planes on the triples. Subtracting a translate by a permutation of one triple that moves its coefficient would give a nonzero relation in just that plane. By irreducibility of the standard \(S_3\)-representation this would kill the whole plane, a contradiction.

### From point differences to boundaries

If a constant residue vector in these planes has zero boundary over \(K\), it lifts horizontally to the first cohomology of the punctured curve by [§1A.3](01a-generic-fiber.md#1a3-moving-points-on-a-curve). Spread the lift over a smooth open of the ordering cover. By comparison it gives a monodromy-invariant Betti lift up to the common Tate factor. The image of invariant Betti cohomology under residues is rational. Its intersection with the sum of the planes, if nonzero, therefore contains a nonzero integral vector.

After a further finite extension and shrinking, choose an auxiliary section missing the punctures. It makes pullback of base cohomology injective in degree two, so the Leray differential from invariant fiber cohomology in degree one vanishes. The invariant lift comes from the punctured total space. By Gysin the corresponding sum of sections has zero rational Chern class on the unpunctured family.

On a smooth projective compactification, localization expresses the class of its closure as a rational combination of boundary divisors. Subtract these and clear denominators and torsion to obtain a line bundle in \(\operatorname{Pic}^0\). This group restricts trivially to the fibers, since first cohomology of the compactification restricts into the invariant part, zero even after the extension. Boundary divisors miss the generic fiber. This would give a torsion relation among the differences, proving the asserted independence.

For an explicit lift use \(z=1\) with all three contacts finite. The differentials
\[
 \frac{L(x)\cdot(a\cdot x+b)}{t-Q(x)}\cdot\frac{dx}{G_t}
\]
have residues \(-(a\cdot \rho+b)/L'(\rho)\) at the roots \(\rho\) of \(L\), since \((t-Q)\cdot H=-L^2\) on the curve. There are no other poles by adjunction. They realize the whole sum-zero plane. To use these degree-one boundaries for the fourfold one still has to express the given degree-three class by products with closed two-forms and trace to \(E\). The moving-point test also allows points outside the contact triples.
