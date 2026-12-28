# 14. Coefficient families and symmetry sectors

[Previous: Hodge-locus families](13-hodge-families.md) · [Contents](README.md) · [Next: computing certificates](15-computation.md)

The geometric constructions cover different coefficient families and different representations in cohomology. We compare their dimensions, determine several character sectors, and examine the limitations of quotient and extension methods. The [variation criteria](05-variation.md) and [projection constructions](03-fibrations.md#34-plane-sections-and-moving-points) give the methods for extending support beyond these families.

## 14.1 Coefficient spaces and orbit dimensions

Write \(S=\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]\), let \(\tau(X,Y)=(X,-Y)\), and denote total \(Y\)-parity by \(\pm\). The even sextic coefficient space \(S_6^+\) has dimension \(236\), as computed with the [invariant Hodge numbers](01-support-and-certificates.md#the-invariant-hodge-numbers). We compare its subfamilies and their dimensions under block coordinate changes. For a smooth equation \(F\), its fourfold is denoted \(X=V(F)\).

Let \(G=GL_{3}(X)\times GL_{3}(Y)\), of dimension eighteen. For a linear coefficient family \(V\) preserved by a connected subgroup \(H\subset G\), the image of \(G\times V\to S_{6}\) has dimension at most \(\operatorname{dim} V+18-\operatorname{dim} H\): the action of \(H\) on the source, \((g,F)\mapsto(gh^{-1},hF)\), supplies fibres of dimension \(\operatorname{dim} H\). A matching differential rank at any point proves equality. At the Fermat member \(F_{0}=\sum Z_{i}^{6}\) the eighteen orbit derivatives are the distinct monomials \(6\cdot Z_{i}^{5}\cdot Z_{j}\), with \(i,j\) in the same parity block. Thus, for a monomial coefficient family containing \(F_{0}\), counting those derivatives outside \(V\) proves the required lower bound without a generic-rank assumption.

The same eighteen independent derivatives give affine orbit dimension eighteen at \(F_{0}\) and generically on each family below. Projectivization removes the common scalar direction, so the generic projective orbit has dimension seventeen. The equation-locus dimensions below include all block coordinate changes; their rational quotient dimensions are seventeen smaller. In particular, the ambient quotient has dimension 218.

::: proposition supported-dimensions Dimensions of the supported families

Each family in the table satisfies \(H^4(X)^\tau\subset N^1_{\text{a}}H^4(X)\) throughout its smooth locus. The last two columns give the projective dimension after block coordinate changes and the dimension of the rational quotient.

| Smooth sextic family | Support mechanism | Projective equation locus | Quotient |
| --- | --- | ---: | ---: |
| \(G(X,Q_0(Y),Q_1(Y),Q_2(Y))\), or its \(X/Y\) mirror | Quadratic-net pair correspondence, [@quadratic-net] | 127 | 110 |
| One extra \(X\) reflection and one extra \(Y\) reflection | Fano quotients and weighted threefolds, [@two-reflection-support] | 111 | 94 |
| Cyclic-six family | Weighted integration on complementary quotients, [@cyclic-six] | 91 | 74 |
| Two blocks coupled through one quadratic form | Two-parameter determinant and reflection, [@common-quadratic] | 74 | 57 |
| Additive \(4+2\) splitting | Binary summand, [@binary-summand] | 60 | 43 |
| Block-sign split \(f(X)+g(Y)\) | Elliptic companions and contraction, [@split-sextics] | 55 | 38 |
| Paired signs with two coordinate exchanges | Split quadric Hodge loci, paired signs and reflections, [@paired-exchange] | 53 | 36 |
| Three independent cubic decks distributed across the blocks | Degree-twelve pencil and finite quotients, [@three-decks] | 43 | 26 |
| Dihedral family | Paired signs and complementary double-octic pencils, [@dihedral-sector] | 36 | 19 |
| Polarized split \(f(X+Y)+f(X-Y)\), with the order-three plane family | Algebraic Kuga–Satake correspondence, [@order-three-split] | 24 | 7 |

In the last row the order-three family is \(f(z_0,z_1,z_2)=g_6(z_0,z_1)+z_2^3\cdot g_3(z_0,z_1)+a\cdot z_2^6\).

:::

### Quadratic nets and recovery from the equation

*Proof of the dimensions.* We first recover the net from a general equation. For the remaining rows we count the additional directions contributed by block coordinate changes.

Let \(N\subset S^2Y^*\) be a basepoint-free net. Its map of projective planes is finite and dominant, so the three quadratic generators are algebraically independent. For a fixed \(N\), the coefficient space is

\[
S^6X^*\oplus S^4X^*\otimes N
\oplus S^2X^*\otimes\operatorname{Sym}^2N
\oplus\operatorname{Sym}^3N,
\]

of dimension \(28+15\cdot3+6\cdot6+10=119\). These spaces form a rank-119 vector subbundle of the trivial sextic bundle over the basepoint-free open subset of \(\operatorname{Gr}(3,6)\), of dimension nine. Its projectivization has dimension \(119+9-1=127\).

The image has the same dimension. On the open set where the bidegree-\((4,2)\) contraction \(S^4X\to S^2Y^*\) has rank three, its image recovers \(N\). The recovery is regular on that rank locus. Basepoint-freeness is open, and membership of the remaining coefficient pieces in \(S^2X^*\otimes\operatorname{Sym}^2N\) and \(\operatorname{Sym}^3N\) is a closed condition in quotient bundles. Thus the smooth rank-three presentation locus is a quasiprojective subvariety of \(\mathbb P^{235}\), isomorphic to the corresponding open subset of the projective bundle. This locus is nonempty since smoothness and full contraction rank are nonempty open conditions on the irreducible presentation space. For smoothness take Fermat, and for rank three choose three independent quartic coefficients of the quadratic generators. The family is already \(G\)-stable, and its quotient dimension is \(127-17=110\).

::: example diagonal-net-dimension Diagonal nets

Separate evenness in the three \(Y_i\) is composition through \(N=\langle Y_0^2,Y_1^2,Y_2^2\rangle\). Its coefficient space has projective dimension 118. The only rank-one conics in this net are the three coordinate squares, so its stabilizer in \(GL_3(Y)\) has dimension three. The net orbit has dimension six; hence this special locus has projective dimension \(119+6-1=124\), quotient dimension 107. Full support follows from [@quadratic-net].

:::

### The other coefficient families

For the two-reflection family, take the reflected coordinates to be \(X_2,Y_2\). [The coefficient count](11-weighted-threefolds.md#118-scope-examples-and-certificates) is 104. The preserving subgroup \(GL_2(X_0,X_1)\times G_m(X_2)\times GL_2(Y_0,Y_1)\times G_m(Y_2)\) has dimension ten. Exactly eight Fermat orbit derivatives mix a reflected coordinate with an unreflected coordinate in the same block, and lie outside the coefficient family. Thus its saturated cone has dimension \(104+8=112\), proving the projective dimensions \((103,111,94)\).

For the cyclic-six family in [@cyclic-six] split \(Y=(y,z_0,z_1)\). There are 88 coefficients. Its preserving subgroup \(GL_3(X)\times GL_1(y)\times GL_2(z_0,z_1)\) has dimension fourteen. At Fermat, the four orbit monomials mixing \(y\) with \(z_0,z_1\) lie outside its invariant coefficient space. Its projective normal form therefore has dimension 87, its saturation dimension \(88+4-1=91\), and its quotient dimension 74.

For [§11.14](11-weighted-threefolds.md#1114-two-moving-parameters-and-a-common-quadratic-form) fix the splitting \(Y=(a,b,u)\). There are \(50\) coefficients of \(A\), \(3+5+7=15\) binary coefficients and seven coefficients of \(T\). Scaling \(T\) can be absorbed into \(B_2,B_4\). If \(T^2\cdot B_2\ne0\), this part of degree two in \((a,b)\) recovers the line of \(T\) by unique factorization. Fixing its scale recovers the other forms, so the cone has dimension \(50+15+6=71\). Varying the line and complementary plane in the second block adds at most four dimensions. All four occur. At the Fermat equation plus \(z^4\cdot a^2\), the four orbit directions mixing \(u\) with \(a,b\) are independent by their Fermat terms and odd in \(u\). The parameter differential already has rank \(71\) in the even part, since the variation of \(T^2\cdot B_2\) can vanish only in the scaling direction for those two factors. Thus the saturated projective dimension is \(74\) and the quotient dimension is \(57\).

For the binary summand in [@binary-summand], put both binary variables in the same parity block first. There are seven binary coefficients and \(28+15+6+1=50\) core coefficients, counted by the exponent of the lone core variable in that parity block. This is also the case \(B_2=B_4=0\) of [@common-quadratic]. Varying the complementary line and plane in this three-space adds four dimensions. At Fermat the four orbit derivatives mixing the line and plane lie outside the coefficient space, giving projective dimension \(57+4-1=60\). When the binary variables have opposite parities, there are four binary coefficients and \(7+15+15+7=44\) core coefficients. Each parity block now has a line and a complementary plane. The eight mixing derivatives at Fermat give eight independent directions outside the coefficient space, so this stratum has projective dimension \(48+8-1=55\). It lies in the two-reflection family.

The block-sign split family has \(28+28=56\) coefficients and is already \(G\)-stable, giving projective dimension 55 and quotient dimension 38.

For the paired-exchange family of [@paired-exchange], the \(H\)-invariant sextics \(S_6^H\) have 40 coefficients. The torus \(\operatorname{diag}(t_0,t_1,t_2,t_0,t_1,t_3)\) of \(G\) preserves this space, so the saturated cone has dimension at most \(40+18-4=54\). At Fermat, the twelve off-diagonal orbit derivatives \(X_jX_i^5\) and \(Y_jY_i^5\) have odd degree in two of the pairs \((X_k,Y_k)\), and the two diagonal differences \(X_0^6-Y_0^6\) and \(X_1^6-Y_1^6\) change sign under an exchange. These fourteen sextics are therefore independent modulo \(S_6^H\), and the saturated cone has dimension \(54\). The projective normal-form, saturated and quotient dimensions are \((39,53,36)\).

For the three cubic decks of [@three-decks] write the blocks as \((x,y,p)\) and \((a,b,c)\). The core sextic in \((x,y,a)\) has \(16\) coefficients. The cubics multiplying \(p^3,b^3,c^3\) have \(6,4,4\) coefficients respectively, and the deck quadratics are \(p^6,b^6,c^6,b^3\cdot c^3\). Thus there are \(34\) coefficients. The preserving subgroup \(GL_2(x,y)\) times four independent scales has dimension eight. The ten other Fermat orbit monomials lie outside the coefficient space. This gives projective dimension \(34+10-1=43\) and quotient dimension \(26\).

For the [dihedral family](11-weighted-threefolds.md#proof-of-the-dihedral-sector-theorem) the invariant coefficient space has dimension 21. The centralizer in \(G\) of the symmetries \(g,j,\tau\) has dimension two. Commuting with \(g^2\) makes each block diagonal in the angular basis, \(j\) identifies the two angular scales within each block, and \(g\) matches the blocks. At any smooth member \(F\), the map from linear vector fields to sextics given by \(B\mapsto B(F)\) is injective because the quintic partials form a regular sequence and have no linear syzygy. Thus if \(B(F)\) is invariant, conjugation by each symmetry fixes \(B\). The overlap of the block orbit tangent with the invariant space is exactly the Lie algebra of the centralizer, giving saturated cone dimension \(21+18-2=37\), projective dimension 36 and quotient dimension 19.

For the polarized family, the twelve coefficients are \(7+4+1\). Put \(U=X+Y\) and \(V=X-Y\). At \(f=\sum z_{i}^{6}\) the family tangent consists of \(h(U)+h(V)\) for the twelve order-three monomials \(h\). A block-linear infinitesimal change in \(X,Y\) becomes

\[
\begin{gathered}
\delta U=C\cdot U+E\cdot V,     \delta V=C\cdot V+E\cdot U,\\
\delta F=6\cdot\sum _{i} [U_{i}^{5}\cdot(C\cdot U+E\cdot V)_{i}+V_{i}^{5}\cdot(C\cdot V+E\cdot U)_{i}],
\end{gathered}
\]

with arbitrary \(3\times 3\) matrices \(C,E\). The eighteen displayed directions are independent. The nine \(E\) directions have mixed \(U,V\) degree and do not meet the family tangent. Of the nine \(C\) directions, exactly five meet it: \(i,j\in \{0,1\}\), and \(i=j=2\). Thus the combined tangent dimension is \(12+18-5=25\). The simultaneous \(GL_{2}(z_{0},z_{1})\times G_{m}(z_{2})\), of dimension five, supplies the matching upper bound. Subtracting one for projectivization and seventeen for the generic orbit proves every entry in the table. For the polarized witness, the invertible \(U,V\) change reduces smoothness to Fermat. ∎

::: remark incomparable-families Incomparability of the paired-exchange family

The quadratic-net and two-reflection families have larger dimensions than the paired-exchange family. To rule out containment in the other direction, consider the paired-exchange member

\[
F_0+\sum_{i=0}^2\bigl(X_i^4Y_i^2+X_i^2Y_i^4\bigr)+X_0X_1Y_0Y_1\cdot(X_2^2+Y_2^2)+X_0X_2Y_0Y_2\cdot(X_1^2+Y_1^2)+X_1X_2Y_1Y_2\cdot(X_0^2+Y_0^2),
\]

with \(F_0\) the Fermat sextic. Its part of bidegree \((4,2)\) pairs the six quartics \(X_0^4\), \(X_1^4\), \(X_2^4\), \(X_0X_1X_2^2\), \(X_0X_1^2X_2\), \(X_0^2X_1X_2\) with the six quadrics \(Y_0^2\), \(Y_1^2\), \(Y_2^2\), \(Y_0Y_1\), \(Y_0Y_2\), \(Y_1Y_2\), one to one, so its contraction \(S^4X\to S^2Y^*\) has rank six. The same holds in bidegree \((2,4)\). The rank of a contraction is lower semicontinuous and invariant under \(G\), so both contractions of a general member have rank six. A quadratic-net presentation, in either orientation, bounds one of the two ranks by three. A reflection in the \(Y\) block that preserves the equation forces the image of the contraction of bidegree \((4,2)\) into the four-dimensional space of quadrics that it fixes, and a reflection in the \(X\) block does the same in bidegree \((2,4)\). A general member is therefore not in the orbit of a member of either family.

:::

::: remark deck-kernel The product kernel

In the three-deck family of [@three-decks], requiring invariance only under the product kernel \(D_0\) adds \(p\cdot b\cdot c\) times the six even core cubics, together with \(p^4\cdot b\cdot c\) and \((p\cdot b\cdot c)^2\). The same ten orbit directions still lie outside, giving dimensions \(51,34\). The pencil now supports a primitive sector of type \((32,108,32)\). Indeed at Fermat count reduced monomials of odd \((a,b,c)\)-degree with the three deck exponents equal modulo three. For common remainders \(0,1,2\), the counts in degrees \(6,12,18\) are respectively \((26,50,6),(6,50,26),(0,8,0)\). Their sum is constant over the smooth family by equivariant deformation. With independent decks the first two triples describe the two characters left by the finite quotients.

:::

### Larger quadratic spaces

More generally, let \(N\subset S^2Y^*\) have dimension \(r\), and let \(b_r,c_r\) be the generic dimensions of its quadratic and cubic multiplication images. Sextics composed through \(N\) have coefficient-fiber dimension

\[
28+15\cdot r+6\cdot b_r+c_r.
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
Its pairwise products span every quartic monomial: the cross-products give \(x^2y^2,x^2z^2,y^2z^2,xyz^2\) and their permutations; products of the two square differences give the pure fourth powers; multiplying a square difference by \(xy,xz,yz\) gives the remaining monomials. Thus \(N^2=S^4Y^*\). It follows that \(N^3=N\cdot S^4Y^*=S^6Y^*\): use \(S^4Y^*=N^2\subset N\cdot S^2Y^*\) and multiply by \(S^2Y^*\). Maximal rank is open, giving the generic values. The cases \(r=3,6\) are immediate from algebraic independence and the full quadratic space.

These are dimensions of presentation loci. The support theorem in Chapter 12 uses the degree-four map supplied by a net; larger multiplication images do not supply that theorem's geometric hypotheses. Its final section explains the change in the auxiliary threefolds.

## 14.2 Representations and surface quotients

A finite quotient transfers the image of its averaging projector. Divisor support for the quotient therefore need not support every cohomology class of the covering fourfold. For a polynomial map \(\Phi\), the weighted-Fano theorem of Chapter 2 identifies its residue image by the density condition \(A=\det(d\Phi)\cdot b(\Phi)\). The group-algebra formulation in §2.1 describes the corresponding restriction for finite symmetries.

For arbitrary smooth ternary \(f\), the polarized split decomposition of [Chapter 10](10-split-and-k3.md) illustrates this distinction. It supports a rank-1073 substructure, including the ambient class, with primitive Hodge numbers \((189,694,189)\). The complementary rank-210 piece has Hodge numbers \((19,172,19)\) and is an exterior square of primitive K3 cohomology. Supporting this piece by the Kuga–Satake criterion requires algebraicity of that correspondence. The order-three family in §14.1 satisfies this additional hypothesis.

### A cyclic-six family and complementary quotients

Two complementary quotients can support the entire involution-invariant Hodge structure even when neither alone supplies it. Let \(\zeta=e^{2\pi i/6}\) and write the coordinates as \((X_0,X_1,X_2,y,z_0,z_1)\), with \(y,z_0,z_1\) the globally odd coordinates. Set

\[
g(X,y,z_0,z_1)=(X,\zeta\cdot y,\zeta^{-1}\cdot z_0,\zeta^{-1}\cdot z_1),
\qquad g^3=\tau.
\]

The complete \(g\)-invariant sextic family is

\[
F=f_6(X)+a\cdot y^6+P_6(z_0,z_1)
  +\sum_{m=1}^{3}y^m\cdot H_{6-2m,m}(X;z_0,z_1),
\]

where the subscripts record the degrees in the ternary and binary blocks. Indeed, a monomial with \(y\)-exponent \(k\) and binary degree \(\ell\) is invariant exactly when \(k-\ell\equiv0\pmod6\). With \(k+\ell\le6\), this gives \(k=\ell=0,1,2,3\) and the two pure degree-six cases. The coefficient dimension is

\[
28+1+7+15\cdot2+6\cdot3+4=88.
\]

::: theorem cyclic-six The full cyclic-six family

Let \(g\) act on \((X_0,X_1,X_2,y,z_0,z_1)\) with weights \((0,0,0,1,-1,-1)\) modulo six. Every smooth sextic fourfold \(X_F=V(F)\) with \(g\)-invariant equation satisfies

\[
H^4(X_F,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X_F,\mathbb Q).
\]

:::

*Proof.* Smoothness forces \(a\ne0\) and \(P_6\) squarefree. Otherwise the coordinate point on the \(y\)-axis or a multiple root on the binary line is singular, since every transverse first derivative vanishes there.

By [@even-polynomial-quotients], every polynomial \(A\) odd in \((y,z_0,z_1)\) admits a rational field \(V\) with
\[
 V(F)=0,\qquad \operatorname{div}V=A.
\]
For homogeneous \(A\) of degree \(6q\) this gives \(\operatorname{div}(V/F^{q+1})=A/F^{q+1}\). [@cone-pole-reduction] and [@generic-residue] give divisor support for the residue. By [@griffiths-residues], taking \(q=4\) and projecting to the invariant part exhausts the invariant primitive cohomology, since the volume form changes sign. The square of the hyperplane class is already supported on a hyperplane section. ∎

### A geometric proof by deck and exchange descent

For a second proof of [@cyclic-six], we verify the two hypotheses of [@deck-exchange]. Adjoin \(T^6=P_6(z_0,z_1)/a\) on the cone and put \((\alpha,\beta)=(z_0,z_1)/T\). The cover fibers over \(P_6(\alpha,\beta)=a\) with equation
\[
 f_6(X)+a\cdot(y^6+T^6)+\sum_{m=1}^3(y\cdot T)^m\cdot H_{6-2m,m}(X;\alpha,\beta)=0
 \quad\text{in }\mathbb P^4.
\]
Write \(p\) for the projection to \(X_F\), \(d\) for the deck transformation multiplying \(T\) by \(\zeta\) and \((\alpha,\beta)\) by \(\zeta^{-1}\), \(\sigma\) for exchange of \(y,T\), and \(r\) for simultaneous negation of \(y,T\). Then \(pd=p\), \(p\sigma d\sigma=gp\), \(pr=\tau p\) and \(r\sigma=\sigma r\). These actions generate a finite group of permutations and diagonal scalings.

The general fiber \(V\) is smooth by Bertini applied to the pencil \([z_0:z_1]\) on \(X_F\). Its base \(f_6(X)+a\cdot y^6=0\) is smooth because smoothness of \(X_F\) forces smoothness of \(f_6=0\). The quotient by \(r,\sigma\) uses \(S=y^2+T^2\) and \(P=y\cdot T\). For the quotient map \(\pi\), the only ramification divisors are \(y=\pm T\), both of index two. Hence \(K_V=\mathcal O_V(1)\) and Hurwitz gives
\[
 \pi^*(-K_{V/\langle r,\sigma\rangle})=\mathcal O_V(1).
\]
The quotient is Fano with quotient singularities. Its smooth models are uniruled, so [@relative-support] applies to the first quotient.

For the second quotient, each simple root of \(P_6\) gives a fixed point on \(X_F\). In a binary coordinate chart the simple-root derivative eliminates the binary ratio, leaving eigenvalues \((\zeta,\zeta,\zeta,\zeta^2)\) on the tangent space. Thus the age is \(5/6\), and [Kollár–Larsen, Theorem 2](https://arxiv.org/pdf/math/0701466) gives uniruledness of \(X_F/\langle g\rangle\). This verifies the second support hypothesis of deck and exchange descent. ∎

::: remark cyclic-six-nets Comparison with quadratic nets

The cyclic-six family is not contained in the quadratic-net family in the \(Y\) orientation. For a general member, its bidegree-\((4,2)\) contraction has image \(\langle yz_0,yz_1\rangle\). No basepoint-free three-dimensional net can contain this pencil: on \(y=0\), both forms vanish and any third homogeneous quadric has a projective zero. The net theorem and the cyclic-six theorem therefore have distinct hypotheses.

:::

### Paired signs and a surface quotient

Let \(P\) be generated by the paired signs \(s_i:(X_i,Y_i)\mapsto(-X_i,-Y_i)\), and let
\[
h=\operatorname{diag}(\zeta^2,\zeta,1,\zeta^3,\zeta^2,\zeta),
\qquad \zeta=e^{2\pi i/6}.
\]
Projectively \(P\cong(\mathbb Z/2)^2\), since \(s_0s_1s_2\) is scalar. Its intersection with \(\langle h\rangle\) is trivial, and \(\tau=s_1h^3\). Thus \(\Gamma=P\times\langle h\rangle\) has order 24 and contains the prescribed involution. The \(\Gamma\)-invariant sextics form a 26-coefficient space: a monomial exponent \(e\) satisfies \(e_i+e_{i+3}\equiv0\pmod2\) for each pair and has \(h\)-weight zero modulo six. These conditions also imply global \(Y\)-evenness.

::: theorem paired-sign-sector Paired signs with an order-six symmetry

Let \(X=V(F)\) be a smooth sextic fourfold with \(\Gamma\)-invariant equation. Then
\[
H^4(X,\mathbb Q)^\Gamma\subseteq N^1_{\text{a}}H^4(X,\mathbb Q).
\]
The supported primitive sector has Hodge dimensions \((22,74,22)\), hence rank \(118\). The square of the hyperplane class raises the invariant rank to \(119\).

:::

*Proof.* On the coordinate open put
\[
[u_0:u_1:u_2]=[X_0^2:X_1^2:X_2^2],\qquad
v=Y_0/X_0,\qquad c_i=(Y_i/X_i)/v\quad(i=1,2).
\]
These generate the \(P\)-invariant function field. Substitution \(Y_i=v\cdot c_i\cdot X_i\), with \(c_0=1\), turns the sextic into a ternary cubic in the \(u_i\): the pair-degree conditions make every exponent of \(X_i\) even, and their total degree is six. Its coefficients are polynomials in \(v\) and the two parameters \(c_i\). The diagonal action fixes \(c_1,c_2\) and sends
\[
v\mapsto\zeta\cdot v,\qquad
(u_0,u_1,u_2)\mapsto(\zeta^4\cdot u_0,\zeta^2\cdot u_1,u_2).
\]
Quotienting also by \(\tau\) replaces \(v\) by \(b=v^2\). Over \(K=\mathbb C(c_1,c_2)\), homogenization gives
\[
S=\{H=0\}\subset\mathbb P^2_u\times\mathbb P^1_{(b:r)},
\qquad H=\sum_{j=0}^3 b^j\cdot r^{3-j}\cdot C_j(u).
\]
Here \(C_0,C_3\) lie in the span of \(u_0^3,u_1^3,u_2^3,u_0u_1u_2\), \(C_1\) in the span of \(u_0^2u_1,u_1^2u_2,u_2^2u_0\), and \(C_2\) in the span of \(u_0u_1^2,u_1u_2^2,u_2u_0^2\). In particular \(S\) has bidegree \((3,3)\). The remaining order-three action, with \(\omega=\zeta^2\), is
\[
\phi:(b:r;u_0:u_1:u_2)\mapsto
(\omega\cdot b:r;\omega^2\cdot u_0:\omega\cdot u_1:u_2).
\]
It preserves \(H\), and \(X/\Gamma\) is birational over the passive surface to the family \(T=S/\langle\phi\rangle\).

**The surface cohomology.** First assume \(S\) geometrically smooth. Adjunction and the hypersurface exact sequence give
\[
K_S=\mathcal O_S(0,1),\qquad q(S)=0,\qquad p_g(S)=2.
\]
For example, \(H^1(\mathcal O_S)=0\) follows from Künneth applied to \(\mathcal O(-3,-3)\), and the two canonical sections are represented on \(r=1\) by residues with numerators \(1,b\). The determinant of the action on \(u\) is one, while \(db\) has character \(\omega\). The two holomorphic forms therefore have characters \(\omega,\omega^2\).

Consequently \(H^2_\eta(S)^\phi=0\) on general complex fibers. Apply [@surface-fibrations] over the \((c_1,c_2)\)-plane to a smooth projective model of \(X/\langle P,\tau\rangle\). It gives \(H^4_\eta(X)^\Gamma=0\) by finite-quotient transfer. Neither the irregularity nor the fixed points enter this proof.

**Specialization.** At the Fermat member,
\[
H=\sum_{i=0}^2(r^3+c_i^6\cdot b^3)\cdot u_i^3,\qquad c_0=1.
\]
Choose nonzero \(c_i\) with distinct sixth powers. The zero sets of the three coefficients on \(\mathbb P^1\) are disjoint and reduced. At a putative singular point, the \(u\)-partials force all but one coordinate to vanish; the derivative of its nonzero coordinate's coefficient then excludes singularity. At \(b=0,\infty\), the fiber is a smooth diagonal cubic. Properness and openness of smoothness give a nonempty coefficient open on which \(S\) is geometrically smooth over \(K\).

Apply [@invariant-specialization] over \(\mathbb Q(\zeta)\) to the finite linear group generated by the paired signs and \(h\). Its projective image is \(\Gamma\), so the conclusion holds even when the auxiliary surface degenerates.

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

These are the \((3,1),(2,2),(1,3)\) dimensions of the primitive representation. ∎

The normal-form projective dimension is 25. Its block-linear saturation has dimension 37: the diagonal six-dimensional torus preserves the coefficient space and the twelve off-diagonal Fermat orbit derivatives lie outside it. The corresponding quotient dimension is 20. The representation has rank 118, compared with rank 1282 for the full invariant primitive cohomology.

::: remark paired-quotient The smooth surface quotient

The order-three action on \(S\) is free. A fixed point would lie over \(b=0\) or \(r=0\) and at one of the three coordinate vertices in \(\mathbb P^2\). None is on \(S\): the six pure sixth-power coefficients are nonzero, since otherwise the corresponding coordinate vertex would be singular on \(X\). Thus \(T\) is smooth and
\[
p_g(T)=q(T)=0.
\]
It has \(\chi(\mathcal O_T)=1\) and \(b_2(T)=10\), since the free cover has degree three, \(\chi(\mathcal O_S)=3\), and \(K_S^2=0\).

Since \(S\to T\) is étale, \(K_S\) is the pullback of \(K_T\), and \(T\) has Kodaira dimension one. Its genus-one fibration has multiple fibers of order three over the images of \(b=0,\infty\). Thus the surface-fibration corollary applies even to this example of Kodaira dimension one.

:::

## 14.3 Cyclic-seven symmetry

Let \(\sigma\) act on \((x,y,z)=(X_0,X_1,X_2)\) with weights \((1,2,4)\) modulo seven and fix \(Y\). The complete \(\sigma\)-invariant, \(Y\)-even sextic family is

\[
F=a\cdot x^{5}\cdot y+b\cdot y^{5}\cdot z+c\cdot z^{5}\cdot x+d\cdot x^{2}\cdot y^{2}\cdot z^{2}+x\cdot y^{3}\cdot Q_{0}(Y)+x^{3}\cdot z\cdot Q_{1}(Y)+y\cdot z^{3}\cdot Q_{2}(Y)+g(Y),
\]

where \(Q_i\) are arbitrary ternary quadratics and \(g\) is an arbitrary ternary sextic. This is a fifty-dimensional coefficient space.

::: theorem cyclic-seven The invariant cyclic-seven sector

Every smooth member of this family has \(H^4(X)^{\tau,\sigma}\subset N^1_{\text{a}}H^4(X)\). Its invariant primitive Hodge numbers are \((19,128,19)\).

:::

*Proof.* Introduce the rational coordinates

\[
\begin{gathered}
U=x^{2}\cdot y/z,     V=y^{2}\cdot z/x,     W=z^{2}\cdot x/y,\\
p=a\cdot U^{2}\cdot W+b\cdot V^{2}\cdot U+c\cdot W^{2}\cdot V+d\cdot U\cdot V\cdot W,\\
P=p+U\cdot V\cdot Q_{0}+U\cdot W\cdot Q_{1}+V\cdot W\cdot Q_{2}+g.
\end{gathered}
\]

Substitution gives \(F=P\). The target is the weighted fourfold \(\mathcal W=\{P=0\}\subset \mathbb P(2,2,2,1,1,1)\). On a chart \(Y_{j}=1\) and \(x\cdot y\cdot z\ne0\), the exponent matrix for \((x,y,z)\mapsto (U,V,W)\) is

\[
\begin{gathered}
\begin{pmatrix}2&1&-1\\-1&2&1\\1&-1&2\end{pmatrix},
\qquad \det=14.
\end{gathered}
\]

Its kernel is generated by \(\sigma \) and the simultaneous sign change of \(x,y,z\), the latter being \(\tau \) projectively on this chart. Thus the rational map has degree fourteen and identifies the function field of \(\mathcal W\) with the invariant function field of \(X\). The full inverse image of \(P=0\) is \(F=0\), which is irreducible because a reducible projective hypersurface of this dimension is singular along an intersection of components.

We check quasismoothness on every coordinate stratum. Smoothness of \(F\) implies smoothness of its plane restrictions \(F(X,0)\) and \(g(Y)\), because derivatives in the omitted coordinates vanish there. It also forces \(a\cdot b\cdot c\ne0\) by examining the three \(X\)-coordinate points. On \(U\cdot V\cdot W\ne 0\), the coordinate map is étale, with Jacobian \(14\cdot x\cdot y\cdot z\), so a singular cone point of \(P\) would lift to one of \(F\). If \(U=0\) and \(V\cdot W\ne 0\), then \(P_V=W\cdot(c\cdot W+Q_{2})\) and \(P_W=V\cdot(2\cdot c\cdot W+Q_{2})\); these cannot both vanish. The other two such strata follow cyclically. If \(U\ne 0,V=W=0\), the equation reduces to \(g=0\): for \(Y\ne 0\) use \(\nabla g\ne 0\), while for \(Y=0\) use \(P_W=a\cdot U^{2}\ne 0\). Treat the \(V\)-only and \(W\)-only strata in the same way. If \(U=V=W=0\), use smoothness of \(g\) once more. These exhaust the nonzero cone points.

The singular locus of the weighted ambient space meets \(\mathcal W\) along the smooth plane cubic \(p=0\) at \(Y=0\). Transversely the singularities are \(\frac12(1,1,1)\), since the three \(Y\) directions are the odd stabilizer directions. Their age is \(\frac32\), so they are terminal. Weighted adjunction gives \(-K_\mathcal W=\mathcal O(3)\). The [uniruledness corollary](02-geometric-support.md#fano-varieties) gives divisor-supported \(H^4\) on a resolution. Quotient transfer then supports \(H^4(X)^{\tau,\sigma}\), including the boundary terms introduced when resolving the rational map.

**Character dimensions.** The residue volume is invariant under \(\sigma\) and anti-invariant under \(\tau\). The corresponding degree-six numerator space is

\[
x\cdot y\cdot z\cdot k[Y_{0},Y_{1},Y_{2}]_{3} \oplus  \operatorname{span}\{x^{3}\cdot y^{2},y^{3}\cdot z^{2},z^{3}\cdot x^{2}\}\cdot k[Y_{0},Y_{1},Y_{2}]_{1}.
\]

There are \(10+9=19\) directions. The degree-six odd Jacobian generators \(Y_j\cdot F_{X_i}\) and \(X_i\cdot F_{Y_j}\) have nonzero \(\sigma\)-characters \(-w_i\) and \(w_i\), with \(w_i\in\{1,2,4\}\). None of the nineteen invariant directions is therefore Jacobian-trivial.

Write \(\zeta=e^{2\pi i/7}\). For any character \(\zeta^k\), its Hodge dimensions follow from one equivariant Koszul series. In the ring with \(u^{7}=v^{2}=1\), take the coefficient of \(t^{6q}\cdot u^k\cdot v\) in

\[
\begin{gathered}
\prod _{i} (1-t^{5}\cdot u^{-w_{i}}\cdot v^{e_{i}})/(1-t\cdot u^{w_{i}}\cdot v^{e_{i}}),\\
w=(1,2,4,0,0,0),     e=(0,0,0,1,1,1).
\end{gathered}
\]

The odd-numerator dimensions are as follows. The rows of degrees \(6,12,18\) give the Hodge types \((3,1),(2,2),(1,3)\), respectively.

| Degree | \(k=0\) | \(k=1\) | \(k=2\) | \(k=3\) | \(k=4\) | \(k=5\) | \(k=6\) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| \(6\) | \(19\) | \(37\) | \(37\) | \(26\) | \(37\) | \(26\) | \(26\) |
| \(12\) | \(128\) | \(123\) | \(123\) | \(123\) | \(123\) | \(123\) | \(123\) |
| \(18\) | \(19\) | \(26\) | \(26\) | \(37\) | \(26\) | \(37\) | \(37\) |

For the invariant character, the middle entry is \(395-276+9=128\), the three terms being the polynomial, first Koszul and second Koszul contributions. This gives primitive rank \(166\). ∎

The same monomial count in \(S_6\) gives fifty coefficients. Diagonal \(X\) changes and all \(Y\) changes preserve the family, so its projective saturation has dimension at most \(49+6=55\). At the smooth split Klein member, the six off-diagonal \(X\) orbit derivatives are nonzero and have the six distinct nontrivial \(\sigma\)-characters. They supply six independent directions outside the invariant family, proving equality. The member is smooth: a zero coordinate at a common zero of the ternary Klein gradient forces all coordinates to vanish; on the coordinate torus, multiplying its three derivative equations gives \(1=(-5)^3\), a contradiction. Thus the family has projective dimension 49 and saturated dimension 55, with quotient dimension 38.

### Rational character sectors

Write \(H=H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) and \(e_0=\frac17\cdot\sum_{j=0}^6\sigma^{j*}\). The rational group algebra is \(\mathbb Q[C_7]\simeq\mathbb Q\times\mathbb Q(\zeta)\), so its two isotypic projectors give

\[
H=e_0\cdot H\oplus(1-e_0)\cdot H,\qquad
h(e_0\cdot H)=(19,128,19),\qquad
h((1-e_0)\cdot H)=(189,738,189).
\]

All six nontrivial characters belong to one orbit under \(\operatorname{Gal}(\mathbb Q(\zeta)/\mathbb Q)\). The inverse-character pairs \(\{1,6\},\{2,5\},\{3,4\}\) define three real summands, each of type \((63,246,63)\); their projectors have coefficients in \(\mathbb Q(\zeta+\zeta^{-1})\), rather than \(\mathbb Q\). To pass from this character decomposition to irreducibility as a rational variation, we use the Higgs field.

### Irreducibility of the nontrivial sector

::: theorem cyclic-seven-higgs Irreducibility after dominant base change

Let \(\mathcal B\) be the smooth locus of the fifty-dimensional coefficient family, and let \(\mathbb V=(1-e_0)\cdot H^4(\mathcal X/\mathcal B,\mathbb Q)^\tau_{\mathrm{prim}}\). Then the pullback of \(\mathbb V\) to every smooth connected variety dominating \(\mathcal B\) has no proper nonzero rational sub-variation.

:::

*Proof.* At the split member

\[
F_K=X_0^5X_1+X_1^5X_2+X_2^5X_0+Y_0^6+Y_1^6+Y_2^6,
\]

the six partial derivatives reduce modulo five to a permutation of \(Z_0^5,\ldots,Z_5^5\). Thus \(F_K\) has smooth reduction and its Jacobian ring there is \(\mathbb F_5[Z]/(Z_0^5,\ldots,Z_5^5)\). Write \(R_d^{\pm,k}\) for numerator parity \(\pm\) and \(\sigma\)-weight \(k\), and put \(T=R_6^{+,0}\) and \(U=\bigoplus_{k=1}^6R_6^{-,k}\). The standard monomials have exponents between zero and four. To compute the products, add exponent tuples and discard sums with an entry above four. Each monomial of \(T\) sends the basis elements it does not kill to distinct monomials. Thus the common kernel has as basis the monomials killed by every monomial of \(T\). The [character script](../scripts/verify-klein-characters.py) reproduces the table.

| Calculation | Result |
| --- | --- |
| \(\dim T\), \(\dim U\), \(\dim R_{12}^{+,0}\) | \(38,189,111\) |
| \(T\cdot T\) | all of \(R_{12}^{+,0}\) |
| \(T\cdot R_6^{-,k}\), for each \(k\ne0\) | all \(123\) dimensions of \(R_{12}^{-,k}\) |
| Common kernel of \(T:R_{12}^{-,k}\to R_{18}^{-,k}\) | zero, for each \(k\ne0\) |
| \(\Xi^{\mathsf T}\cdot B_m=B_m\cdot\Xi\) on \(U\), for every \(m\in R_{12}^{+,0}\) | dimension three, consisting of scalars on each inverse-character pair |

Here \(B_m(a,b)=\operatorname{soc}(m\cdot a\cdot b)\), with the socle functional normalized by \(Z_0^4\cdots Z_5^4\). Each monomial \(m\) gives a partial permutation matrix: an entry is one precisely when the exponents of \(m,a,b\) sum to \((4,\ldots,4)\). The self-adjoint equations therefore equate two entries of \(\Xi\) or set one entry to zero. They force every off-diagonal entry to vanish and identify the diagonal entries exactly within the three inverse-character pairs. In particular, the calculation checks maps between different pairs as well as maps within one pair.

The graded Jacobian components are free over \(\mathbb Z_{(5)}\), and the standard monomials lift bases. Multiplication and the normalized socle pairing consequently lift over \(\mathbb Z_{(5)}\), so these ranks are lower bounds in characteristic zero. The three operators \(1,\sigma^*+(\sigma^*)^{-1},(\sigma^*)^2+(\sigma^*)^{-2}\) always give independent solutions to the self-adjoint equations on \(U\). Hence the solution space has dimension exactly three in characteristic zero. The products of tangent directions span every \(B_m\), and [@cyclotomic-higgs] proves the assertion. ∎

::: corollary cyclic-seven-gysin A bound for dominating families of divisors

Suppose a family of divisor supports is defined over a smooth connected base dominating \(\mathcal B\). Resolve its components and shrink the base so that their Gysin images form sub-variations. If the image projects nontrivially to \(\mathbb V\), it projects onto \(\mathbb V\), and the original resolved components \(E_i\) satisfy

\[
\sum_i h^{2,0}(E_i)\ge189.
\]

:::

*Proof.* Apply [@cyclic-seven-higgs] to the projected image. Its \((3,1)\) part has dimension \(189\), so strictness of the Hodge filtration for the projected Gysin map gives the inequality. ∎

The rational projector \(\frac12\cdot(1+\tau^*)\cdot(1-e_0)\) preserves divisor support, using the union of the translates of the original divisor. If the unprojected Gysin image already contains a nonzero class of \(\mathbb V_{\mathbb C}\), its intersection with \(\mathbb V\) is a nonzero rational sub-variation and is therefore all of \(\mathbb V\); in that case the original divisor supports the entire sector. These conclusions require dominance over \(\mathcal B\). A class supported on an isolated member, or a construction over a proper subfamily, does not by itself satisfy that hypothesis.

## 14.4 Quotient representations and extension obstructions

An auxiliary quotient must both have divisor-supported cohomology and reach the required representation of the covering variety. The [averaging ideal](02-geometric-support.md#averaging-projectors-and-the-part-served-by-a-quotient) separates these two conditions: a new correspondence can enlarge the supported image, whereas changing a residue representative within an existing quotient does not enlarge its averaging ideal.

To apply [@generic-support] to a given coefficient space, the support construction must dominate that space. The following calculations determine the dimensions and cohomological images of the paired-sign and natural cubic-cover constructions, then compare the source and target dimensions of a direct Fano-extension density test.

### The transcendental part of the surface fibers

The dimension gap is explicit. Paired signs and global \(Y\)-evenness leave 74 coefficients, since for pair degrees \(2k_i\) their monomial count is
\[
\frac12\cdot\sum_{k_0+k_1+k_2=3}
\left(\prod_i(2k_i+1)+1\right)=74.
\]
The diagonal torus preserves this space and the twelve off-diagonal Fermat orbit derivatives lie outside it, so its block-linear saturation has affine dimension \(74+12=86\), against 236 for all even sextics. No construction confined to these symmetries can dominate the full coefficient space.

The fibers show what is lost geometrically. Write an arbitrary even sextic as
\[
F=\sum_{j=0}^3F_{6-2j,2j}(X,Y).
\]
Fix \(c_i=(Y_i/X_i)/(Y_0/X_0)\), with \(c_0=1\), and quotient by \(\tau\). With \(b=(Y_0/X_0)^2\), the surface over these passive parameters compactifies to
\[
\sum_{j=0}^3 b^j\cdot r^{3-j}\cdot F_{6-2j,2j}(X,cX)=0
\quad\text{in}\quad\mathbb P^2_X\times\mathbb P^1_{(b:r)}.
\]
Its bidegree is \((6,3)\). For general coefficients it is smooth, with
\[
K=\mathcal O(3,1),\qquad q=0,\qquad p_g=20.
\]
Indeed, at fixed nonzero \(c_i\) every degree-six \(X\)-monomial occurs in each coefficient of \(b^j\cdot r^{3-j}\), so the original coefficient space surjects onto the complete \((6,3)\) linear system. Bertini and adjunction apply. Paired signs replace \(X_i\) by \(u_i=X_i^2\), giving bidegree \((3,3)\) and \(p_g=2\). The additional order-three quotient in the proof of [@paired-sign-sector] removes the two holomorphic forms, giving \(p_g=0\). The sequence
\[
20\quad\longrightarrow\quad2\quad\longrightarrow\quad0
\]
records the dimensions of holomorphic two-forms after the successive quotients.

Even on the smooth \((3,3)\) surface, the nontrivial order-three characters remain substantial. Its Euler number is 36 and \(b_2=34\), while its free quotient has \(b_2=10\). Each nontrivial complex eigenspace therefore has dimension twelve; the characters of the holomorphic forms give Hodge dimensions \((1,10,1)\). The ten-dimensional invariant eigenspace is entirely algebraic; the other two contain holomorphic two-forms. Thus \(P=H^2_\eta(S)\) retains both nontrivial characters. This excludes a proof by vanishing of the whole fiber sector. By [Chapter 3](03-fibrations.md#32-the-middle-degree-theorem), a particular class may still vanish after taking cohomology in the two base variables or passing to the image in rational cohomology.

Without the extra diagonal symmetry, the paired cubic has coefficients of degree at most three in \(b\); its Jacobian coefficients have degrees at most twelve and eighteen. A minimal Weierstrass model with fundamental line bundle \(\mathcal O_{\mathbb P^1}(n)\) has \(\chi(\mathcal O)=n\) and canonical bundle pulled back from \(\mathcal O(n-2)\); see [Schütt–Shioda, §§6.6 and 8.2](https://arxiv.org/abs/0907.0298). The minimal degree-\((12,18)\) case has \(n=3\) and Kodaira dimension one, so the surface is not dominated by a family of rational curves with passive parameters fixed. Coprime coefficients and an exact degree-eighteen coefficient give a useful minimality criterion: they exclude nonminimality at finite places and infinity, respectively.

### The natural cubic cover and its standard representation

There is a second useful reduction for every even sextic. Let
\[
B=\mathbb P^2_X\times\mathbb P^2_Y,\qquad
(a,b,c,d)=(F_{6,0},F_{4,2},F_{2,4},F_{0,6}).
\]
Along the line \([\lambda X:\mu Y]\), the quotient \(Q=X/\tau\) has equation
\[
a+b\cdot t+c\cdot t^2+d\cdot t^3=0,\qquad t=(\mu/\lambda)^2,
\]
on the corresponding trivializations. Its discriminant is the section of \(\mathcal O_B(12,12)\)
\[
\Delta=b^2\cdot c^2-4\cdot a\cdot c^3-4\cdot b^3\cdot d-27\cdot a^2\cdot d^2+18\cdot a\cdot b\cdot c\cdot d.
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

::: proposition cubic-averaging Obstruction from the standard representation

No collection of uniruled intermediate quotients of the \(S_3\)-Galois closure of the natural cubic cover can serve \(V_{\mathrm{std}}\) through the averaging ideal of §2.1.

:::

*Proof.* Only the first two quotients in the table have standard invariants. Neither is uniruled, since uniruledness of \(Z\) would descend through its generically finite map to \(Q\). ∎

This restriction concerns the quotient strategy. As [@surface-fibrations] shows, nonuniruledness itself is compatible with divisor support.

### A dimension obstruction to the direct Fano-extension density test

Another possible source of cycles is a containing Fano variety: vary it while keeping the section fixed, find rational Hodge classes on it, and restrict their algebraic representatives. This is the strategy of [Voisin's threefold argument](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). Its direct ordinary extension to a sextic fourfold has a dimension obstruction. A one-coordinate extension is a fivefold, whose middle cohomology has odd weight and supplies no middle \(p,p\) classes. Consider instead the two-coordinate extension

\[
X=Y\cap\{u=v=0\},\qquad Y=\{G=0\}\subset\mathbb P^7,
\]

where \(Y\) is a smooth sextic sixfold, \(G|_{u=v=0}=F\), and the involution has the original three positive and three negative eigendirections plus signs \((\epsilon_u,\epsilon_v)\). Let \(R(G)\) be its Jacobian ring. The residue identification includes the determinant character:

\[
H^{6-p,p}(Y)_{\mathrm{prim}}^\sigma
\simeq R(G)_{6(p+1)-8}^{\det\sigma},
\qquad \det\sigma=-\epsilon_u\cdot\epsilon_v.
\]

Thus an invariant \((3,3)\) class is represented by \(Q\in R_{16}^{\det\sigma}\), and its first-order Hodge condition in a fixed-section direction \(g\) is multiplication

\[
g\longmapsto Q\cdot g\in R_{22}^{\det\sigma}
\simeq H^{2,4}(Y)^\sigma.
\]

::: proposition fano-extension Fixed-section deformations of sextic sixfolds

For every choice of normal signs the fixed-section map \(g\mapsto Q\cdot g\) fails to surject onto \(H^{2,4}(Y)^\sigma\). The source and target dimensions are as follows.

| Signs on \((u,v)\) | Invariant sextic coefficients | Fixed-section directions | After pointwise-fixing coordinate changes | \(h^{2,4}(Y)^\sigma\) |
| --- | ---: | ---: | ---: | ---: |
| \((+,+)\) or \((-,-)\) | 883 | 647 | at most 637 | 6503 |
| \((+,-)\) | 868 | 632 | at most 624 | 6596 |

:::

*Proof.* There are 236 invariant sextic coefficients on the fixed \(\mathbb P^5\), explaining the subtraction in the third column. The equivariant projective transformations fixing that \(\mathbb P^5\) pointwise have dimension ten for equal normal signs and eight for opposite signs. They contribute trivial Hodge variation. Even the unquotiented dimensions 647 and 632 are already too small, so the conclusion does not depend on this refinement.

For reproducibility, if \(a+b=8\) are the positive and negative coordinate counts, the first numeric column is

\[
\sum_{\substack{0\le j\le6\\j\text{ even}}}
\binom{j+b-1}{b-1}\cdot\binom{6-j+a-1}{a-1}.
\]

The last column counts degree-ten monomials with each exponent at most four and polynomial character \((-1)^b\), rather than invariably taking polynomial character \(+1\). This is the determinant twist above; complex conjugation identifies the \((4,2)\) and \((2,4)\) dimensions. The equivariant Koszul formula makes these counts constant on the smooth invariant locus. The same calculation in degree four gives \(h^{5,1}(Y)^\sigma=155\) and 170, respectively. ∎

Consequently this fixed-section sixfold construction cannot provide the full invariant Hodge-bundle submersion used to obtain dense rational middle Hodge classes in the Voisin argument. The dimension bound concerns that density map: it gives no obstruction to divisor support from independently supplied cycles, smaller subvariations or different ambient geometry.

A similar deficit persists for moving weighted-Fano fourfold extensions of a general even sextic, where the Hodge conjecture for rational \((2,2)\)-classes holds directly by [Chapter 2, §2.2](02-geometric-support.md) and the section inside \(X\) is allowed to move:

- The double cover \(W_6=\{H_1(Z)=0,\;F(Z)+t\cdot A_3(Z)+t^2=0\}\subset\mathbb P(1^6,3)\) of a moving hyperplane is a smooth Fano fourfold of index two with \((h^{3,1},h^{2,2})=(70,382)\). The moving pairs \((H_1,A_3)\) have dimension \(40\) against \(h^{3,1}=70\); restricting to \(\tau\)-equivariant families gives \(18\) parameters against \(h^{3,1}(W_6)^\tau=32\), or \(21\) against \(38\), according to the \(\tau\)-parities of \(H_1\) and \(t\).
- The double cover \(W_{(2,6)}=\{Q_2(Z)=0,\;F(Z)+t\cdot A_3(Z)+t^2=0\}\subset\mathbb P(1^6,3)\) of a moving quadric fourfold is a smooth Fano fourfold of index one with \((h^{3,1},h^{2,2})=(196,912)\). The moving pairs \((Q_2,A_3)\) modulo \(Q_2\cdot S_1\) have dimension \(20+50=70\) against \(h^{3,1}=196\); restricting to \(\tau\)-equivariant families gives \(36\) parameters (for \(\tau\)-even \(Q_2\)) or \(33\) (for \(\tau\)-odd \(Q_2\)) against \(h^{3,1}(W_{(2,6)})^\tau=98\).

To obtain the Hodge numbers, let \(B\) be the base of the double cover, of degree \(d=1\) or \(2\) in \(\mathbb P^5\). Complete the square in \(t\). By adjunction \(K_W=\mathcal O_W(d-3)\) as a line bundle. Twist the normal sequence by \(K_W\). The weighted Euler sequence and vanishing of intermediate cohomology of the twists \(\mathcal O_W(k)\) by the Koszul resolution identify \(H^{3,1}(W)=H^1(T_W\otimes K_W)\) with the cokernel on sections of the map from the ambient tangent bundle to the normal bundle, both twisted by \(K_W\). The \(t\)-derivative removes all terms divisible by \(t\). For a hyperplane, eliminate \(H_1\) first, leaving quartics in five variables. For a quadric, the constant vector fields in the six ordinary coordinates map isomorphically to linear forms by differentiation of \(Q_2\), eliminating the first normal component. This leaves quintics modulo \(Q_2\cdot S_3\), of dimension \(252-56=196\).

For the moving pairs, add the projective dimension of the equation of \(B\) to the number of cubics on \(B\). In the equivariant count the cubic has the sign of \(t\). A hyperplane of fixed sign has two parameters. On the five remaining coordinates let \(\epsilon\) be the product of their signs times the sign of \(t\). By adjunction the invariant quartic numerators have sign \(\epsilon\). Counting cubic and quartic monomials gives \((2+16,32)\) for \(\epsilon=-1\) and \((2+19,38)\) for \(\epsilon=1\). For the quadric, cubics and quintics modulo its equation split equally between signs. Indeed, exchanging the two blocks of three interchanges the signs in every odd degree. Multiplication by \(Q_2\) either preserves the signs or interchanges them, so its multiples in each odd degree also split equally. Thus the two parameter counts are \(11+25\) and \(8+25\), and either sign gives \(196/2=98\).

Finally the branch threefold \(D\) has degrees \((d,6)\) in \(\mathbb P^5\). Its Euler characteristic from the tangent sequence is
\[
e(D)=6\cdot d\cdot[z^3]\frac{(1+z)^6}{(1+d\cdot z)\cdot(1+6\cdot z)}.
\]
This gives \(-516\) and \(-1296\), respectively. With \(e(B)=5,6\), the double cover formula and weak Lefschetz give \(h^{2,2}(W)=2\cdot e(B)-e(D)-4-2\cdot h^{3,1}(W)\).

::: remark comparison-threefolds The threefold count

The same comparison of dimensions can be favorable for the threefold fibers of a pencil. For a weighted Calabi–Yau threefold with a symmetry moving its holomorphic form, [Chapter 7](07-hodge-loci.md) computes the count for a divisor class on an invariant surface section and proves support of the invariant sector when the count is positive, one such class moves with nonzero Abel–Jacobi derivative, and the Higgs field admits only scalar symmetries.

:::

### A dimension count for surface sections of the fourfold

The count of Chapter 7 can also be made on the fourfold itself, and there it is unfavorable. Let \(h_1,h_2\) be forms of degrees \(e_1\le e_2\) and \(Y\)-parities \(\kappa_1,\kappa_2\), cutting a smooth surface \(D=X\cap\{h_1=h_2=0\}\) on a smooth even sextic. Then \(N_{D/X}=\mathcal O_D(e_1)\oplus\mathcal O_D(e_2)\) and \(K_D=\mathcal O_D(e_1+e_2)\). Put \(A=\mathbb C[Z]/(F,h_1,h_2)\). The motions of \(D\) through \(\tau\)-stable sections of the fixed fourfold, and the \(\tau\)-invariant two-forms, are

\[
A_{e_1}^{\kappa_1}\oplus A_{e_2}^{\kappa_2}
\qquad\text{and}\qquad
H^{2,0}(D)^\tau\simeq A_{e_1+e_2}^{-\kappa_1\cdot\kappa_2}.
\]

The second identification is through the residues of \(\sigma\cdot\Omega/(F\cdot h_1\cdot h_2)\), and its sign is the action of \(\tau\) on \(\Omega\). A \(\tau\)-invariant divisor class on \(D\) stays of type \((1,1)\) to first order along the kernel of a map from the first space to the dual of the second. Where the locus of pairs \((X,D)\) carrying the class is cut out transversally, its fibers over the even sextics have dimension equal to the difference of the two dimensions, and it does not dominate the even sextics when the difference is negative.

Curves of one class on \(D\) form a linear system, which carries no two-forms. A parameter surface for the [curve-family criterion](05-variation.md#53-curve-families-and-the-parity-of-deformations) therefore needs two independent motions of \(D\), so the difference must be at least two. The parity-graded Hilbert series of \(A\) is

\[
\frac{(1-t^6)\cdot(1-s^{a_1}\cdot t^{e_1})\cdot(1-s^{a_2}\cdot t^{e_2})}{(1-t)^3\cdot(1-s\cdot t)^3},
\]

where \(s^2=1\), \(s\) marks odd degree in \(Y\), and \(a_i\) is \(0\) or \(1\) as \(h_i\) is \(Y\)-even or \(Y\)-odd. The difference is negative for all \(e_1\le e_2\le4\). Its largest value over the parities is:

| \((e_1,e_2)\) | \((1,1)\) | \((1,2)\) | \((1,3)\) | \((1,4)\) | \((2,2)\) | \((2,3)\) | \((2,4)\) | \((3,3)\) | \((3,4)\) | \((4,4)\) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Motions minus invariant two-forms | \(-1\) | \(-6\) | \(-12\) | \(-24\) | \(-22\) | \(-54\) | \(-93\) | \(-118\) | \(-216\) | \(-379\) |

The best case is two linear forms of the same parity: two motions against three invariant two-forms. For linear sections that are not \(\tau\)-stable, \(h^0(N_{D/X})=8\) and \(p_g(D)=10\).

::: remark section-scope Scope of the dimension count

This count concerns classes whose locus is cut out transversally, on complete-intersection surfaces of these degrees. It gives no obstruction to loci of excess dimension, to surfaces that are not complete intersections, to curve families constructed directly as in [Chapter 11](11-weighted-threefolds.md), or to Hodge loci on a second fourfold cut by singular quadric sections as in [Chapter 13, §13.4](13-hodge-families.md#134-split-quadric-sections-and-a-paired-exchange-fourfold-family).

:::
