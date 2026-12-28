# 5. Variation and propagation of support

[Previous: rational constructions](04-explicit-constructions.md) · [Contents](README.md) · [Next: rational propagation](06-rational-propagation.md)

A divisor on one member of a family need not persist under deformation. We study when a supported class generates a subvariation, when that subvariation is the whole sector, and how support propagates to other smooth members. Multiplication in the Jacobian ring gives the infinitesimal tests. The geometric generic criterion leads to specialization throughout the smooth even-sextic family; curve incidence and monomial multiplication then give criteria for applying this argument to other families.

Write \(S=\mathbb C[X_0,X_1,X_2,Y_0,Y_1,Y_2]\), with \(\tau(X,Y)=(X,-Y)\), and let \(S_m^\pm\) denote the spaces of forms of degree \(m\) and even or odd total \(Y\)-parity. For \(X=V(F)\), write \(J(F)\) for the gradient ideal, \(R(F)=S/J(F)\), and \(h=c_1(\mathcal O_X(1))\). The [invariant Hodge pieces](01-support-and-certificates.md#the-invariant-hodge-numbers) are graded pieces of this ring. Differentiation of residues in a coefficient direction induces multiplication by that direction on the graded pieces, up to a nonzero scalar.

## 5.1 A generic support criterion

Let \(B\) be the open set parametrizing smooth hypersurfaces in the affine space of even sextic equations over \(\mathbb Q\). We compute Betti cohomology at the **geometric generic** point via an embedding \(\overline{\mathbb Q(B)}\hookrightarrow\mathbb C\). This amounts to choosing a complex equation lying on no proper closed subset of \(B\) defined over \(\mathbb Q\). For a **very general member** we further exclude a countable union of proper closed algebraic subsets over \(\mathbb C\).

::: theorem generic-support Support on the geometric generic even sextic

On the geometric generic even sextic let
\[
 V=H^4(X,\mathbb Q)_{\rm prim}^{\tau=1}.
\]
A divisor supporting any nonzero class of \(V_{\mathbb C}\) supports all of \(V\) on that same divisor. Over every smooth connected dominant base change of the smooth even-sextic family, every flat Hodge endomorphism of \(V\) is scalar, even with real coefficients.

:::

::: remark infinitesimal-support A fixed fiber

The infinitesimal statement in [@multiplication-lemma] holds at **every smooth even sextic**, using the full space of even deformations. The subspace supported on a divisor of a single fiber need not extend to a subvariation, even when the divisor deforms. For a test on a fixed fiber see the Galois-span criterion in [@galois-span].

:::

### Multiplication at a smooth member

Partition the six variables into blocks, two of which, \(P,Q\), have at least two variables each. Let \(F\) be even in each block and \(X\) smooth. Use \(0\) for even parity in every block and \(\rho\) for odd parity in \(P,Q\) and even parity elsewhere. Write \(R=S/J(F)\). The numerator spaces
\[
 R_6^\rho,\qquad R_{12}^\rho,\qquad R_{18}^\rho
\]
are the three Hodge pieces of a rational sector, by the residue character formula in [@residue-character]. For the two blocks of three this is \(V\). The Higgs maps are multiplication by \(t\in S_6^0\), up to a nonzero scalar at each step, by differentiation of the residue in direction \(t\).

::: lemma multiplication-lemma Scalar endomorphisms for block-even deformations

Suppose endomorphisms \(A\) of \(R_6^\rho\) and \(B\) of \(R_{12}^\rho\) satisfy
\[
 B(t\cdot u)=t\cdot A(u)\qquad(t\in S_6^0,\ u\in R_6^\rho).
\]
Then both are the same scalar. In particular every graded endomorphism commuting with the Higgs maps on all three pieces is scalar.

:::

*Proof.* We recover \(A\) from a functional on the one-dimensional socle \(R_{24}\). The complete intersection pairing is perfect and the socle has parity \(0\), as is seen from the Hessian determinant.

Let \(L=(P)\cap(Q)\) be the monomial ideal of terms involving both distinguished blocks. We need
\[
 L_{17}\twoheadrightarrow R_{17},\qquad
 (L/J(F)L)_{24}\ \xrightarrow{\ \sim\ }\ R_{24}.
\]
To see this, restrict the Koszul complex \(K\) of the six partials to a coordinate subspace obtained by omitting whole blocks. The omitted partials vanish there by parity. The remaining partials have no common projective zero by smoothness, so form a regular sequence. With \(m\) variables left, the homology in position \(j\) is a sum of copies of their Jacobian ring shifted by \(5\cdot j\), hence vanishes in degrees above \(4\cdot m+5\cdot j\). This includes the origin with ring \(\mathbb C\). Tensor \(K\) termwise with
\[
 0\longrightarrow S/L\longrightarrow S/(P)\oplus S/(Q)
 \longrightarrow S/(P,Q)\longrightarrow0 .
\]
The middle rings have at most four variables and the last at most two. The long exact sequence gives \(H_j(K\otimes S/L)_d=0\) for \(d>16+5\cdot j\), since \(8+5\cdot (j+1)\le16+5\cdot j\). Now use \(0\to L\to S\to S/L\to0\) in positions zero and one to obtain the two assertions.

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

*Proof of [@generic-support].* A flat Hodge endomorphism commutes on the graded pieces with every Higgs map. At a submersive point of a dominant base change [@multiplication-lemma] applies in all directions. Scalarity there gives scalarity everywhere by flatness. A real subvariation has a flat orthogonal projector of Hodge type \((0,0)\) by polarization, so it is zero or the whole sector.

A divisor at the geometric generic point spreads over a dominant finite-type base change. The same argument works for any complex divisor after the chosen embedding. Include the finitely many extra coefficients in the field to be spread out. Resolve the pair and shrink the base so the resolved components form smooth projective families. By [@gysin-description] the supported space is the sum of the component Gysin images. Intersect it with the sector. Images and intersections are rational subvariations, so one nonzero class in the intersection forces the whole sector. This proves the theorem and the same assertion for the block families of the lemma. No stability of the divisor under the group is required. ∎

::: corollary component-projection Projection from a single component

At the geometric generic point of any of these block families, a nonzero **projection** of a component Gysin image to a sector also surjects, since the projected image is itself a subvariation. For projected classes one may need to adjoin translates and a hyperplane to the support. In particular, if the supported space contains the sector, some single component projects onto it. Strictness then gives
\[
 h^{2,0}(\widetilde D_i)\ge \dim V^{3,1}=208
\]
in the full even case. Components contracted into codimension at least two have zero \((3,1)\) image.

:::

## 5.2 One certificate for the whole family

::: corollary one-certificate A fixed odd numerator

Let \(X\) be the geometric generic even sextic. Fix any nonzero odd sextic \(A\) over \(\overline{\mathbb Q}\), for example \(X_0^3\cdot Y_0^3\). The following are equivalent.

1. There is a certificate for \(A\) at \(q=1\) on \(X\).
2. Some divisor on \(X\) supports a nonzero class of \(V_{\mathbb C}\).
3. The invariant fourth cohomology of \(X\) is supported on a divisor.
4. On **every smooth even sextic** the invariant fourth cohomology is supported on a divisor, which may depend on the member.

:::

*Proof.* The fixed odd sextics vanishing in the generic Jacobian ring form a subspace stable under changes of coordinates in the two blocks. The three bidegrees \((5,1),(3,3),(1,5)\) are pairwise nonisomorphic irreducible representations of \(\mathrm{GL}_3\times\mathrm{GL}_3\), so this subspace is a sum of whole bidegrees. Each contains a monomial with all exponents at most four. Such a monomial gives a section of the locally free degree-six Jacobian quotient over the smooth locus, nonzero at Fermat and hence generically. The subspace is therefore zero.

Thus the residue in 1 has nonzero \((3,1)\) component. By [@generic-residue] this gives 2 from 1.

By [@generic-support], the divisor in 2 supports all of \(V\). It also supports \(h^2\), since its class is a nonzero multiple of the hyperplane class \(h\) by weak Lefschetz. This proves 3 on the same divisor. Apply [@invariant-specialization] to \(\langle\tau\rangle\) over \(B\) to obtain 4. Finally 4 implies 3, which gives 1 by [@generic-residue]. ∎

Thus one certificate for any nonzero invariant primitive residue on the geometric generic member gives certificates for all odd numerators at all positive pole orders on every smooth member by [@all-pole-orders].

### The generalized Hodge conjecture at a very general member

Write \(V_+=V\) and \(V_-=H^4(X,\mathbb Q)^{\tau=-1}\).

::: theorem very-general-ghc Hodge coniveau of the two eigenspaces

On a very general smooth even sextic fourfold,
\[
 N^1_{\text{h}}H^4(X,\mathbb Q)=H^4(X,\mathbb Q)^\tau
 =\mathbb Q h^2\oplus V_+ .
\]
For such an \(X\), the four conditions of [@one-certificate] are also equivalent to the full rational generalized Hodge conjecture on \(X\).

:::

*Proof.* First consider the anti-invariant part. Since the residue volume changes sign, its Hodge pieces in decreasing first index are
\[
 R_0^+,\quad R_6^+,\quad R_{12}^+,\quad R_{18}^+,\quad R_{24}^+ ,
\]
where \(+\) on the Jacobian ring denotes **even numerator parity**. The holomorphic four-form corresponds to \(1\in R_0^+\). Iterated Higgs maps in the even directions generate all five pieces from this one vector. Indeed the products
\[
 \operatorname{Sym}^j R_6^+\longrightarrow R_{6\cdot j}^+
\]
are surjective already at the level of polynomials. Each block contributes an even number of variables to the monomial, counted with multiplicity. Pair them within their blocks, then group the pairs in threes. Thus any graded endomorphism commuting with the Higgs maps is determined by its scalar on \(R_0^+\). For \(V_+\) [@multiplication-lemma] gives the same scalarity conclusion.

To pass from flat endomorphisms to those of a single fiber, apply [Cattani–Deligne–Kaplan, Theorem 1.1](https://arxiv.org/pdf/alg-geom/9402009#page=2) to the two polarized variations of weight zero \(\operatorname{End}(V_\pm)\), using the lattices from integral cohomology. For each integer bound on the polarization norm, the space of integral \((0,0)\) classes of bounded norm is algebraic and finite over the base. Discard the images of nondominant components and the exceptional loci where the reduced dominant components fail to be étale. Over the remaining open every such class extends locally as a flat Hodge endomorphism. Taking all bounds and clearing denominators gives this conclusion for every rational Hodge endomorphism at a very general point.

A local flat Hodge endomorphism commutes on the graded pieces with every Higgs map. Since it preserves the Hodge decomposition, scalarity there gives
\[
 \operatorname{End}_{\rm Hdg}(V_+)=\mathbb Q,\qquad
 \operatorname{End}_{\rm Hdg}(V_-)=\mathbb Q .
\]
Both structures are simple by polarization. By the discussion following [@hypersurface-ghc], simplicity of \(V_-\) gives the displayed equality. The full conjecture thus reduces to divisor support of the invariant part, condition 3 of [@one-certificate]. ∎

::: remark special-coniveau Hodge coniveau on special fibers

Invariant support specializes. The equality \(N^1_{\text{h}}H^4(X,\mathbb Q)=H^4(X,\mathbb Q)^\tau\) can fail on special fibers. [@square-projector] gives a different way to control the anti-invariant part there.

:::

### A fixed divisor on the Fermat member

::: example fermat-cones Two cones over a sextic surface

Although [@multiplication-lemma] holds at the Fermat member, the following divisor supports exactly **ten of the 208 invariant \((3,1)\) directions**. Take
\[
 X=\left\{\sum_{i=0}^2(X_i^6+Y_i^6)=0\right\},\qquad
 D_\pm=X\cap\{X_0=\pm\lambda\cdot Y_0\},\qquad \lambda^6=-1.
\]
The components of \(D=D_+\cup D_-\) are cones over their common smooth sextic surface \(S=X\cap\{X_0=Y_0=0\}\). We claim that
\[
 V\cap\ker\bigl(H^4(X)\longrightarrow H^4(X\setminus D)\bigr)
 \simeq H^2(S)_{\rm prim}(-1).
\]

:::

*Proof.* Blow up the two vertices by \(\pi:\widetilde X\to X\), with exceptional divisors \(E_\pm\). Each strict transform \(j_\pm:T_\pm\hookrightarrow\widetilde X\) is a projective line bundle \(p_\pm:T_\pm\to S\). The two transforms meet transversely along the section \(S\). Each also meets its own exceptional divisor transversely along a second section. Write \(h,h_S\) for the hyperplane classes. The cone has multiplicity six at its vertex, so
\[
 [T_\pm]=\pi^*h-6\cdot [E_\pm].
\]
In particular its normal bundle has degree \(-5\) on each ruling.

Put \(A_\pm=(j_\pm)_*\circ p_\pm^*\). On two copies of \(H^2(S)\) the matrix of compositions is
\[
 \bigl((p_i)_*\circ j_i^*\circ A_j\bigr)_{i,j=\pm}
 =\begin{pmatrix}-5&1\\1&-5\end{pmatrix}\otimes\operatorname{id}.
\]
The diagonal entries follow by self-intersection and the other two by the common section. Thus the two maps together inject the direct sum into \(H^4(\widetilde X)\).

For \(\alpha\in H^2(S)_{\rm prim}\), restriction of \(A_\pm(\alpha)\) to \(E_\pm\simeq\mathbb P^3\) is the pushforward of \(\alpha\) along \(S\hookrightarrow\mathbb P^3\), zero by pairing with the hyperplane. Restriction to the other exceptional divisor is zero as well. By the blowup formula these classes therefore survive injectively under \(\pi_*\). They are primitive on \(X\), since \((p_\pm)_*j_\pm^*\pi^*(h^2)=h_S\) by the section cut out by a hyperplane through \(S\) avoiding the vertex.

This accounts for the entire supported primitive space by [@gysin-description]. Indeed \(p_\pm^*h_S=j_\pm^*(\pi^*h-[E_\pm])\) by projection from the vertex. The projective bundle formula thus leaves only the pullback of the hyperplane and the exceptional section besides the primitive classes. Their images on \(X\) are \(h^2\) and zero, respectively. The exceptional divisors also contribute zero on \(X\). Finally \(\tau\) exchanges the two primitive summands, so the invariant subspace projects isomorphically onto one copy. ∎

Adjunction gives \(p_g(S)=10\) and \(e(S)=108\), so the supported invariant primitive space has Hodge numbers \((10,85,10)\). The anti-invariant part of the supported space has the same Hodge numbers, since it too projects isomorphically onto one copy. Thus at Fermat even geometric coniveau one extends beyond the invariant part. For a visible class in the invariant middle piece take a plane \(\Pi\) given by \(X_i=\lambda_i\cdot Y_i\), with \(\lambda_0=\lambda\) and \(\lambda_i^6=-1\). The two planes \(\Pi,\tau\Pi\) lie in \(D\), which also supports \(h^2\) since \([D]=2\cdot h\). Thus
\[
 [\Pi]+[\tau\Pi]-\tfrac13\cdot h^2
\]
is primitive and supported on \(D\). It is nonzero since \(\tfrac13\cdot h^2\) pairs with \(\Pi\) to give \(1/3\), whereas the sum of the two plane classes is integral.

The same two hyperplanes cut out a divisor throughout the even family. On a general member both sections are smooth by Bertini, since the even sextics restrict to basepoint-free systems on the hyperplanes. Their union then supports no nonzero primitive class by [@singular-supports]. Thus the divisor deforms while its primitive Gysin image disappears.

## 5.3 Curve families and the parity of deformations

::: corollary dominant-curves Dominating families of curves

Let an algebraic family of smooth curves on even sextics have a smooth incidence chart dominating the full even-sextic coefficient space. At a point where the coefficient projection is submersive, suppose two actual motions of the curve in the fixed fourfold have

\[
\operatorname{Tr}_C\bigl(s\wedge t\wedge\delta_C(A|_C)\bigr)\ne0
\]

for an odd sextic \(A\). Then the invariant fourth cohomology of every smooth even sextic is divisor-supported.

:::

*Proof.* The normal pairing is the curve-family two-form of [@normal-pairing]. Close the family in the relative Hilbert scheme, choose a geometric generic component after finite base change if necessary, resolve, and take relative surface sections. Shrinking the base gives a smooth projective surface family with its universal curve correspondence. Nonvanishing of the pairing on a smooth chart is an open condition, so it holds generically on the dominating component. Average the correspondence under \(\tau\) and project away from the ambient hyperplane-square class. Since \(A\) represents an invariant \((3,1)\) class, the resulting primitive image is nonzero. By [@curve-family-support] its image is divisor-supported, with a hyperplane adjoined to account for the primitive projection. This gives condition 2 of [@one-certificate], hence the assertion. ∎

For the parameter surface \(T\) on the geometric generic member, strictness gives \(h^{2,0}(T)\ge208\). Indeed the projected image of the correspondence is a nonzero subvariation and thus equals \(V\) by [@generic-support]. A surface with fewer two-forms may still detect classes on a special fourfold.

The parity distinction explains why dominance and the nonzero pairing are compatible. The residue volume form is \(\tau\)-odd, so invariant \(H^{3,1}(X)\) has odd numerators. Allowed embedded deformations have even numerators. Submersivity of the curve incidence projection therefore gives

\[
\delta_C(B|_C)=0\qquad(B\in S_6^+),
\]

while permitting \(\delta_C(A|_C)\ne0\) for odd \(A\). Indeed, a lift of the deformation of \(X\) to the incidence gives an ambient normal section of \(C\) mapping to \(B|_C\). Its connecting class is zero.

::: lemma curve-restriction Restricting even and odd deformations to a curve

Put \(E_C^\pm=\operatorname{im}(S_6^\pm\to H^0(C,\mathcal O_C(6)))\). At a point where the coefficient projection is submersive, the odd-numerator pairing factors through

\[
E_C^-/(E_C^-\cap E_C^+).
\]

In particular, it vanishes for every odd target if \(E_C^-\subseteq E_C^+\). One geometric sufficient condition is

\[
C\cap\tau C=\varnothing,
\qquad
H^1\bigl(\mathbb P^5,\mathcal I_{C\cup\tau C}(6)\bigr)=0.
\]

:::

*Proof.* The pairing factors through the quotient because the connecting map kills every even restriction. For the sufficient condition, prescribe a section on the disjoint union by \(A|_C\) on \(C\) and its \(\tau\)-translate on \(\tau C\). The cohomology vanishing extends that invariant section to a sextic on \(\mathbb P^5\). Averaging the extension gives an even sextic with the same restriction to \(C\). Hence every odd restriction lies in \(E_C^+\). Thus a nonzero pairing in a dominating curve construction requires either intersection with the conjugate curve or failure of this degree-six interpolation condition. ∎

::: example injective-projection An injective block projection

Write the coordinate space as \(V_X\oplus V_Y\). If \(C\subset\mathbb P(W)\) and either projection \(W\to V_X\) or \(W\to V_Y\) is injective, every sextic on \(\mathbb P(W)\) extends to a pure-block sextic, which is even. Thus \(E_C^-\subseteq E_C^+\). The pairing vanishes at a submersive even-incidence point for every curve in such a linear subspace, independently of its degree and genus.

:::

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

::: corollary one-reflection The residual sector with one reflection

A divisor supporting one nonzero residual class at the geometric generic point of the one-reflection family supports all \(744\) residual directions. At least one of its components has \(h^{2,0}\ge126\) on a resolution. Under this hypothesis, \(H^4(X)^\tau\) is divisor-supported on every smooth member of the one-reflection family.

:::

*Proof.* Apply [@multiplication-lemma] to the three blocks and repeat the argument of [@generic-support] and [@component-projection] for the residual sector. Adjoin the Fano support for the \(r\)-invariants from [@reflection-theorem]. This gives support for \(H^4(X)^\tau\) at the geometric generic point, so [@invariant-specialization] gives the last assertion. ∎

A parameter surface whose correspondence serves this residual variation must likewise carry at least 126 independent holomorphic two-forms.

The coefficient dimension of this family is 158, by counting even-\(Y\), even-\(Y_{2}\) sextics. The preserving subgroup \(GL_{3}(X)\times GL_{2}(Y_{0},Y_{1})\times G_{m}(Y_{2})\) has dimension fourteen. Four monomials tangent to the Fermat orbit and outside the coefficient space, \(Y_{2}^{5}\cdot Y_{0},Y_{2}^{5}\cdot Y_{1},Y_{1}^{5}\cdot Y_{2},Y_{0}^{5}\cdot Y_{2}\), attain the upper bound \(158+18-14=162\). Its projective normal-form, saturated and quotient dimensions are therefore \((157,161,144)\).

::: remark one-reflection-subfamilies Scope of the constructions with one reflection

[@two-reflection-support] imposes an additional \(X\) reflection. On a projective locus of dimension \(74\), [@common-quadratic] reaches all \(744\) residual directions by a moving determinant without imposing that reflection. Neither of these families nor the \(127\)-dimensional quadratic-net family of [@quadratic-net] dominates the \(161\)-dimensional one-reflection locus.

:::

## 5.4 Strict growth and sectors

For other symmetry groups one can test the Higgs maps at a single member. The following criterion applies to weighted threefolds as well as fourfolds.

### Strict growth

::: definition strict-growth-definition

Let \(\mathcal M\) be a collection of linear maps from an \(m\)-dimensional space \(A\) to an \(n\)-dimensional space \(B\), with \(m,n>0\). For \(U\subseteq A\) put \(\mathcal M U=\sum_{M\in\mathcal M} M(U)\). Say that the maps **grow strictly** if \(\mathcal M A=B\) and
\[
\frac{\dim\mathcal M U}{n}>\frac{\dim U}{m}
\qquad (0\ne U\subsetneq A).
\]

:::

The normalization allows unequal dimensions. In the applications, the maps from the upper piece to the lower piece have equal-dimensional source and target. For fourfolds these are composites of two Higgs maps.

::: lemma strict-growth-lemma The graph criterion for strict growth

Suppose that in ordered bases each map sends each basis element to zero or to a nonzero multiple of a basis element, in strictly increasing order on the surviving indices. Join two indices if they occur as an input and its output. Strict growth is equivalent to every output having a neighbor and
\[
\frac{|N(S)|}{n}>\frac{|S|}{m}
\]
for every nonempty proper subset \(S\) of the input indices. This graph condition is invariant under reversing the two sides.

:::

*Proof.* Test on coordinate subspaces for necessity. Conversely, take the leading indices of vectors in \(U\), using the last nonzero coordinate. Row reduction gives exactly \(\dim U\) such indices. Each neighbor of a leading index occurs as a leading index in \(\mathcal M U\), by monotonicity. This proves sufficiency. For reversal, every input has a neighbor as well. If a nonempty proper set \(T\) of outputs misses some inputs, apply the strict inequality to the complement of \(N(T)\), whose neighbors avoid \(T\). This gives \(|N(T)|/m>|T|/n\). ∎

In the equal-dimensional applications below, write \(I,J\) for the ordered monomial bases. Multiplication is strictly increasing on surviving indices, so [@strict-growth-lemma] reduces strict growth to \(|N(S)|>|S|\) for every nonempty proper input subset, with every output reached.

One matching verifies the hypothesis. Suppose the graph has a perfect matching \(\mu:I\to J\), and draw an arrow \(i\to i'\) on \(I\) whenever \(i\) is joined to \(\mu(i')\). If this directed graph is strongly connected, the hypothesis holds. Indeed \(\mu(S)\) consists of \(|S|\) neighbors of \(S\), and if \(S\) had no other neighbor, no arrow would leave \(S\). When \(I=J\) and the relation is symmetric, a closed path of odd length through every vertex exactly once is such a certificate. Take \(\mu\) to be its successor map. The arrows then include the two-step translation along the path, which is transitive because the length is odd.

**Sectors at the Fermat member.** Let \(P\) be \(\mathbb P^5\) or \(\mathbb P(1,1,1,1,2)\), with coordinates \(z_i\) of weights \(w_i\), and let \(F_0=\sum_iz_i^{6/w_i}\). Call a monomial *reduced* if no exponent exceeds four and the exponent of a variable of weight two is at most one. The reduced monomials are a basis of the Jacobian ring of \(F_0\), and in the lexicographic order of exponents multiplication by a monomial is strictly increasing.

Let \(G\) be a finite group of diagonal matrices fixing \(F_0\), let \(\mathcal B_G\) be the family of smooth \(G\)-invariant sextics, and let \(\chi:G\to\{\pm1\}\) be a character. Write \(V_\chi\) for the part of the primitive middle cohomology of the members on which \(G\) acts through \(\chi\). It is a rational sub-variation over \(\mathcal B_G\). Let \(\delta\) be the character of the product of the coordinates. As in [@residue-character], the volume contributes the factor \(\delta\), also in weighted coordinates. Hence a nonzero monomial residue lies in \(V_\chi\) exactly when the monomial has character \(\chi\delta^{-1}\). Let \(\mathcal U_k\) be the set of reduced monomials of weighted degree \(k\) with this character, and let \(\mathcal T\) be the set of reduced \(G\)-invariant monomials of degree six.

At \(F_0\) the Hodge pieces of \(V_\chi\) have the bases \(\mathcal U_0,\mathcal U_6,\mathcal U_{12},\ldots\), in order of decreasing first Hodge index. The two extreme pieces are nonzero only when \(\chi=\delta\): one is spanned by the constant monomial, the other by the socle monomial, whose character is \(\delta^{-2}\), and \(\chi\) is its own inverse. For a threefold, \(\chi\ne\delta\) gives \(H^{3,0}[\chi]=0\). Applying [@threefold-fibrations] still requires geometric support. The remaining pieces have types \((2,1),(1,2)\) for a threefold and \((3,1),(2,2),(1,3)\) for a fourfold. Call the first of them the upper piece and the last the lower piece. Their bases are \(\mathcal U_6\) and, respectively, \(\mathcal U_{12}\) or \(\mathcal U_{18}\), and division into the socle monomial is a bijection between the two. The Higgs maps of \(\mathcal B_G\) at \(F_0\) are spanned by the multiplications by the monomials of \(\mathcal T\), up to nonzero scalars, a product that is not reduced being zero.

::: theorem sector-alternative Sector alternative

Suppose \(\chi\ne\delta\). Join an upper monomial to every lower monomial obtained by multiplying it by one element of \(\mathcal T\) for a threefold or two for a fourfold. For a fourfold suppose also that every middle monomial is a product \(u\cdot t\) with \(u\in\mathcal U_6\) and \(t\in\mathcal T\). If the graph satisfies the strict-growth condition, the only graded endomorphisms commuting with the Higgs maps at \(F_0\) are scalars. After any smooth connected dominant base change of \(\mathcal B_G\) every flat Hodge endomorphism of \(V_\chi\) is scalar and every real subvariation is zero or the whole sector.

:::

*Proof.* The zero sector is immediate. Otherwise subtract an eigenvalue on the upper piece from a commuting endomorphism. If the resulting upper map is nonzero, its kernel and image are both nonzero proper subspaces. The upper-to-lower products carry them into the kernel and the image of the lower map, respectively. By strict growth both dimensions would increase, contrary to rank-nullity since the end pieces have equal dimension. Hence the upper map vanishes. Generation gives vanishing on the remaining pieces.

Strict growth persists on a Zariski-open neighborhood of \(F_0\). Indeed failure in rank \(r\), for \(0<r<n=|\mathcal U_6|\), means that all products send some \(r\)-plane into an \(r\)-plane. This is a closed incidence in the product of two relative Grassmannians of the graded Jacobian bundles, proper over the base. Failure to span a piece is also closed. At a submersive point over this open set the scalar argument applies. Alternatively, a real subvariation has equal upper and lower ranks by Hodge symmetry, hence both are zero or both are full by strict growth. In the fourfold case generation of the middle and its dual, injectivity into the collection of lower pieces under all Higgs maps, give the same alternative there. ∎

The following sectors satisfy the hypotheses. Here \(\tau\) is the global involution, \(r\) the reflection of \(Y_2\), \(s_i\) the paired sign of \((X_i,Y_i)\), and \(\omega\) a primitive cube root of unity.

| Ambient space | Generators of \(G\) | \(\chi\) on the generators | Hodge numbers of \(V_\chi\) | \(\lvert\mathcal T\rvert\) |
| --- | --- | --- | --- | ---: |
| \(\mathbb P(1,1,1,1,2)\) | \(\sigma=(1,1,-1,-1;1)\) | \(-1\) | \((48,48)\) | 55 |
| \(\mathbb P(1,1,1,1,2)\) | \(g=(\omega^2,\omega^2,\omega,1;1)\) | \(1\) | \((33,33)\) | 35 |
| \(\mathbb P^5\) | \(\tau\) | \(1\) | \((208,866,208)\) | 218 |
| \(\mathbb P^5\) | \(\tau,\ r\) | \(1,\ -1\) | \((126,492,126)\) | 144 |
| \(\mathbb P^5\) | \(\tau,\ s_0,\ s_1,\ s_2\) | \(1,\ 1,\ 1,\ 1\) | \((58,230,58)\) | 68 |
| \(\mathbb P^5\) | \(\tau,\ s_2\) | \(1,\ -1\) | \((100,424,100)\) | 118 |
| \(\mathbb P^5\) | \(\tau,\ s_2\) | \(1,\ 1\) | \((108,442,108)\) | 118 |

::: remark sector-table Applications of the sector calculation

The first two rows give the sectors in [@weighted-threefold] and [@order-three-weighted]. For the second, [@sector-alternative] gives the conclusion of [@weight-three-higgs]. The third and fourth recover the sectors of [@generic-support] and [@one-reflection]. The fifth is the part of the \(Y\)-even cohomology left by [@paired-signs]. The last two rows together make up \(H^4(X)_{\rm prim}^\tau\) for an even sextic that is also even in the pair \((X_2,Y_2)\).

:::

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

For every fourfold row, a divisor supporting one nonzero class in the complexification of \(V_\chi\) at the geometric generic point supports the whole sector by the intersection argument of [@generic-support].

::: remark rational-realization A rational analogue

The [rational realization argument](06-rational-propagation.md#regular-frames-and-rational-primitives) uses a differential module in place of the variation.

:::

### Varying the diagonal coefficients

::: proposition diagonal-coefficients One additional coefficient direction

Let \(D\) be a fixed \(G\)-invariant sextic of the appropriate weights. Consider the smooth members of
\[
 \sum_i a_i\cdot z_i^{6/w_i}+c\cdot D(z).
\]
Suppose that at Fermat the multiplications by the reduced monomials occurring in \(D\) have only scalar commuting graded endomorphisms on the sector. Then every flat Hodge endomorphism on a smooth connected dominant base change is scalar. In particular it suffices for \(D\) to contain every element of \(\mathcal T\) in a row of the table.

:::

*Proof.* A local analytic section at a submersive point gives a flat Hodge endomorphism on an open ball in the coefficient family. Continue along a path in its smooth locus to a neighborhood of \(a_i=1,\ c=0\). Preservation of the Hodge filtration continues by the holomorphic identity theorem, and likewise for the conjugate filtration.

Along \(c=0\), choose roots locally and put \(z_i=a_i^{-w_i/6}\cdot x_i\). This identifies the family with the constant Fermat family, so the endomorphism is constant. The \(c\)-directions become \(D((a_i^{-w_i/6}\cdot x_i)_i)\). Their span contains each monomial of \(D\), since distinct monomials give distinct characters of the scaling torus. The constant endomorphism thus commutes with every indicated multiplication, proving scalarity. ∎

::: corollary pure-block-directions Two blocks of three

In the full even sector it suffices to have the \(38\) reduced pure-block sextics and **one** reduced mixed even monomial.

:::

*Proof.* Let \(u,v\) be distinct reduced odd sextics. Choose \(i\) with \(u_i>v_i\). In the block containing \(i\) take a pure sextic \(t\) with \(t_i=4-v_i\) and all \(t_j\le4-v_j\). There is room since that block of \(v\) has degree at most five. Then \(t\cdot u=0\) and \(t\cdot v\ne0\). Surviving products under \(t\) are distinct. Preservation of all these kernels forces the upper endomorphism to be diagonal.

Within a fixed bidegree the monomials are connected by moving one factor within a block. Two such neighbors have a common reduced multiple obtained from each by a pure sextic in that block. Indeed their maximum in the block has degree \(d+1\) and can be filled to \(d+6\le11\) under the three caps of four. Their diagonal entries therefore agree. Write the mixed monomial in bidegree \((2,4)\), interchanging blocks if necessary. For each \(d=1,3\) it has a surviving product with some upper monomial of bidegree \((d,6-d)\), since the remaining capacities are ten and eight. The same product is obtainable from an upper monomial of first degree \(d+2\) by a pure sextic in the second block. This identifies the scalars for \(1,3,5\). Pure sextics alone generate the next two pieces from their predecessors, since one block of every such monomial has degree at least seven. ∎

## 5.5 Coefficient variation and pole order

Over the field of rational functions in the even sextic coefficients, differentiation raises pole order. This gives a direct propagation argument for certificates.

::: proposition pole-propagation Raising the pole order over the coefficient field

Let \(F\) be the universal even sextic over its coefficient field of characteristic zero. If every odd sextic monomial admits a certificate at \(q=1\), then for every \(q\ge1\) every odd numerator of degree \(6\cdot q\) admits a certificate.

:::

*Proof.* For each even sextic monomial \(C\), take the coefficient derivation with \(\dot F=C\). For \(A\) independent of the coefficients, [@coefficient-differentiation] takes a certificate for \((q,A)\) to one for \((q+1,A\cdot C)\) without introducing new denominator factors.

Every odd monomial of degree \(6\cdot q\) is a product of an odd sextic and \(q-1\) even sextics. To prove this, let its total \(Y\)-degree be \(s\), and choose \(b\in \{1,3,5\}\) congruent to \(s\) modulo six. Select \(b\) factors from the \(Y\) block and \(6-b\) from the \(X\) block for the odd sextic. There are enough since both remaining totals are nonnegative multiples of six. Group the remaining \(Y\) factors into all-\(Y\) sextics and the remaining \(X\) factors into all-\(X\) sextics. Iterating the raising identity and taking linear combinations proves the assertion. ∎

::: remark coefficient-field-extension Algebraic coefficient extensions

The derivation extends uniquely to every finite separable extension of the coefficient field. One can therefore raise the pole order there and use the normalized trace of [@coefficient-descent] to return to the original field. This argument requires a coefficient family, but no analytic choice of primitives.

:::
