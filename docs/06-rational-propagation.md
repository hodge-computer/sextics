# 6. Rational propagation and moving presentations

[Previous: variation of support](05-variation.md) · [Contents](README.md) · [Next: Hodge loci](07-hodge-loci.md)

A rational primitive for one nonzero combination of residue symbols can determine the whole space of rational relations when coefficient differentiation connects those symbols. This chapter develops two parts of that argument: propagation through a differential module, and construction of a nonzero relation from a moving presentation of the equation. Trace forms of matrix factorizations supply regular differentials on the parameter space; their nonvanishing separates the resulting numerator from parameter derivatives.

The two steps can be read independently. [§6.1](#61-two-prime-propagation-of-rational-relations) starts from a relation and propagates it. [§6.2](#62-regular-trace-forms-and-tangent-motions) and [§6.3](#63-moving-presentations-over-higher-dimensional-bases) show how to find one. The final Pfaffian criterion identifies a geometric correspondence behind a moving trace form.

## 6.1 Two-prime propagation of rational relations

### Regular frames and rational primitives

Let \(K=k(t_e:e\in E)\) be a coefficient field with constants \(k\) of characteristic zero and \(H_t=H_0+\sum_{e\in E}t_e\cdot z^e\). Choose a finite-dimensional space \(V\) with connection, given in a basis of pole symbols with the differentiation rule following [@pole-symbols]. Suppose that rational realization of these symbols intertwines the connections. Put
\[
W_{\mathrm{rat}}=\ker\left(V\xrightarrow{\rho_{\alpha,s}}
K(z)/\operatorname{im}\mathcal D_{H_t,\alpha}\right).
\]
This kernel is the space of linear combinations admitting rational primitives. It is stable under all coefficient derivatives. Consequently, if \(V\) is simple as a differential module, one nonzero vector in \(W_{\mathrm{rat}}\) suffices. The nonvanishing must be checked in \(V\), before rational realization. For a geometric frame the corresponding map is restriction of projective cohomology to the generic point, with kernel \(N^1_{\text{a}}\). For a formal frame the argument only requires the displayed map.

Two different graph conditions arise. [Strict growth](05-variation.md#strict-growth) is useful in the Hodge-theoretic arguments, where one compares dimensions. With opposite prime shifts one can instead follow individual leading coordinates, even when the pole levels have different sizes.

### Unequal pole levels

Consider a graph with \(m\) inputs and \(n\) outputs satisfying the hypotheses of [@strict-growth-lemma]. Suppose every output has \(d\) designated inputs among its neighbors, partitioning the inputs. Draw an arrow from each output to every output whose group it meets. If this directed graph is strongly connected, every proper nonempty set \(T\) of outputs has more than \(d\cdot|T|\) neighbors. Indeed, an arrow leaves \(T\), giving a neighbor outside its designated groups. By [@strict-growth-lemma] this proves strict growth, including for unequal dimensions.

::: example cubic-cover-graph Two levels of a cubic cover

For the cubic cover \(u^3+H(x_0,x_1,y_0,y_1)=0\), let \(H\) vary through sextics even in the pair \(y_0,y_1\). In the four variables of \(H\) take the exponents in \(\{0,\ldots,4\}^4\) of odd total \(y\)-degree. For the inputs require total degree six and for the outputs degree twelve. Join \(a\) to \(b\) if \(a\le b\) coordinatewise, so their difference represents a coefficient direction of \(H\). The input bidegrees are \((1,5),(3,3),(5,1)\), of sizes \(8,16,8\). The outputs have bidegrees \((5,7),(7,5)\), of size eight each.

Assign two inputs to each output. For an output of bidegree \((5,7)\), write it as \((i,5-i,3+j,4-j)\), where \(1\le i\le4\) and \(j=0,1\).

- From bidegree \((1,5)\) take \((a,1-a,b,5-b)\), where \(i=1+2\cdot a+c\), \(a,c\in\{0,1\}\) and \(b=1+2\cdot j+c\).
- From bidegree \((3,3)\) take \((i-1,4-i,b,3-b)\), choosing \(b\in\{2\cdot j,2\cdot j+1\}\) so that \(i-1+b\) is even.

For \((7,5)\) exchange the blocks and choose odd parity in the second rule. These assignments use each input exactly once and respect the coordinatewise bounds. Within either output bidegree the second rule gives arrows to both choices of \(j\) at the same or adjacent \(i\). Each output also dominates inputs of bidegree \((3,3)\) of both parities, giving arrows across the two bidegrees. This proves strong connectivity.

:::

### Two-prime \(p\)-curvature simplicity

For monomial directions a pivot argument works with **any number of pole levels**. There is a version for rational primitives in which even linear independence of the symbols in a cohomology group is unnecessary.

Let \(H\) be a polynomial family in independent parameters \(t\), over a characteristic-zero field \(k\), of weighted degree \(D\) with variable weights \(w_i\) dividing \(D\). Impose also a grading by a finite abelian group, with \(H\) of character zero. At the origin suppose
\[
 H_0=\sum_i c_i\cdot z_i^{d_i},\qquad d_i=D/w_i\ge2,\qquad c_i\ne0.
\]
Fix a character \(\chi\), retaining the constant symbol at index zero for the trivial character. Use the frame of symbols \(\langle z^a,j\rangle\) with
\[
 0\le a_i\le d_i-2,\qquad \sum_i w_i\cdot a_i=D\cdot j,\qquad \operatorname{char}(z^a)=\chi .
\]
Take any collection of constant parameter directions with derivatives of \(H\) at the origin nonzero multiples of monomials \(z^e\). Join \(a\) to \(a+e\) whenever both belong to the frame.

::: theorem two-prime-propagation Connected translation criterion

If this graph is connected, one nonzero vector of rational relations over \(k(t)\) implies that every symbol in the sector has zero rational realization. More precisely, use the realization map \(\rho_{\alpha,s}\) following [@pole-symbols] with \(\alpha-s\) outside the nonpositive integers. A relation means that a linear combination of the realizations is a twisted divergence over \(k(t)(z)\). Nonvanishing refers to the coefficient vector. When the symbols are a free frame with the indicated reduction and connection rules, every differential submodule is zero or the whole module.

:::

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
 (d_i\cdot c_i)^{-r_i}\cdot \prod_{j=0}^{r_i-1}(b_i+1+d_i\cdot j).
\]
Indeed the pole index left after these reductions is \(\sum b_i/d_i\), positive if a forbidden residue remains. Reading the factors backwards, a zero occurs, including the forbidden residue, exactly when
\[
 d_i\mid a_i+1+p\cdot h\quad\text{for some }0\le h\le e_i .
\]
In fact the factors are \(a_i+1+p\cdot e_i-d_i\cdot j\) for \(1\le j\le r_i\). A multiple of \(p\) among them corresponds to \(d_i\cdot j=a_i+1+p\cdot h\), using \(a_i+1<p\), and \(j=r_i+1\) accounts for the forbidden residue. Hence primes \(p\equiv1\bmod D\) give precisely the translations \(a\mapsto a+e\) staying in the box, and primes \(p\equiv-1\bmod D\) give precisely \(a\mapsto a-e\). Each class has arbitrarily large primes.

**Pivots.** Order the exponents lexicographically. If \(a\) is the first nonzero coordinate of \(v\) and \(b=a+e\) is missing as such a pivot, row reduction gives an annihilator \(l\) whose last nonzero coordinate is \(b\). At a sufficiently large prime of the first class exactly one term survives in the pairing, from \(a\) to \(b\), since every later input goes to a later output or to zero. This is impossible. The other prime class gives the converse. Thus all vertices are pivots. Lifting a basis gives a matrix of relations invertible at the origin and hence over the function field. Reduction supplies the other symbols. The argument applies verbatim to vectors in a differential submodule of a free frame whenever reduction computes the connection there. ∎

::: remark mixed-translations Mixed directions

More generally, fix one lexicographic order. For each nonzero polynomial in the tangent image at the diagonal point use its least monomial \(z^e\) for forward arrows \(a\to a+e\) and its greatest monomial \(z^{e'}\) for reverse arrows \(a+e'\to a\). Strong connectivity suffices. Frobenius separates the terms in the \(p\)-th power. In either prime class every other translation has strictly greater displacement in the fixed order, so the same pivot pairing isolates one entry. For monomial directions both arrows are available. In the two-level case strict growth implies connectivity.

:::

### Propagation from a fixed monomial

Suppose \(H=H_0+\sum_{e\in I}t_e\cdot z^e\) in the diagonal setting above. An exact fraction with a fixed monomial numerator gives a direct test in characteristic zero. Write \(a\) for its frame exponent at index \(j\), so \(z^a/H^{j+1}\) is a rational divergence over \(k(t)\).

::: proposition fixed-monomial Propagation by coefficient derivatives

Suppose every frame exponent \(b\) of the same character satisfies
\[
 b-a\in\langle e:e\in I\rangle\quad\text{in}\quad
 \prod_i\mathbb Z/d_i\mathbb Z.
\]
Then every fraction in this frame is a rational divergence over \(k(t)\).

:::

*Proof.* The group is finite, so one can write \(a+e_1+\cdots+e_n=b+(d_i\cdot m_i)_i\) with \(e_l\in I\) and \(m_i\ge0\). Differentiate the primitive in these coefficient directions. Its divergence is
\[
 (-1)^n\cdot \frac{(j+n)!}{j!}\cdot\frac{z^{a+e_1+\cdots+e_n}}{H^{j+n+1}}.
\]
Use the reduction matrices above, regular at the diagonal. There each extra \(d_i\) in coordinate \(i\) is removed by integration by parts. At pole index \(r\), an exponent \(u\ge d_i\) contributes the factor \((u-d_i+1)/(r\cdot d_i\cdot c_i)\) and lowers the index by one. The surviving fraction is therefore a nonzero scalar times \(z^b/H_0^{j+n+1-\sum_i m_i}\). The intermediate derivatives need not themselves be reduced.

Choosing one product for each \(b\) gives a matrix of reduced relations specializing to an invertible diagonal matrix. Only the reduction coefficients are evaluated at the diagonal. The primitives may have parameter poles there. Inverting over \(k(t)\) proves the assertion. ∎

::: example three-deck-frame The character-two frame of a degree-twelve pencil

Give \(X,Y,Z,U,V\) weights \((2,2,2,3,3)\) and characters \((0,0,2,1,-1)\) modulo four. Take \(H_0=X^6+Y^6+Z^6+U^4+V^4\) and vary the coefficients of all \(33\) monomials of bidegree \((12,0)\) independently. If \(X^3\cdot Z^3/H^2\) is a rational divergence, then at most three coefficient derivatives suffice to generate relations for the entire character-two frame by [@fixed-monomial].

Indeed, take a reduced monomial of character two \(N=X^i\cdot Y^j\cdot Z^k\cdot U^a\cdot V^b\) of weight \(12\cdot q\). Here \(i,j,k\le4,\ a,b\le2\), and the top corner has character zero, so \(q=1,2\). Set \(\epsilon_X=\mathbf1_{i<3}\), \(\epsilon_Z=\mathbf1_{k<3}\). The least nonnegative exponents of the required multiplier give
\[
 Q=X^{i-3+6\cdot \epsilon_X}\cdot Y^j\cdot Z^{k-3+6\cdot \epsilon_Z}\cdot U^a\cdot V^b,
 \qquad n=q-1+\epsilon_X+\epsilon_Z\le3.
\]
This monomial has bidegree \((12\cdot n,0)\). For the pair \(UV\) take a dividing core cubic even in \(Z\), and for \(U^2,V^2\) one odd in \(Z\). If the exponent of \(Z\) in \(Q\) is \(c\), use \(\min(c,2)\) and \(\min(c,3)\) copies of \(Z\), respectively, filling the cubic with \(X,Y\). The only other factors in \(U,V\) are \(1\) and \(U^2V^2\), the latter already an equation monomial. The remaining core splits into sextics by keeping the \(Z\)'s in pairs. Thus \(Q\) is a product of \(n\) coefficient monomials. [Counting the exponents](../scripts/verify-three-deck.py) with \(2\cdot k+a-b\equiv2\bmod4\) gives \(24\) targets at each index, with \(1,15,30,2\) targets in orders \(0,1,2,3\) overall.

:::

::: remark three-deck-source The initial relation

The pencil in [@three-deck-frame] occurs in the proof of [@three-decks]. In the sum over slopes in the proof of [@three-slope-divergence], take \(f(d)=1/d\) and \(A=X^3\cdot z/4\) with \(z=Z^2\). The logarithmic sum alone supplies the required rational primitive for \(X^3\cdot Z^3/H^2\).

:::

### Specialization and algebraic homogenization

To specialize a generic rational primitive at \(t_*\), take a line \(t=t_*+s\cdot\delta\) on which its cleared denominator is not identically zero. Such a direction exists over every infinite field. The resulting \(H(t_*+s\cdot\delta)\) can be nonlinear in \(s\). If \(H(t_*)\ne0\) and the source is regular at the target, [@singular-specialization] gives a twisted primitive there. The primitive may have poles in \(s\) before specialization.

When \(H_{\mathrm{target}}\) and \(A\) are homogeneous, substituting \(z\mapsto u\cdot z\) and extracting the required homogeneous Taylor coefficient via a polynomial derivative recursion yields a homogeneous rational core primitive of the exact degree required by the [cyclic suspension of Chapter 4, §4.10](04-explicit-constructions.md#suspending-a-weighted-core-primitive). On a separated sextic \(F=H_{\mathrm{target}}(x)+B(v_0,v_1)\), pure monicity in the binary coordinates proves coprimality of the suspended denominator with \(F\) directly, producing an ambient fourfold certificate with no smoothness assumption on \(H_{\mathrm{target}}\) in the specialization step.

### Detecting a nonzero relation

There are two ways to produce the nonzero vector. In the geometric case, a supported correspondence can be evaluated before restriction to the generic point. Suppose the projected class on \(C\times T\), for a curve \(C\), is a nonzero tensor in \(H^1(C)\otimes V\), and vanishes on \(C\times(T\setminus D)\). By Künneth its contraction with every functional on \(H^1(C)\) lies in the kernel of restriction. Some contraction is nonzero. This proves precisely the nonvanishing needed for simplicity, with no need to invert a correspondence.

The algebraic construction uses a differential on a parameter variety to detect a nonzero coordinate in the polynomial frame. A separate homotopy expresses its realization as a rational divergence.

## 6.2 Regular trace forms and tangent motions

### Moving matrix factorizations

In a family of presentations of a fixed polynomial, differentiating the presentation gives a differential form on the parameter space. Its regularity explains how a determinant at a single generic point can detect a cohomology class.

Let \(K\) be a field of characteristic zero, \(H\in K[z_1,\ldots,z_N]\) and \(v_1,\ldots,v_r\) polynomial \(K\)-derivations. Choose an ideal \(I\) containing all \(v_iH\), with radical \((z_1,\ldots,z_N)\), and put \(R=K[z]/I\). The number of derivations can differ from the number of variables. Let \(B\) be a smooth integral projective variety over \(K\) with function field \(L\). The \(v_i\) fix \(L\), and parameter differentials \(d_B\) fix the \(z_i\).

::: definition trace-form Trace form of a moving matrix factorization

For a matrix \(D\) over \(L[z]\) with \(D^2=H\cdot\operatorname{id}\) and \(b\ge1\), let \(\theta_D\in R\otimes_K\Omega^b_{L/K}\) have value
\[
 \operatorname{Alt}_{\delta_1,\ldots,\delta_b}
 \operatorname{Tr}\bigl((v_1D)\cdots(v_rD)\cdot(\delta_1D)\cdots(\delta_bD)\bigr)\bmod I
\]
on parameter derivations, using the signed average over the \(b!\) permutations. For \(r+b\) odd use the ordinary trace. For \(r+b\) even take a graded space, \(D\) odd and \(\operatorname{Tr}\) the supertrace, the trace on the even part minus that on the odd part.

:::

In block form \(D=\left(\begin{smallmatrix}0&Q\\P&0\end{smallmatrix}\right)\) the square relation says \(Q\cdot P=P\cdot Q=H\cdot\operatorname{id}\). For ordinary partial derivatives the graded formula is related to the trace formula for matrix factorizations of [Polishchuk–Vaintrob](https://arxiv.org/abs/1002.2116).

::: theorem regular-trace Regularity of the trace form

The trace form belongs to \(R\otimes_K H^0(B,\Omega^b_{B/K})\), even if the entries of \(D\) have poles on \(B\). In particular the span over \(K\) of its scalar components has dimension at most \(h^0(B,\Omega^b_{B/K})\).

:::

*Proof.* Before alternation each differentiated matrix \(A\) in the product satisfies \(D\cdot A+A\cdot D=0\bmod I\), by differentiation of the square. Under a change of basis, graded when appropriate, the differentiated factors after conjugating back change by commutators \([U,D]\) with \(U\) even in the graded case. These new factors also anticommute with \(D\) modulo \(I\). Replace them one at a time. After cyclic permutation each error has trace, up to sign, of \([U,D]\cdot A_1\cdots A_{r+b-1}\). Moving \(D\) across the other factors contributes \((-1)^{r+b-1}\), canceled by the cyclic trace sign in the graded case. Hence every error vanishes. The trace is additive on block triangular matrices, so it is additive in exact sequences of such modules split over the underlying ring.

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

::: corollary nonexact-trace Non-exactness on a parameter curve

Suppose \(b=\dim B=1\) and \(0\ne\delta\in\operatorname{Der}_K L\). No nonzero scalar component of \(\theta_D(\delta)\) lies in \(\delta L\).

:::

*Proof.* Equality to \(\delta g\) would identify the corresponding regular differential with \(dg\), since evaluation on \(\delta\) is injective. In characteristic zero a pole of \(g\) would give a pole of \(dg\), and a regular function on a projective integral curve is algebraic over \(K\). Thus \(dg=0\). ∎

In particular, if \(\theta_D\ne0\) there is a \(K\)-linear functional \(m:L\to K\) killing \(\delta L\) with \((1\otimes m)\theta_D(\delta)\ne0\). Choose a nonzero component and separate its class in \(L/\delta L\) by a linear functional. Equivalently, the regular differential survives in [field cohomology](03-fibrations.md#33-moving-points-on-a-curve). A rational parameter curve cannot supply a nonzero trace form.

### Detecting the trace by a tangent motion

For a quadratic presentation \(H=q(Y_0,\ldots,Y_r)\), consider the determinant of its spatial derivatives and a tangent motion. Let \(S\) be the polynomial ring over \(L\), let \(\lambda=dq|_Y:S^{r+1}\to S\), and use contraction by \(\lambda\) as Koszul differential. The vectors \(u_i=v_iY\) satisfy \(\lambda(u_i)=v_iH\), whereas a tangent motion \(z=\delta Y\) at fixed \(H\) satisfies \(\lambda(z)=0\).

::: lemma motion-determinant Determinant criterion for a tangent motion

If \(v_1H,\ldots,v_rH\) is a regular sequence, then
\[
\det(u_1,\ldots,u_r,z)\equiv0\bmod(v_1H,\ldots,v_rH)
\quad\Longleftrightarrow\quad
z\in\operatorname{im}\left(\iota_\lambda:\bigwedge^2 S^{r+1}\to S^{r+1}\right).
\]
In coordinates the right side says \(z=C\cdot \lambda^{\mathsf T}\) for a skew matrix \(C\).

:::

*Proof.* Modulo the first \(i-1\) elements, wedge on the left by \(u_i\) and reduce modulo the next element. This operation takes cycles to cycles and boundaries to boundaries since
\[
\iota_\lambda(u_i\wedge w)=(v_iH)\cdot w-u_i\wedge\iota_\lambda w .
\]
It is injective on homology. In the long exact sequence for multiplication by the nonzerodivisor \(v_iH\) the connecting map takes this new class back to \([w]\), by the same identity. After \(r\) steps the result is in top exterior degree, with no incoming boundaries. Its coefficient is the determinant up to sign. ∎

::: remark several-motions Several motions

With \(r+b\) entries and \(b\) vertical motions \(z_j\), start instead with the cycle \(z_1\wedge\cdots\wedge z_b\). The same injections show that the full determinant survives precisely when the product \([z_1]\cdots[z_b]\) in degree \(b\) of Koszul homology is nonzero. Testing the individual motions in degree one alone would miss this condition.

:::

::: corollary motion-rank Rank of the motion

Under the regular sequence hypothesis, suppose that \((v_1H,\ldots,v_rH)\) has radical the ideal of the origin and that the determinant agrees with the trace in this quotient for every parameter derivation. For a smooth projective parameter variety \(B\) the dimension over \(L\) of the space of its infinitesimal motions modulo Koszul boundaries is at most \(h^0(B,\Omega^1_{B/K})\).

:::

*Proof.* The equivalence in [@motion-determinant] identifies that dimension with the rank of \(\delta\mapsto\theta_D(\delta)\), and by [@regular-trace] the scalar components of \(\theta_D\) are regular one-forms. Thus a variety with no regular one-forms can supply only Koszul motions in this situation. ∎

## 6.3 Moving presentations over higher-dimensional bases

A presentation by \(k\) pairs has \(2\cdot k\) rows. With \(n\) spatial variables it takes \(r=2\cdot k-n\) independent parameter motions to fill a determinant. For \(r=1\) the detecting differential is a one-form on a curve. For \(r=2\) it is a two-form on a surface, and the projection must kill **both** parameter derivatives.

### The moving presentation criterion

Let \(H\in K[z_1,\ldots,z_n]\) have gradient ideal \(I\) with radical the origin, in characteristic zero. Suppose
\[
 H=\sum_{i=1}^k P_i\cdot Q_i,\qquad
 Y=(P_1,Q_1,\ldots,P_k,Q_k)^{\mathsf T}
\]
over a finitely generated field \(L/K\) of transcendence degree \(r=2\cdot k-n>0\). Choose separating coordinates \(t_1,\ldots,t_r\) on \(L/K\) and let \(\delta_j\) be their dual derivations. With columns indexed by \(\mathcal D=(\partial_1,\ldots,\partial_n,\delta_1,\ldots,\delta_r)\), put
\[
 J=\det(\mathcal D_1Y,\ldots,\mathcal D_{2\cdot k}Y).
\]

::: theorem moving-presentation

Suppose \(J\notin I\cdot L[z]\) and the common zeros of \(P_1,\ldots,P_{k-1}\) over \(L\) have codimension greater than \(r\), allowing the empty set. Then there is a \(K\)-linear functional \(\mu:L\to K\) such that \(G=\mu(J)\notin I\), applying \(\mu\) coefficientwise, and a rational field \(T\) over \(K(z)\) satisfying
\[
 \operatorname{div}T=G,\qquad T(H)=0.
\]
One may permute the pairs and exchange their entries. One can test a specified character component of \(J\) and project \(G\) to it if a finite group preserves \(H\) and its character projector is defined over \(K\). Choose the separating functional on that component and transport the field by the same linear changes of variables. In particular, \(\operatorname{div}(T/H^m)=G/H^m\) for every integer \(m\).

:::

*Proof.* **Separation.** On the exterior algebra on \(k\) generators let \(D\) be the sum of the \(P_i\) times exterior multiplication and the \(Q_i\) times contraction. Then \(D^2=H\cdot\mathrm{id}\). The supertrace of the \(2\cdot k\) differentiated factors is \(\pm J\). Indeed a word missing either operator for some index has zero supertrace, by cancellation between the two occupations of that index or by vanishing diagonal. To contribute, each operator must occur once. Interchanging two adjacent operators changes the sign, since their anticommutator is scalar and a shorter word has zero supertrace. In paired order the product projects to a single basis line.

On a smooth projective model of \(L/K\), available by resolution in characteristic zero, [@regular-trace] therefore makes
\[
 (J\bmod I)\cdot dt_1\wedge\cdots\wedge dt_r
\]
a regular top form with values in \(K[z]/I\). Choose a nonzero scalar component. It cannot become exact in the function field. Indeed one may descend the model, the form and a putative primitive to a finitely generated field over \(\mathbb Q\), embed in \(\mathbb C\) and choose a component where the form is nonzero. Its class has type \((r,0)\), whereas the kernel of [restriction to the generic point](01-support-and-certificates.md#11-divisor-support-and-the-generic-image) is supported on divisors, hence has both Hodge indices positive by the [Gysin description](02-geometric-support.md#21-divisor-support-and-its-source). Exactness of a rational top form in the \(t_j\) coordinates means exactly that its coefficient belongs to \(\sum_j\delta_j L\). A linear functional on the quotient separating our component gives \(\mu\).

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

::: remark moving-presentation-applications Propagating the resulting relation

The [double-octic pencils](11-weighted-threefolds.md#scalar-square-matrix-factorizations-and-mod-8-two-prime-propagation) and the [common quadratic form](11-weighted-threefolds.md#1114-two-moving-parameters-and-a-common-quadratic-form) illustrate how moving presentations supply a relation for [@two-prime-propagation].

:::

### Testing one point

Suppose the presentations are parametrized by an affine space mapping to the parameters of \(H\). At a point where the differential is onto, take transverse directions mapping to a basis and \(r\) directions in its kernel. Restrict to their affine span. The output parameters together with the last \(r\) input coordinates have invertible Jacobian, so are algebraically independent. The resulting input field has transcendence degree \(r\) over the output field. The vertical derivations commute and specialize to the chosen motions by inversion of this Jacobian. This works also with redundant coefficient slots as long as the output parameters themselves are independent.

For a weighted homogeneous family at a nonzero diagonal sample, [the reduced monomial basis](#two-prime-p-curvature-simplicity) tests survival in the gradient quotient without specializing a hypothetical ideal membership with unknown denominators. A nonzero reduced coefficient of the determinant suffices. Both the differential and the coefficient can be tested at a single prime where the diagonal partials have nonzero leading coefficients. In particular the diagonal sample used for detection can differ from the diagonal point used for propagation.

### A Cartier test in several parameters

There is also an elementary arithmetic way to separate a determinant from **all** rational parameter derivatives. Let the \(n\) spatial variables be \(X\), the \(r\) vertical coordinates be \(t\), and \(n+r=2\cdot k\). Work with \(k\) pairs of forms of complementary degrees adding to \(d\) in each pair. Suppose raw affine coordinates \(s\) over \(\mathbb Q\) map polynomially to coordinates \((b,t)\), where \(b\) are independent base parameters. Assume the map is integral at an odd prime \(p\), with Jacobian invertible at \(s=0\) modulo \(p\). The presentation entries are integral and regular there, and the equation is polynomial in \(b\) over \(\mathbb Z_{(p)}\). Write \(L=\mathbb Q(s)\), \(K=\mathbb Q(b)\), \(\delta_j=\partial_{t_j}\) over \(K\), and \(\mathcal J\) for the full determinant in the spatial and vertical directions.

::: proposition cartier-separation Separation from parameter derivatives

Suppose \(p\equiv1\bmod d\), \(p\ge k\), and at the marked point modulo \(p\) the equation is \(\sum_i c_i\cdot X_i^d\) with every \(c_i\ne0\). For \(0\le m_i\le d-2\), \(|m|=k\cdot d-n\), let \(\rho\) be a \(K\)-linear functional in this degree, integral and regular at the marked base point modulo \(p\), annihilating the gradient ideal and specializing to extraction of \(X^m\). If the marked coefficient of \(\mathcal J\) is nonzero modulo \(p\), then
\[
\beta=\rho(\mathcal J)\notin\sum_j\delta_j L .
\]

:::

*Proof.* Translate \(t\) by independent increments with \(b\) fixed. The inverse Jacobian solves for the translated raw coordinates recursively in the increments over both
\[
R=\mathbb Z_{(p)}[s]_{(p,s)},\qquad R'=\mathbb Z_{(p)}[s]_{(p)} .
\]
Indeed the linear equation at each positive degree has the same Jacobian, and a unit denominator remains invertible as a series. Thus every divided Taylor operator preserves both rings. Evaluate the translation on \(R\) at the marked point modulo \(p\), writing \(t\) again for the increments. This gives series over \(\mathbb F_p\) on which the \(\delta_j\) become ordinary partials. The equation stays diagonal and \(\beta\) becomes \(\alpha=[X^m]\mathcal J\).

In this series calculation put \(A=m+\mathbf1\), \(h=(p-1)/d\), \(G_i=c_i\cdot X_i^d\), \(E_j=P_j\cdot Q_j\), and \(f=\sum_iG_i=\sum_j E_j\). Let \(T\) be the product of the \((p-1)\)-st partial derivatives in all \(2\cdot k\) directions and \(T_t\) the vertical product. Then
\[
I(P)=[X^{p\cdot m}]T(P)=(-1)^n\cdot T_t[X^{p\cdot A-\mathbf1}]P .
\]
It kills divergences and all multiples of \(G_i^{h\cdot A_i+1}\), in particular of \(G_i^{p-1}\). Moreover,
\[
 T\left(\mathcal J\cdot\prod_j E_j^{p-1}\right)=\mathcal J^p .
\]
Indeed, writing \(z=(X,t)\), modulo exact forms the row \(y^{p-1}\,dy\) equals \(\sum_i(\partial_i y)^p\cdot z_i^{p-1}\,dz_i\). The left side is additive modulo exact forms by differentiating the integral polynomial \(((u+v)^p-u^p-v^p)/p\), and the product rule gives the formula on monomials. The computation extends degree by degree to series. Wedge the \(2\cdot k\) closed rows, so exact errors give divergences. The \(2\cdot k\) factors of \((p-1)!=-1\) cancel.

Form \(C(Z)=((\sum_i Z_i)^p-\sum_i Z_i^p)/p\) over the integers before reduction, and set \(W=C(G)-C(E)\). Multiply the cofactor row of \(P_j\) by \(P_j\) to obtain a vector field \(\Delta_j\). The cofactor identity and differentiation of \(C\) give
\[
\begin{aligned}
\operatorname{div}\Delta_j&=\mathcal J,\qquad
\Delta_j E_i=\delta_{ij}\cdot\mathcal J\cdot E_i,\\
\Delta_j W&=\mathcal J\cdot E_j^p-\sum_i G_i^{p-1}\cdot\Delta_j G_i .
\end{aligned}
\]
Applying \(I\) to the divergence of \(W^a\cdot E^v\cdot\Delta_j\) shows that \(I(\mathcal J\cdot W^a\cdot E^v)=0\) whenever \(v_j+1\ne0\bmod p\). Induct on \(a\), since the correction decreases \(a\) by one and increases \(v_j\) by \(p\).

Now evaluate \(I(\mathcal J\cdot C(G)^{k-1}\cdot f^{p-k})\) in two ways. The degree in the \(G_i\) is \(k\cdot (p-1)=|h\cdot A|\), so truncation leaves only \(G^{h\cdot A}\). Replacing \(C(G)\) by \(C(E)+W\), any term using \(W\) has total \(E\)-degree below \(k\cdot (p-1)\), hence some \(v_j<p-1\). Only \(\prod_j E_j^{p-1}\) survives. The two coefficients for the corresponding exponent vectors \(v\) are
\[
\frac{(k\cdot (p-1))!}{p^{k-1}\cdot\prod_i v_i!} .
\]
Indeed the discarded pure \(p\)-th powers overshoot a coordinate, and the factorial in the numerator has valuation \(k-1\). Both coefficients are units. Since \(d\cdot h\cdot A+m=p\cdot A-\mathbf1\), the comparison yields \(T_t\alpha=\lambda\cdot\alpha^p\) for a nonzero constant \(\lambda\).

Thus the coefficient with every exponent \(p^j-1\) in \(\alpha\) is nonzero for all \(j\ge0\), by induction from the constant term. If \(\beta=\sum_i\delta_i g_i\), choose \(j\) with \(p^{j-1}\cdot g_i\in R'\) for all \(i\). The divided Taylor coefficient with every index \(p^j-1\) then belongs to \(pR'\), since the differentiated direction supplies a factor \(p^j\). It belongs to \(R\) as well, and \(R\cap pR'=pR\). This contradicts the nonzero coefficient. The larger ring allows arbitrary poles of the putative primitives at the marked point. ∎

For weights \(w_i\) and complementary weighted degrees summing to \(D\), take \(d_i=D/w_i\), \(0\le m_i\le d_i-2\) and \(\sum_i w_i\cdot(m_i+1)=k\cdot D\). At \(p\equiv1\pmod D\) use \(G_i=c_i\cdot X_i^{d_i}\) and \(h_i=(p-1)/d_i\). The truncation selects exponents \(h_i\cdot A_i\), still summing to \(k\cdot (p-1)\). All other steps are unchanged.

### A Pfaffian family of curves

The trace of a moving matrix factorization can also detect a specific family of curves. Let \(X=(F=0)\subset\mathbb P^5\) be a smooth complex sextic. Over the function field of a smooth projective surface \(\bar B\) suppose that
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

::: theorem pfaffian-curves A correspondence from Pfaffian curves

Suppose \(U\) survives modulo the gradient ideal of \(F\) and \(Z\) has codimension at least three in \(X\times B\). Then the closure of some codimension-three component of \(Z\) gives a correspondence from \(\bar B\) to \(X\) with nonzero map
\[
 H^{2,0}(\bar B)\longrightarrow H^{3,1}(X).
\]
One can test after applying a rational character projector for a finite group of linear symmetries of \(F\), including the volume character in the action on residues. The conclusion then holds after the same projection on the correspondence.

More precisely, let \(W\subset H^4(X)\) be the sum of the images of \(H^2(\bar B)\) under the closures of all codimension-three components, with the chosen projection. Then \(W^{1,3}\) contains every value of the projected \(U\bmod J_F\) in the Griffiths identification, and all its derivatives in local coordinates on \(B\).

:::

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
where \(\epsilon_1\) is the first grading involution. Then \(D^2=F\cdot\mathrm{id}\) and \(\operatorname{str}((dD)^8)=112\cdot\Theta\). The two differentiated summands commute by the grading and exterior signs. Only two factors from the second summand contribute, giving \(\binom82\) choices and a factor of two from each supertrace. [@regular-trace] applies to each ordering of the spatial factors interleaved with the two alternating parameter derivatives. Its cyclicity proof works in any order, and a free summand still has zero parameter derivative. A nonzero regular two-form survives on \(B\), since the kernel of restriction in degree two is spanned by boundary divisor classes of type \((1,1)\).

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
 6\cdot \beta-\frac{dF}{F}\wedge\iota_E\beta .
\]
In a local trivialization its residue is \(-\iota_E\beta\). This is a closed horizontal form of weight zero on the whole affine bundle over \(Y\). Thus on \((X\times B)\setminus Z\) the original residue is the restriction of a class in \(H^6(Y)\).

Since \(Z\) has ambient codimension at least four, this class extends to \(\mathbb P^5\times B\). Subtract its restriction to \(X\times B\), which has zero primitive component in degree four on \(X\). What remains comes from \(H^6_Z(X\times B)\), spanned by the codimension-three component classes by duality with top Borel–Moore homology. Close the components in \(X\times\bar B\). By Poincaré duality on \(\bar B\), their projected degree-\((4,2)\) Künneth tensors lie in \(W\otimes H^2(\bar B)\). Projecting the first factor further to type \((1,3)\) leaves type \((2,0)\) in the second. Restriction is injective on this second factor, so the regular two-form already lies in
\[
 W^{1,3}\otimes H^0(\bar B,\Omega_{\bar B}^2).
\]
Its local coefficients and their derivatives therefore take values in the fixed space \(W^{1,3}\). Complex conjugation gives the asserted map. ∎

::: remark pfaffian-block Choice of block

If the leading hyperplane is free to vary, the codimension hypothesis is automatic after a general constant determinant-one change of basis and shrinking \(B\). Indeed \(q\) is nonzero over the generic point by the trace test. On \(X\cap V(q)\) the matrix has rank at most four. The locus of rank at most two is finite, since there \(dF=Q\cdot dq\) in the spatial directions, and a positive-dimensional projective locus would meet \(Q=0\). At rank four, restriction to a hyperplane has rank at most two exactly when the hyperplane contains the two-dimensional kernel. This puts two conditions on the hyperplane, giving at most a curve on the threefold for a general choice. The trace is unchanged by the congruence.

For an application, see the [divisor swept out by Pfaffian curves in §13.4](13-hodge-families.md#the-divisor-swept-out-by-pfaffian-curves).

:::
