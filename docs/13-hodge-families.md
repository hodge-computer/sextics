# 13. Families constructed from Hodge loci

[Previous: quadratic nets](12-quadratic-nets.md) · [Contents](README.md) · [Next: coefficient families](14-coefficient-families.md)

The [Hodge-locus methods](07-hodge-loci.md) turn moving algebraic classes into divisor-supported cohomology. We apply them to weighted sextic threefolds with an order-three symmetry, to the resulting fourfold pencils, and directly to a paired-exchange family of sextic fourfolds. The last section treats Weierstrass pencils, including singular-pencil specialization.

We use the [notation for weighted sections and characters](07-hodge-loci.md#71-invariant-sections-and-the-dimension-count): \(S\) is the weighted polynomial ring, \(R(F)=S/J(F)\) its Jacobian quotient, \(\delta\) the product of the coordinate characters, and a superscript \([\chi]\) denotes the \(\chi\)-isotypic part. The section degree is \(e\), and \(\operatorname{NL}_\lambda\) is the infinitesimal obstruction for a divisor class \(\lambda\) to remain algebraic.

## 13.1 Order-three weighted sextics

::: theorem order-three-weighted Order-three invariants on a weighted sextic

Let \(\omega\) be a primitive cube root of unity and let

\[
g=(\omega^2,\omega^2,\omega,1;1)
\]

act on \(\mathbb P(1,1,1,1,2)\) with coordinates \((x_0,x_1,x_2,x_3;w)\).

Let \(T\subset\mathbb P(1,1,1,1,2)\) be a quasismooth sextic with \(g\)-invariant equation. Then

\[
H^3(T,\mathbb Q)^g\subset N^1_{\text{a}}H^3(T,\mathbb Q).
\]

More precisely, the projector of \(H^*(T,\mathbb Q)\) onto \(H^3(T,\mathbb Q)^g\), zero in the other degrees and on the other eigenspaces, is cohomologous to a rational algebraic cycle supported on \(Z\times Z\) for some divisor \(Z\subset T\).

:::

As in [the proof of the weighted threefold theorem](11-weighted-threefolds.md#111-the-weighted-threefold-theorem), \(T\) avoids the weighted vertex and is a smooth Calabi–Yau threefold with \(h^{2,1}=103\). Here \(\delta=\omega^5=\omega^2\). The Jacobian ring gives the Hodge numbers of the three eigenspaces:

| Eigenvalue of \(g\) | \((h^{3,0},h^{2,1},h^{1,2},h^{0,3})\) |
| --- | --- |
| \(1\) | \((0,33,33,0)\) |
| \(\omega\) | \((0,35,35,1)\) |
| \(\omega^2\) | \((1,35,35,0)\) |

We construct a family of curves for the first row by varying cubic sections.

**The count.** Take cubic sections, \(e=3\). There are nine invariant cubic monomials and seven of character \(\omega=\delta^{-1}\), so

\[
n-c=9-1-7=1 .
\]

A surjective \(\operatorname{NL}_\lambda\) leaves a one-parameter family of sections of each threefold.

**A seed.** Let \(F_0=x_0^6+x_1^6+x_2^6+x_3^6+w^3\) be the Fermat member, let \(b\) be an invariant cubic, and put \(F_b=F_0+b^2\). Choose \(r^3=2\) and \(i^2=-1\), and set

\[
\begin{aligned}
f_1&=x_0^2-r\cdot x_1x_3,&g_1&=x_0^4+r\cdot x_0^2x_1x_3+r^2\cdot x_1^2x_3^2,\\
f_2&=w+x_2^2,&g_2&=w^2-w\cdot x_2^2+x_2^4,\\
h&=b-i\cdot(x_1^3+x_3^3),&k&=b+i\cdot(x_1^3+x_3^3).
\end{aligned}
\]

Then \(F_b=f_1\cdot g_1+f_2\cdot g_2+h\cdot k\). On the del Pezzo fourfold \(F_0+t^2=0\) in \(\mathbb P(1,1,1,1,2,3)\), the equations \(f_1=f_2=t-i\cdot(x_1^3+x_3^3)=0\) define a surface of Aoki–Shioda type, as in [Braun–Fortin–Lopez Garcia–Villaflor Loyola, §2.2](https://arxiv.org/abs/2401.00470), and \(T_b\) is its section \(t=b\). Put

\[
D=V(F_b,h),\qquad C=V(f_1,f_2,h),\qquad E=C+gC+g^2C .
\]

The polynomials \(f_1\) and \(f_2\) are not eigenvectors of \(g\), while \(h\) is invariant. Thus \(D\) and the divisor \(E\) are invariant, and \(C\) is not.

For general \(b\) the threefold \(T_b\), the surface \(D\) and the curve \(C\) are smooth, and the three translates of \(C\) are disjoint. Indeed \(T_0\) is the Fermat member. The surface \(D\) is the section \(h=0\) of \(\{x_0^6+x_2^6+w^3=2x_1^3x_3^3\}\), whose only singular points are the two points where \(x_1\) or \(x_3\) is the only nonzero coordinate. The invariant cubics have no common zero on that threefold, so a general \(h\) avoids the two points and cuts a smooth surface. After elimination of \(w\), the curve \(C\) is the intersection of a quadric cone and a cubic in \(\mathbb P^3\), and it is smooth for the same reason. Two translates can meet only at the same two points.

**Finite results.** For the pairings of [§7.2](07-hodge-loci.md#72-two-trace-formulas) work modulo \(109\) with \(r=57\), \(i=33\) and

\[
b=5x_0^3+10x_0^2x_1+25x_0x_1^2+20x_0x_2x_3+30x_1^3+25x_1x_2x_3-25x_2^3-20x_3^3+10x_3w .
\]

For each weight from zero through ten, form the matrix whose rows are the monomial multiples of \(f_1,f_2,g_1,g_2,h\) in the monomial basis of that weight. Subtracting the ranks from the column counts gives the Hilbert function of \(\mathcal A\),
\[
 (1,4,9,15,19,19,15,9,4,1,0).
\]
Higher weights vanish since \(w=-x_2^2\). In weight nine the right kernel gives the trace \(\tau\), normalized by \(\tau(x_0^3x_1^6)=1\). Order the cubic monomials \(L,\sigma\) in the table lexicographically by their exponent tuples in \(x_0,x_1,x_2,x_3,w\). In the matrix with rows indexed by \(\sigma\) and the extra row last, the first eight columns have determinant \(76\) modulo \(109\).

| Calculation | Result |
| --- | --- |
| Length and socle degree of \(\mathcal A\) | \(96\) and \(9\) |
| Rank of \(\tau(k\cdot L\cdot\sigma)\), for the nine \(L\in S_3^g\) and the seven \(\sigma\in S_3^{[\omega]}\) | \(7\) |
| Rank after adjoining the row \(L\mapsto\tau(x_2x_3^3w\cdot L)\) | \(8\) |
| Matrices \(P\) with \(P^{\mathsf T}\cdot H_m=H_m\cdot P\) for the \(35\) invariant monomials \(m\) at \(F_0\) | the scalars |

The first three lines are computed at a prime of \(\mathbb Q(r,i)\) above \(109\). Length \(96\) there is the length in characteristic zero, so \(\mathcal A\) and \(\tau\) reduce well, and a rank modulo the prime is a lower bound for the rank in characteristic zero. Rank eight says that \(\operatorname{NL}_E\) is surjective and that \(\tau(x_2x_3^3w\cdot L)\ne0\) for some \(L\) in its kernel. Both are open conditions on \(b\), so they hold together with the smoothness conditions for general \(b\).

For the last line, the Jacobian ring of \(F_0\) is \(\mathbb C[x,w]/(x_0^5,\ldots,x_3^5,w^2)\) with its monomial basis: 33 monomials of degree six and character \(\omega\), and 35 invariant ones. For an invariant monomial \(m\), the form \(H_m(a,b)\) is one if \(a\cdot b\cdot m=x_0^4x_1^4x_2^4x_3^4w\) and zero otherwise. Each entry of \(P^{\mathsf T}\cdot H_m=H_m\cdot P\) therefore identifies two entries of \(P\) or annihilates one. Over the 35 monomials these relations leave a single free class of entries, the diagonal.

For the seed, the sequence

\[
0\longrightarrow\mathcal O_D(4)\longrightarrow\mathcal O_D(E+4\cdot H)\longrightarrow\bigoplus_{j}\mathcal O_{g^jC}(2)\longrightarrow0
\]

shows that \(m=4\) suffices in the integration lemma: the higher cohomology of \(\mathcal O_D(E+4\cdot H)\) vanishes, it has \(69\) sections, and its curves have degree \(54\) and arithmetic genus \(208\).

*Proof of [@order-three-weighted].* The seed and the finite results verify the hypotheses of [@hodge-moving-class] for the family of all smooth invariant sextics, with \(\lambda=[E]\), the orbit-sum formulas of [§7.2](07-hodge-loci.md#72-two-trace-formulas) and \(A=x_2x_3^3w\). The criterion gives a nonempty Zariski-open set \(\mathcal U\) of invariant sextics and, for \(T\in\mathcal U\), a smooth projective curve \(\Lambda\), possibly disconnected, and a correspondence \(\Gamma\) with \(\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^g\). Put \(\pi_g=(1+g+g^2)/3\). To apply [§2.6](02-geometric-support.md#projectors-from-curve-correspondences) we must remove the action of \(\pi_g\) on even cohomology.

Weighted weak Lefschetz gives \(H^{2k}(T)=\mathbb QH^k\) and \(H^1(T)=0\), and \(\int_T H^3=3\). The projector onto \(H^3(T)^g\) is the class of the relative algebraic cycle

\[
\pi_g-\sum_{k=0}^3\pi_{2k},\qquad
\pi_{2k}=\tfrac13\cdot\mathrm{pr}_1^*H^{3-k}\cdot\mathrm{pr}_2^*H^k,
\]

over the connected family of all smooth invariant sextics. It is self-adjoint, and all of \(H^3(T)\) is primitive. The curve correspondence therefore gives a representative supported on the square of a divisor on each member of \(\mathcal U\). [@projector-specialization] extends the conclusion to every member. ∎

### The weight-one proof

There is another proof of [@order-three-weighted]. The first three finite results verify the first hypothesis of [@weight-one-moving-class] in the coherent reading of the two trace formulas. The second row of the table of [§5.4](05-variation.md#54-strict-growth-and-sectors) gives strict growth at \(F_0\), in place of the fourth finite result. The criterion then supplies \(\mathcal U\), \(\Lambda\) and \(\Gamma\). After \(\Gamma\) is replaced by \(\pi_g\circ\Gamma\circ\pi_1^\Lambda\), the operator \(\Gamma\circ{}^t\Gamma\) is \(\Theta\circ{}^t\Theta\) on \(H^3(T)^g\), and it is invertible there by the third property of the [weight-one alternative](07-hodge-loci.md#the-weight-one-alternative). No polarization of \(H^3(T)\) enters. The remaining steps are algebraic. The Hodge numbers of the eigenspaces come from the residue theorems of [§7.1](07-hodge-loci.md#71-invariant-sections-and-the-dimension-count), and the even cohomology of \(T\) from weak Lefschetz, which has an algebraic proof. The specialization lemma uses relative Hilbert schemes and the horizontality of the classes of flat families of cycles.

### A construction through a Fano fourfold

The moving curves can also be obtained from Hodge classes on a fourfold containing \(T\), as in [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). We sketch how this construction recovers the curves used in [@order-three-weighted].

*The extension.* Give \(t\) weight three and trivial character. For an invariant cubic \(a\), the sextic \(\widetilde F=F+t\cdot a+t^2\) defines a fourfold \(Y\subset\mathbb P(1,1,1,1,2,3)\) with \(T=Y\cap\{t=0\}\). It is the double cover of \(\mathbb P(1,1,1,1,2)\) branched along \(a^2=4\cdot F\). Neither singular point of the ambient space lies on \(Y\), so a quasismooth \(Y\) is a smooth del Pezzo fourfold of degree one. Its rational Hodge classes of degree four are algebraic by [@degree-four], and \(H^3(Y)=0\). With \(R=R(\widetilde F)\), residues give \(H^{4-p,p}(Y)_{\mathrm{prim}}\simeq R_{6p-3}\), and the invariant classes have numerators of character \(\omega\). The invariant Hodge numbers are \((h^{3,1},h^{2,2}_{\mathrm{prim}},h^{1,3})=(7,52,7)\).

*Hodge loci.* The fourfolds through \(T\) are deformed by \(\widetilde F+\varepsilon\cdot t\cdot K\), with \(K\) an invariant cubic in \((x,w,t)\). A class whose \((2,2)\)-part is represented by \(Q\in R_9^{[\omega]}\) stays of type \((2,2)\) to first order when \(K\) lies in the kernel of

\[
\mu_Q:K\longmapsto[t\cdot K\cdot Q]\in R_{15}^{[\omega]} .
\]

Modulo the Jacobian ideal the source has dimension nine and the target seven. When \(\mu_Q\) is surjective, the Hodge locus of a rational Hodge class is therefore smooth of dimension two. Relative Hilbert schemes have countably many components, so by Baire's theorem the algebraic representatives of the class form algebraic families over a dense open subset of that locus. They restrict to a moving family of one-cycles on \(T\).

*The derivative.* If \(t\cdot K\cdot Q=\sum_zc_z\cdot\partial_z\widetilde F\), the derivative of the Abel–Jacobi images of the restricted cycles is a nonzero multiple of

\[
\beta_Q(K)=\bigl[c_t|_{t=0}\bigr]\in R(F)_{12}^{[\omega]}\simeq H^{1,2}(T)^g .
\]

This is the weighted form of [Voisin, §§2.12–2.15](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). The Abel–Jacobi image is read from the extension \(0\to H^3(T)\to H^4(Y,T)\to H^4(Y)\): it is the difference of a lift of the class to \(F^2H^4(Y,T)\) and a rational lift. The threefold does not move, so the rational lift is flat, and the derivative is the class in \(H^3(T)/F^2H^3(T)\) of the derivative of the first lift. The Hodge filtration is the filtration by order of pole. Take the lift given by the pair \((Q\cdot\Omega/\widetilde F^3,0)\) of rational forms on the ambient space and on \(\{t=0\}\). Griffiths's reduction with the vector field \(\sum_zc_z\cdot\partial_z\) lowers the pole order of the term \(t\cdot K\cdot Q\cdot\Omega/\widetilde F^4\) of its derivative. The exact term restricts to \(\{t=0\}\) as the form of numerator \(c_t|_{t=0}\) and pole order three, since \(t\) and \(dt\) vanish there. The class does not depend on the choice of the \(c_z\), because the partial derivatives form a regular sequence, and it vanishes on the rescaling direction \(K=\partial_t\widetilde F\).

*Density.* For surjective \(\mu_Q\), Green's density criterion, as in [Voisin, §2.17](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), makes the rational Hodge classes dense among the real classes of type \((2,2)\) on the nearby fourfolds through \(T\). The inclusion of \(\beta_Q(\ker\mu_Q)\) in the divisor-supported part of \(H^{1,2}(T)^g\) is a Zariski-closed condition on \(Q\) in the bundle of the spaces \(R_9^{[\omega]}\), over the pairs \((a,Q)\) with \(\mu_Q\) surjective. It therefore extends from rational Hodge classes to every such pair. Surjectivity of \(\mu_Q\) and \(\beta_Q\ne0\) are open conditions on \((F,a,Q)\). One such triple therefore gives a nonzero divisor-supported part of \(H^3(T)^g\) on a nonempty open set of threefolds, and the Higgs lemma applies to it as in the moving-class criterion.

*Two witnesses.* In both examples work modulo \(109\) in the \(1247\) monomials of weight fifteen and character \(\omega\). Form the columns of all monomial multiples of the partial derivatives of \(\widetilde F\) in this space, then append the ten columns \(t\cdot K\cdot Q\) for the invariant cubic monomials \(K\). Row reduction on the first block gives \(1240\) pivots. The seven remaining rows of the second block represent \(\mu_Q\). For each kernel vector, back substitution gives the \(c_z\), hence \(\beta_Q(K)\) by restriction and reduction. For the socle pairing below, take a nonzero functional annihilating the Jacobian relations of \(F_b\) in weight eighteen and character \(\omega^2\).

At the Fermat member, take

\[
a=5\cdot\bigl(x_0^3+x_1^3+x_2^3+x_3^3+x_0x_2x_3+x_1x_2x_3+x_3w\bigr),\qquad Q=x_2w^4 .
\]

Modulo five the fourfold is \(F_0+t^2=0\), so it is smooth. The map \(\mu_Q\) has rank seven, and \(\beta_Q(\ker\mu_Q)\) has dimension two and a nonzero coefficient on each of the 33 standard monomials of \(R(F_0)_{12}^{[\omega]}\). These three statements persist in characteristic zero. The diagonal automorphisms \(\mu_6^4\times\mu_3\) of the Fermat sextic preserve the divisor-supported part and act on those monomials through pairwise distinct characters, so the divisor-supported part of \(H^{1,2}(T)^g\) is everything at the Fermat member. Moreover the translates of \(\beta_Q(\ker\mu_Q)\) are the spaces \(\beta_{Q'}(\ker\mu_{Q'})\) of the translated pairs \((a',Q')\). That finitely many such spaces span is an open condition on \(F\), so the same holds for general \(F\). This argument needs no Higgs lemma.

For the seed of this section, write \(F_b+2\cdot b\cdot t+t^2=(t+h)\cdot(t+k)+f_1\cdot g_1+f_2\cdot g_2\), and let \(Q\) be the part of character \(\omega\) of the Jacobian determinant of \((f_1,g_1,f_2,g_2,t+h,t+k)\). As in [Villaflor Loyola, Theorem 1](https://arxiv.org/abs/1812.03964), it represents the invariant part of the class of the surface \(f_1=f_2=t+h=0\). The substitution \(t\mapsto t-b\) carries this fourfold and this surface to the fourfold \(F_0+t^2=0\) and the surface of the seed. Modulo \(109\), \(\mu_Q\) has rank seven, and its kernel is spanned by \(\partial_t\widetilde F\), by \(h-k\), and by one further direction. On \(h-k\) the class \(\beta_Q\) vanishes: the move \((h,k)\mapsto(ch,k/c)\) changes the fourfold and keeps the curve. On the further direction, the pairing of \(\beta_Q\) with \(A\in R(F_b)_6^{[\omega]}\) through the socle of \(R(F_b)\) is proportional to \(A\mapsto\tau(A\cdot L)\), for \(L\) in the kernel of \(\operatorname{NL}_E\). At that prime the two routes compute the same Abel–Jacobi derivative on this seed.

::: remark fano-count Comparison with cubic sections

The count \(9-7\) is the fourfold counterpart of the count of [§7.1](07-hodge-loci.md#71-invariant-sections-and-the-dimension-count), and it also vanishes when the symmetry fixes the holomorphic three-form. This construction uses the Hodge conjecture on the fourfold and a density argument. The proof by moving cubic sections uses neither.

:::

## 13.2 Sextic fourfolds with a paired sign and an order-three symmetry

::: corollary invariant-order-three The invariant sector on fourfolds

Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic with coordinates \((x_0,x_1,x_2,x_3,u,v)\). Suppose \(F\) is invariant under

\[
\beta:(u,v)\mapsto(-u,-v),
\qquad
\gamma=\operatorname{diag}(\omega^2,\omega^2,\omega,1,1,1).
\]

Then

\[
H^4(X,\mathbb Q)^{\langle\beta,\gamma\rangle}\subset N^1_{\text{a}}H^4(X,\mathbb Q).
\]

The determinant of \(\gamma\) is \(\omega^2\), so \(H^{4,0}(X)\) is not invariant. The invariant sextics form an 85-coefficient linear system.

:::

*Proof.* Take \(\lambda=v/u\). On the weighted quotient \(T_\lambda\), the action of \(\gamma\) is the action \(g\) of §13.1. [@order-three-weighted] gives \(H^3_\eta(T_\lambda)^g=0\). Apply [@paired-sign-pencil] with \(e=(1+\gamma+\gamma^2)/3\). ∎

In the coordinates of this book, take \((u,v)=(X_2,Y_2)\) and \((x_0,x_1,x_2,x_3)=(X_0,X_1,Y_0,Y_1)\). Then \(\beta\) is the paired sign \(s_2\) and

\[
\gamma=\operatorname{diag}(\omega^2,\omega^2,1,\omega,1,1)
\quad\text{on}\quad(X_0,X_1,X_2,Y_0,Y_1,Y_2).
\]

Of the 85 invariant monomials, 45 are \(Y\)-even. A \(Y\)-odd numerator \(A\) is served when its residue is invariant, that is, when \(A\) is even in \((X_2,Y_2)\) and \(\gamma^*A=\omega A\). [@generic-residue] then gives a certificate for \(1\le q\le4\). The reduction in [@all-pole-orders] extends this to larger pole orders once its auxiliary field is averaged over \(\langle\beta,\gamma\rangle\), which keeps the reduced target in the invariant sector.

::: example three-cyclic-links Three cyclic links

Let \(\rho\) carry the coordinate plane of \((X_i,Y_i)\) to the next one cyclically, and take \(\omega=e^{2\pi i/3}\). The conjugates \(\gamma_i=\rho^i\gamma\rho^{-i}\) and the paired signs \(s_i\) generate, with \(\tau\), a diagonal group of projective order 72. Let \(P=\langle s_0,s_1,s_2\rangle\) and put \(h=\operatorname{diag}(\zeta^2,\zeta,1,\zeta^3,\zeta^2,\zeta)\), where \(\zeta=e^{2\pi i/6}\). Direct comparison of the diagonal entries gives, projectively,
\[
\gamma_{i+1}\gamma_i^{-1}=h^2,\qquad h^3=s_1\tau.
\]
Thus the group contains \(h\). Its invariant sextics are

\[
F=\sum_i\bigl(a_i\cdot X_i^6+b_i\cdot Y_i^6\bigr)
+\sum_ic_i\cdot X_i^3X_{i+1}Y_iY_{i+1}
+\sum_ie_i\cdot X_i^2Y_{i-1}^2Y_i^2,
\]

with indices modulo three. On a character nontrivial on \(h^2\), the three values on the \(\gamma_i\) run through the three cube roots of unity. Hence precisely one \(\gamma_{i+1}\) acts trivially. If the character is trivial on \(P\), [@invariant-order-three] applies to this \(\gamma_{i+1}\) and the sign \(s_i\) of the pair it fixes pointwise.

For a smooth member the primitive \(\tau\)-invariants split as follows.

| Characters | Hodge numbers | Support |
| --- | --- | --- |
| Nontrivial on the paired signs | \((150,636,150)\) | [@paired-signs] |
| Trivial on the paired signs and on \(h^2\) | \((22,74,22)\) | [@cyclic-link-support] |
| Trivial on \(P\), nontrivial on \(h^2\) | \((36,156,36)\) | [@invariant-order-three] for \((s_i,\gamma_{i+1})\) |

:::

The first two rows leave \((36,156,36)\) out of \((208,866,208)\). To see the individual multiplicities in the last row, count Fermat monomials with exponents \(0\le e_j\le4\) of sum \(6q\), odd total \(Y\)-degree and all three pair degrees even. The residue weights of \(\gamma_i\) modulo three are
\[
2\cdot(e_i+e_{(i+1)\bmod 3})+e_{i+3}+5,
\]
where \(5\) is the weight of the volume form. Each permutation of \((0,1,2)\) occurs \(6,26,6\) times for \(q=1,2,3\), respectively. Thus the last row consists of six characters of type \((6,26,6)\), two for each cyclic conjugate. These multiplicities are constant on the smooth locus by equivariant deformation.

::: remark cyclic-link-support Completing the support

For the second row of [@three-cyclic-links], triviality on \(P\), \(h^2\) and \(\tau\) implies triviality on \(h\), since \(h^3=s_1\tau\). The surface quotient in [@paired-sign-sector] therefore supplies exactly the missing support. Taking the union of the three supports and a hyperplane section gives a divisor supporting all of \(H^4(X,\mathbb Q)^\tau\).

:::

For example, in [@three-cyclic-links] the member with \(a_i=b_i=1\), \(c_i=\tfrac12\), \(e_i=0\) is smooth. Indeed, at a nonzero point where the gradient vanishes, let \(M>0\) be the largest modulus of a coordinate. If \(X_i\) attains it, then

\[
6X_i^5=-\tfrac12\cdot\bigl(3X_i^2X_{i+1}Y_iY_{i+1}+X_{i-1}^3Y_{i-1}Y_i\bigr)
\]

has modulus \(6\cdot M^5\) on the left and at most \(2\cdot M^5\) on the right. If \(Y_i\) attains it, then

\[
6Y_i^5=-\tfrac12\cdot\bigl(X_i^3X_{i+1}Y_{i+1}+X_{i-1}^3X_iY_{i-1}\bigr)
\]

has modulus \(6\cdot M^5\) on the left and at most \(M^5\) on the right. Both are impossible.

For this member take \(q=2\) and \(A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2\). The residue of \(A\cdot\Omega/F^3\) belongs to the last row. It is invariant under \(s_2\) and \(\gamma\).

## 13.3 Other sectors and a symmetry that fixes the three-form

[@hodge-sector] applies to a symmetry fixing the holomorphic three-form when the selected sector excludes its character. We apply it to the nontrivial sector of an order-three action.

::: theorem order-three-sector The two nontrivial order-three characters

Let

\[
g=(1,\omega,\omega,\omega;1)
\]

act on \(\mathbb P(1,1,1,1,2)\), and let \(\Psi\) consist of the two nontrivial characters of \(\langle g\rangle\). Then \(\delta=1\notin\Psi\) and \(\pi_\Psi=1-\pi_g\), with \(\pi_g=(1+g+g^2)/3\).

Let \(T\subset\mathbb P(1,1,1,1,2)\) be a quasismooth sextic with \(g\)-invariant equation. Then

\[
(1-\pi_g)\,H^3(T,\mathbb Q)\subset N^1_{\text{a}}H^3(T,\mathbb Q).
\]

More precisely, the correspondence \(1-\pi_g\), which acts on \(H^*(T,\mathbb Q)\) as the projector onto \((1-\pi_g)H^3(T,\mathbb Q)\), is cohomologous to a rational algebraic cycle supported on \(Z\times Z\) for some divisor \(Z\subset T\).

:::

The invariant sextics are the polynomials in \(x_0\), \(w\) and the forms of degree divisible by three in \((x_1,x_2,x_3)\). They have 52 coefficients. As in §13.1, \(T\) is a smooth Calabi–Yau threefold with \(h^{2,1}=103\), and the Jacobian ring gives the Hodge numbers of the three eigenspaces:

| Eigenvalue of \(g\) | \((h^{3,0},h^{2,1},h^{1,2},h^{0,3})\) |
| --- | --- |
| \(1\) | \((1,40,40,1)\) |
| \(\omega\) | \((0,33,30,0)\) |
| \(\omega^2\) | \((0,30,33,0)\) |

The theorem concerns the last two rows together, a rational Hodge structure of type \((0,63,63,0)\). The first row contains \(H^{3,0}(T)\), and its count in [§7.1](07-hodge-loci.md#71-invariant-sections-and-the-dimension-count) is zero.

**The count.** Take linear sections of character \(\omega\), so \(e=1\), \(\kappa=\omega\) and \(S_1^{[\omega]}=\langle x_1,x_2,x_3\rangle\). For \(\psi\in\Psi\) the characters \(\psi\kappa\) are \(\omega^2\) and \(1\). No linear form has character \(\omega^2\), and only \(x_0\) has character \(1\). Hence

\[
n-c=3-1-1=1 .
\]

**A seed.** Let \(i^2=-1\) and \(\ell=x_1+x_2\), and set

\[
\begin{aligned}
f_1&=x_0-i\cdot x_1,&g_1&=\sum_{j=0}^5i^j\cdot x_0^{5-j}x_1^j,\\
f_2&=w+x_2^2,&g_2&=w^2-w\cdot x_2^2+x_2^4,\\
h&=x_3-\ell,&k&=\sum_{j=0}^5x_3^{5-j}\cdot\ell^j .
\end{aligned}
\]

Then

\[
F=f_1\cdot g_1+f_2\cdot g_2+h\cdot k=x_0^6+x_1^6+x_2^6+x_3^6+w^3-\ell^6
\]

is invariant, \(h\) has character \(\omega\), and \(f_1\) is not an eigenvector of \(g\). Put

\[
D=V(F,h),\qquad C=V(f_1,f_2,h),\qquad\lambda=[C]-[gC] .
\]

Then \(\pi_g\lambda=0\). The threefold is quasismooth. Indeed \(F=x_0^6+w^3+x_3^6+b(x_1,x_2)\) with \(b=x_1^6+x_2^6-(x_1+x_2)^6=-x_1x_2\cdot q\) and

\[
q=6x_1^4+15x_1^3x_2+20x_1^2x_2^2+15x_1x_2^3+6x_2^4=x_1^2x_2^2\cdot(6u^2+15u+8),
\qquad u=\frac{x_1}{x_2}+\frac{x_2}{x_1}.
\]

The two roots of \(6u^2+15u+8\) are distinct and different from \(\pm2\), so \(b\) has six distinct roots and the partial derivatives of \(F\) have no common zero. Eliminating \(x_3\) identifies \(D\) with the Fermat surface \(x_0^6+x_1^6+x_2^6+w^3=0\) in \(\mathbb P(1,1,1,2)\), which is smooth, and \(C\) with the line \(x_0=i\cdot x_1\), \(w=-x_2^2\) on it.

Eliminating \(x_0\), \(x_3\) and \(w\) through \(f_1\), \(h\) and \(f_2\) sends \(g_1\) to \(6\cdot i\cdot x_1^5\) and \(g_2\) to \(3x_2^4\). Thus

\[
\mathcal A\simeq\mathbb C[x_1,x_2]/(x_1^5,x_2^4),
\]

of length \(20\), with socle spanned by \(x_1^4x_2^3\) in degree seven. Let \(\tau\) be the coefficient of \(x_1^4x_2^3\). In \(\mathcal A\) we have \(k=6\cdot\ell^5\) and \(x_0=i\cdot x_1\), so

\[
\tau(k\cdot x_1x_0)=\tau(k\cdot x_2x_0)=6\cdot i\cdot\binom52=60\cdot i .
\]

The only two-form of \(H^{2,0}(D)_\Psi\) has numerator \(x_0\) and character \(\omega^2\). By the formulas for translates with \(a=1-g\), the map \(\operatorname{NL}_\lambda\) is a nonzero multiple of \(L\mapsto\tau(k\cdot L\cdot x_0)\). It is surjective, and its kernel modulo \(h\) is spanned by \(L_0=x_1-x_2\). For \(A=x_0^2x_1^2x_2^2\), of character \(\omega\),

\[
\tau(A\cdot L_0)=\tau\bigl(-x_1^4x_2^2\cdot(x_1-x_2)\bigr)=1 ,
\]

so the pairing of the derivative lemma is nonzero.

**Finite results.** Combining the seed calculation with the Higgs forms at the Fermat member \(F_0\) gives the following table.

| Calculation | Result |
| --- | --- |
| Standard monomials of degrees \(0,6,12,18\), by character | the table above |
| Length and socle degree of \(\mathcal A\) | \(20\) and \(7\) |
| \(\tau(k\cdot x_1x_0)\), \(\tau(k\cdot x_2x_0)\) and \(60\cdot i\cdot\tau(A\cdot L_0)\) | equal and nonzero |
| Matrices \(P\) with \(P^{\mathsf T}\cdot H_m=H_m\cdot P\) for the \(40\) invariant monomials \(m\) at \(F_0\) | the scalars |

For the last line, \(P\) acts on the span of the 63 standard monomials of degree six and nonzero character, and the relations are found by merging entries as in §13.1.

*Proof of [@order-three-sector].* The seed and the finite results verify the hypotheses of [@hodge-sector] for the family of all smooth invariant sextics, with \(\lambda=[C]-[gC]\), \(L=L_0\) and \(A=x_0^2x_1^2x_2^2\). The criterion gives a nonempty Zariski-open set \(\mathcal U\) of invariant sextics and, for \(T\in\mathcal U\), a smooth projective curve \(\Lambda\), possibly disconnected, and a correspondence \(\Gamma\) with \(\Gamma_*H^1(\Lambda,\mathbb Q)\supset(1-\pi_g)H^3(T,\mathbb Q)\). Here \(1-\pi_g\) already kills the even cohomology, which is generated by powers of \(H\). Its image is primitive and the projector is self-adjoint. As in §13.1, [§2.6](02-geometric-support.md#projectors-from-curve-correspondences) gives a representative supported on the square of a divisor on \(\mathcal U\) and then on every member, since \(1-\pi_g\) is defined on the whole family. ∎

::: corollary fourfold-order-three Nontrivial sector on fourfolds

Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic with coordinates \((x_0,x_1,x_2,x_3,u,v)\). Suppose \(F\) is invariant under

\[
\beta:(u,v)\mapsto(-u,-v),
\qquad
\gamma=\operatorname{diag}(1,\omega,\omega,\omega,1,1),
\]

and put \(\pi_\gamma=(1+\gamma+\gamma^2)/3\). Then

\[
(1-\pi_\gamma)\,H^4(X,\mathbb Q)^{\beta}\subset N^1_{\text{a}}H^4(X,\mathbb Q).
\]

The determinant of \(\gamma\) is one, so \(H^{4,0}(X)\) is \(\gamma\)-invariant. The invariant sextics form an 84-coefficient linear system, and the supported part of the primitive cohomology has type \((156,612,156)\).

:::

*Proof.* Use [@paired-sign-pencil] with \(\lambda=v/u\) and \(e=1-\pi_\gamma\). Its hypothesis is \((1-\pi_g)H^3_\eta(T_\lambda)=0\), precisely the conclusion of [@order-three-sector]. ∎

In the coordinates of this book, take \((u,v)=(X_2,Y_2)\) and \((x_0,x_1,x_2,x_3)=(X_0,X_1,Y_0,Y_1)\). Then \(\beta\) is the paired sign \(s_2\) and

\[
\gamma=\operatorname{diag}(1,\omega,1,\omega,\omega,1)
\quad\text{on}\quad(X_0,X_1,X_2,Y_0,Y_1,Y_2).
\]

Of the 84 invariant monomials, 44 are \(Y\)-even. On a smooth \(Y\)-even member, the \(Y\)-even primitive cohomology, of type \((208,866,208)\), splits into three parts:

| Part | Hodge numbers | Support |
| --- | --- | --- |
| \(s_2\)-invariant, without \(\gamma\)-invariants | \((74,298,74)\) | [@fourfold-order-three] |
| \(s_2\)-invariant and \(\gamma\)-invariant | \((34,144,34)\) | Outside this corollary |
| \(s_2\)-anti-invariant | \((100,424,100)\) | Outside this corollary |

A \(Y\)-odd numerator \(A\) has its residue in the first part when it is even in \((X_2,Y_2)\) and none of its monomials has degree divisible by three in \((X_1,Y_0,Y_1)\). [@generic-residue] then gives a certificate for \(1\le q\le4\).

::: remark order-three-weight-one Scope of the weight-one criterion

[@weight-one-moving-class] does not cover the sector considered here. That sector is the sum of two eigenspaces exchanged by conjugation, and in each of them the pieces \(V^{2,1}\) and \(V^{1,2}\) have different dimensions, so the strict-growth lemma does not apply. The scalar-commutant criterion supplies the support theorem above.

:::

## 13.4 Split quadric sections and a paired-exchange fourfold family

The Hodge-locus method also acts directly on a family of sextic fourfolds in \(\mathbb P^5\), without passing through a pencil of threefolds. We adapt [the Fano construction of §13.1](#a-construction-through-a-fano-fourfold). A second smooth sextic fourfold in the same symmetry family plays the role of the Fano fourfold. Its reflection quotient makes its invariant Hodge classes algebraic. The common quadric section plays the role of the threefold. It has six nodes and moves in a pencil.

Let \(H\subset\operatorname{GL}_6(\mathbb Z)\) be the finite group of order \(64\) generated by \(\tau:(X,Y)\mapsto(X,-Y)\), the three paired signs \(s_i:(X_i,Y_i)\mapsto(-X_i,-Y_i)\) for \(i=0,1,2\), and the two coordinate exchanges \(\sigma_0:X_0\leftrightarrow Y_0\) and \(\sigma_1:X_1\leftrightarrow Y_1\). The subgroup \(P=\langle s_0,s_1,s_2\rangle\) is central in \(H\) and contains \(-I_6=s_0s_1s_2\), while \(\sigma_i\tau\sigma_i\tau=s_i\) for \(i=0,1\). Thus \(H/P\simeq(\mathbb Z/2)^3\) is abelian. The invariant sextics \(S_6^H\) form a \(40\)-coefficient linear system. Let \(\mathcal B_H\subset\mathbb P(S_6^H)\) be its smooth locus and \(\widetilde{\mathcal B}_H\subset S_6^H\) the affine cone over \(\mathcal B_H\). For a character \(\psi:H\to\{\pm1\}\), the superscript \([\psi]\) denotes the part on which \(H\) acts through \(\psi\).

Let \(\chi:H\to\{\pm1\}\) be the character that is \(+1\) on \(\tau,s_0,s_1,s_2\) and \(-1\) on \(\sigma_0,\sigma_1\), and let

\[
e_\chi=\frac1{|H|}\cdot\sum_{g\in H}\chi(g)\cdot g\in\mathbb Q[H]
\]

be its projector.

::: theorem paired-exchange Paired exchanges

Let \(X=(F=0)\subset\mathbb P^5\) be a smooth \(H\)-invariant sextic fourfold. Then

\[
H^4(X,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X,\mathbb Q).
\]

More precisely, \(e_\chi\) acts on \(H^*(X,\mathbb Q)\) as the projector onto \(H^4(X,\mathbb Q)[\chi]\), zero in the other degrees and on the complementary sectors, and its class is that of a rational algebraic cycle supported on \(D\times D\) for some \(H\)-stable divisor \(D\subset X\).

:::

**Decomposition of the invariant cohomology.** Since \(P\) is normal in \(H\) and commutes with \(\tau\), the primitive invariant cohomology \(H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\), of Hodge type \((208,866,208)\), splits into \((1-\pi_P)H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) and the \(P\)-invariant part, of type \((58,230,58)\). On the latter, \(\sigma_0\) and \(\sigma_1\) commute with each other and with \(\tau\), giving four joint eigenspaces. In the coordinates \(X_i+Y_i\) and \(X_i-Y_i\), the exchange \(\sigma_i\) is the reflection of \(X_i-Y_i\), so [@reflection-theorem] supports both \(H^4(X,\mathbb Q)^{\sigma_0}\) and \(H^4(X,\mathbb Q)^{\sigma_1}\). The Hodge numbers are computed at the Fermat member \(F_0=\sum_{i=0}^2(X_i^6+Y_i^6)\). Its Jacobian ring has the basis of reduced monomials, which \(H\) permutes up to sign, and the numbers are the multiplicities of the characters:

| Sector in \(H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) | Hodge numbers | Support |
| --- | --- | --- |
| Nontrivial on \(P=\langle s_0,s_1,s_2\rangle\) | \((150,636,150)\) | [@paired-signs] |
| Trivial on \(P\), fixed by \(\sigma_0\) or \(\sigma_1\) | \((25,128,25)\) | [@reflection-theorem] |
| Trivial on \(P\), anti-invariant under \(\sigma_0\) and \(\sigma_1\): \(H^4(X)[\chi]\) | \((33,102,33)\) | [Split quadric sections](#proof-of-the-paired-exchange-theorem) |

The middle row consists of the \(H\)-invariant part \(H^4(X)_{\mathrm{prim}}^H\), of type \((3,26,3)\), and the two mixed sectors, each of type \((11,51,11)\). Because \(\chi(\sigma_0)=-1\) and \(\sigma_0\) fixes the hyperplane class \(h\), the projector \(e_\chi\) annihilates \(h^2\) and every \(H^{2k}(X)\) with \(k\ne2\).

Let \(\det\) be the determinant character of \(H\): it is \(-1\) on \(\tau,\sigma_0,\sigma_1\) and \(+1\) on the \(s_i\). An element \(g\in H\) multiplies the form \(\Omega\) by \(\det(g)\), so the residue of a form with numerator in \(S^{[\psi]}\) lies in the sector of character \(\psi\det\). Residues in \(H^4(X)^H_{\mathrm{prim}}\) therefore have numerators in \(R(F)^{[\det]}\): odd in \(Y\), even in each pair, and odd under both exchanges. Residues in \(H^4(X)[\chi]\) have numerators in \(R(F)^{[\chi\det]}\): odd in \(Y\), even in each pair, and even under both exchanges. The Hessian determinant of \(F\) spans the socle \(R(F)_{24}\), and \(g\in H\) multiplies it by \(\det(g)^{-2}=1\). So \(H\) acts trivially on \(R(F)_{24}\), and the functional \(\operatorname{soc}_{R(F)}\) vanishes on \(R(F)_{24-k}^{[\psi]}\cdot R(F)_k^{[\psi']}\) unless \(\psi=\psi'\).

[@weight-four-higgs] gives the irreducibility criterion used below. For \(\mathbb V=H^4(\mathcal X/\mathcal B_H,\mathbb Q)[\chi]\) the Higgs maps at \(F\) are the multiplications by the \(g\in R(F)_6^H\), and \(\theta_{g,h}(a,b)\) is a fixed nonzero multiple of \(\operatorname{soc}_{R(F)}(g\cdot h\cdot a\cdot b)\) on \(R(F)_6^{[\chi\det]}\). By Macaulay duality, an element of \(R(F)_{12}^{[\chi\det]}\) killed by every \(g\) is orthogonal to \(R(F)_6^H\cdot R(F)_6^{[\chi\det]}\). Both parts of the first condition therefore hold when the multiplication \(R(F)_6^H\otimes R(F)_6^{[\chi\det]}\to R(F)_{12}^{[\chi\det]}\) is surjective.

### Split quadrics and the second fourfold

Put

\[
\delta_0=X_0^2-Y_0^2,\qquad \delta_1=X_1^2-Y_1^2,\qquad q_s=\delta_0+s\cdot\delta_1\quad(s\in\mathbb G_m).
\]

The exchange \(\sigma_i\) negates \(\delta_i\) and fixes the other one, and \(\tau\) and the paired signs fix both. So \(\sigma_0\) carries \(q_s\) to \(-q_{-s}\) and \(\sigma_1\) carries it to \(q_{-s}\), and the quartic \(q_s\cdot q_{-s}=\delta_0^2-s^2\cdot\delta_1^2\) is \(H\)-invariant. The invariant quadrics are \(S_2^H=\langle X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2\rangle\). Let \(\mathcal K=S_2^H\times\mathbb G_m\), of dimension five, and for \(F\in\widetilde{\mathcal B}_H\) and \((R,s)\in\mathcal K\) put

\[
F'=F-R\cdot q_s\cdot q_{-s}.
\]

Let \(\mathcal I\) be the set of triples \((F,R,s)\) with \(F'\in\widetilde{\mathcal B}_H\). The two maps \(\pi_1:(F,R,s)\mapsto F\) and \(\pi_2:(F,R,s)\mapsto F'\) each identify \(\mathcal I\) with an open subset of \(\widetilde{\mathcal B}_H\times\mathcal K\), because \(F=F'+R\cdot q_s\cdot q_{-s}\). Both are smooth, with fibers open in \(\mathcal K\).

Write \(X=V(F)\), \(X'=V(F')\), \(Q_s=V(q_s)\) and \(Y_s=X\cap Q_s\). Since \(F'\equiv F\) modulo \(q_s\), also \(Y_s=X'\cap Q_s\). Let \(\operatorname{Sing}(Y_s)\) be the set of points of \(Y_s\) at which \(dF\) and \(dq_s\) are proportional.

For every smooth \(X'\) with \(H\)-invariant equation, the quotient \(X'/\langle\sigma_0\rangle\) is a smooth Fano fourfold, by the proof of the [reflection theorem of §2.3](02-geometric-support.md#23-reflection-quotients). By the [corollary of §2.2](02-geometric-support.md#degree-four-hodge-classes) its rational Hodge classes of degree four are algebraic. Pulling back, every class in \(H^{2,2}(X',\mathbb Q)^{\sigma_0}\) is algebraic, and in particular every class in \(H^{2,2}(X',\mathbb Q)^H\).

**The six nodes and their resolution.** Let \(L=\{X_0=Y_0=X_1=Y_1=0\}\). Every monomial of \(F\in S_6^H\) has even degree in each pair, so the four partial derivatives of \(F\) in the directions normal to \(L\) vanish on \(L\). If \(X\) is smooth, the binary sextic \(F|_L\) is therefore nonzero and squarefree. It cuts six points \(\Sigma=\{p_1,\ldots,p_6\}=X\cap L\), at which \(X\) is transverse to \(L\). The quartic \(q_s\cdot q_{-s}\) vanishes to order four along \(L\), so \(F'|_L=F|_L\), and \(X'\) passes through \(\Sigma\) with the same tangent hyperplanes as \(X\).

The quadric \(Q_s\) has rank four. It is the cone with vertex \(L\) over the smooth quadric surface \(\overline Q_s=\{\delta_0+s\cdot\delta_1=0\}\subset\mathbb P^3\). Near \(p_j\) it is the product of \(L\) and a three-dimensional quadratic cone, and \(X\) is the graph of a function on the second factor. So each \(p_j\) is an ordinary double point of \(Y_s\), and \(\Sigma\subset\operatorname{Sing}(Y_s)\).

Let \(\rho:\widehat P\to\mathbb P^5\) be the blow-up of \(L\), with exceptional divisor \(E\simeq L\times\mathbb P^3\). Projection from \(L\) is a morphism \(\widehat P\to\mathbb P^3\), a \(\mathbb P^2\)-bundle. Let \(\widehat Q_s\) be the preimage of \(\overline Q_s\). It is a smooth \(\mathbb P^2\)-bundle over \(\overline Q_s\) and the strict transform of \(Q_s\), and \(\rho^*q_s\) vanishes to order two along \(E\). The strict transforms \(\widetilde X\) and \(\widetilde X'\) are the blow-ups of \(X\) and \(X'\) at \(\Sigma\). They are the full preimages \(\rho^{-1}(X)\) and \(\rho^{-1}(X')\) as divisors, because neither fourfold contains \(L\). Put

\[
\widetilde Y_s=\widetilde X\cap\widehat Q_s=\widetilde X'\cap\widehat Q_s .
\]

It contains the six quadric surfaces \(D_j=\{p_j\}\times\overline Q_s\), and \(\widetilde Y_s\setminus\bigcup_jD_j\simeq Y_s\setminus\Sigma\).

::: lemma nodal-resolution Resolving the six nodes

Let \(X\) and \(X'\) be smooth, and suppose \(\operatorname{Sing}(Y_s)=\Sigma\). Then \(\widetilde X\) and \(\widehat Q_s\) are transverse, and \(\widetilde Y_s\) is a smooth projective threefold, the blow-up of \(Y_s\) at its six nodes. Every class in \(H^4(X',\mathbb C)_{\mathrm{prim}}\) pulls back to zero on \(\widetilde Y_s\).

:::

*Proof.* Away from \(E\), transversality is the hypothesis. Near \(D_j\), take coordinates \((x_0,\ldots,x_3,t)\) with \(L=\{x=0\}\) and \(X=\{t=0\}\), in which \(q_s\) is a nondegenerate quadratic form in \(x\). In a chart \(x=e\cdot u\) of the blow-up, \(\widetilde X=\{t=0\}\) and \(\widehat Q_s=\{q_s(u)=0\}\). They are transverse, and their intersection is smooth, with exceptional divisor \(\overline Q_s\).

By [@griffiths-residues], a primitive class on \(X'\) is the residue of a five-form on \(\mathbb P^5\) with poles along \(X'\). The preimage of \(X'\) in \(\widehat Q_s\) is the smooth divisor \(\widetilde Y_s\), with multiplicity one, so the pullback of the class is the residue of the pullback of the form. That pullback is a five-form on a fourfold. ∎

In particular the class of an algebraic cycle of primitive class on \(X'\) pulls back to zero on \(\widetilde Y_s\): the one-cycles that it cuts there are homologous to zero.

**Fermat nodality.** At the Fermat member \(F_0\) and \(s=2\), one has \(\operatorname{Sing}(Y_2)=\Sigma\). Indeed, consider a point outside \(L\) at which \(dF_0=c\cdot dq_2\). There \(c\ne0\), so \(X_2=Y_2=0\), and after rescaling the coordinates \(c=3\) and

\[
X_0^5=X_0,\qquad Y_0^5=-Y_0,\qquad X_1^5=2\cdot X_1,\qquad Y_1^5=-2\cdot Y_1 .
\]

Hence \(X_0^2=a_0\), \(Y_0^2=i\cdot a_1\), \(X_1^2=\sqrt2\cdot b_0\) and \(Y_1^2=i\cdot\sqrt2\cdot b_1\) with \(a_0,a_1,b_0,b_1\in\{0,\pm1\}\), and the equation \(q_2=0\) reads \((a_0-i\cdot a_1)+2\cdot\sqrt2\cdot(b_0-i\cdot b_1)=0\). Taking squared absolute values gives \(a_0^2+a_1^2=8\cdot(b_0^2+b_1^2)\). The left side is at most two, so both sides vanish and the point lies on \(L\), a contradiction.

### Residues in a family

Let \(\pi:N\to\Delta\) be a smooth morphism of complex manifolds onto a polydisc of dimension two, with fibers \(N_z\) of dimension four, and let \(\mathcal Y\subset N\) be a smooth divisor, proper and smooth over \(\Delta\), with fibers \(Y_z\). On \(\mathcal Y\), let \(\mathcal L^i\Omega^k_{\mathcal Y}\) be the Koszul filtration: the image of \(\pi^*\Omega^i_\Delta\otimes\Omega^{k-i}_{\mathcal Y}\), so that \(\mathcal L^1\Omega^k_{\mathcal Y}/\mathcal L^2\Omega^k_{\mathcal Y}=\pi^*\Omega^1_\Delta\otimes\Omega^{k-1}_{\mathcal Y/\Delta}\).

Let \(\varpi\) be a closed meromorphic five-form on \(N\), regular outside \(\mathcal Y\), with a pole of order at most \(m+1\) along \(\mathcal Y\), where \(m\) is \(1\) or \(2\). [@pole-order] and its proof are local, and hold for a smooth divisor in any complex manifold. By that lemma \(\varpi\), a cocycle of degree five of the pole-order complex \(P^{5-m}\Omega^\bullet_N(*\mathcal Y)\), has a residue in \(\mathbb H^4(\mathcal Y,\sigma_{\ge4-m}\Omega^\bullet_{\mathcal Y})\), with a leading component \([\varpi]_{\mathcal Y}\in H^m(\mathcal Y,\Omega^{4-m}_{\mathcal Y})\). For a vector field \(v\) on \(\Delta\) and a lift \(\widetilde v\) of \(v\) to \(N\), the form \((\widetilde v\mathbin{\lrcorner}\varpi)|_{N_z}\) is a meromorphic four-form on \(N_z\) with a pole of order at most \(m+1\) along \(Y_z\). It does not depend on the lift, because a five-form vanishes on the four-dimensional \(N_z\).

::: lemma family-residue The leading component of a relative residue

The class \([\varpi]_{\mathcal Y}\) is the image of a class in \(H^m(\mathcal Y,\mathcal L^1\Omega^{4-m}_{\mathcal Y})\) whose image in

\[
H^m\bigl(\mathcal Y,\pi^*\Omega^1_\Delta\otimes\Omega^{3-m}_{\mathcal Y/\Delta}\bigr)
=H^0\bigl(\Delta,\Omega^1_\Delta\otimes R^m\pi_*\Omega^{3-m}_{\mathcal Y/\Delta}\bigr)
\]

evaluates on \(v\) at \(z\), up to a universal sign, to the component in \(H^m(Y_z,\Omega^{3-m}_{Y_z})\) of the residue of \((\widetilde v\mathbin{\lrcorner}\varpi)|_{N_z}\) along \(Y_z\).

:::

*Proof.* The Koszul filtration is also defined on \(\Omega^\bullet_N(\log\mathcal Y)\) and on the pole-order complexes of Chapter 1. Its graded pieces are the corresponding complexes of relative forms, tensored with \(\pi^*\Omega^i_\Delta\) and shifted by \(i\). The proof of the pole-order lemma applies to the relative complexes, so the inclusion of the logarithmic complexes into the pole-order complexes is a quasi-isomorphism on each graded piece, and the residue \(\Omega^\bullet_N(\log\mathcal Y)\to\Omega^{\bullet-1}_{\mathcal Y}\) preserves the filtration. The form \(\varpi\) lies in \(\mathcal L^1\), because \(N_z\) has dimension four. Its image in the first graded piece is \(\sum_adt_a\otimes(\widetilde\partial_a\mathbin{\lrcorner}\varpi)\), read as a relative four-form. Taking residues gives the statement. ∎

### The two-form on the parameter surface

Fix \(F\in\widetilde{\mathcal B}_H\) and \(X=V(F)\). Let \(\mathcal K^\circ\subset\mathcal K\) be the open set of the \((R,s)\) for which \(X'\) is smooth and \(\operatorname{Sing}(Y_s)=\Sigma\). Let \(Z\) be a smooth algebraic surface with an unramified morphism \(z\mapsto(R_z,s_z)\) to \(\mathcal K^\circ\), and let \(\mathcal W\) be a cycle with rational coefficients on the family \(\mathcal X'_Z\) of the fourfolds \(X'_z\), whose components are flat over \(Z\) with fibers of dimension two. Suppose that the classes \(\gamma_z\in H^4(X'_z,\mathbb Q)\) of its fibers are primitive. The threefolds \(Y_{s_z}\) form a Cartier divisor \(\mathcal Y^\flat\) of \(\mathcal X'_Z\) that lies in \(Z\times X\). Let \(\Gamma\) be the intersection of \(\mathcal W\) with this divisor, a cycle class of dimension three on \(\mathcal Y^\flat\) ([Fulton, Intersection Theory, §2.3](https://doi.org/10.1007/978-1-4612-1700-8)), regarded on \(Z\times X\). Its fibers are classes of one-cycles on \(X\), and for \(\alpha\in H^{3,1}(X)=H^1(X,\Omega^3_X)\) the class \(\Gamma^*\alpha\) is a holomorphic two-form on \(Z\).

::: proposition two-form Split quadric two-form formula

Fix \(z_0\in Z\), and write \(X'\), \(q\), \(q^-\) and \(\widetilde Y\) for \(X'_{z_0}\), \(q_s\), \(q_{-s}\) and \(\widetilde Y_s\) at \(s=s_{z_0}\). Let \(\gamma_{z_0}\) be the residue of \(G\cdot\Omega/(F')^3\) with \(G\in S_{12}\), and let \(\lambda\) be the class of \(G\) in \(R(F')_{12}\). Let \(\alpha\) be the \((3,1)\)-component of the residue of \(A\cdot\Omega/F^2\), with \(A\in S_6\). For tangent vectors \(v_1,v_2\) to \(Z\) at \(z_0\), with components \((\dot R_a,\dot s_a)\), put \(\kappa=\dot R_1\cdot\dot s_2-\dot R_2\cdot\dot s_1\in S_2^H\). Then

\[
(\Gamma^*\alpha)(v_1,v_2)=c_0\cdot\operatorname{soc}_{R(F')}\bigl(\lambda\cdot A\cdot\kappa\cdot\delta_1\cdot q^-\bigr),
\]

where \(c_0\ne0\) depends on none of the data. If \(\gamma_{z_0}\) is \(H\)-invariant and \(\alpha\) lies in \(H^{3,1}(X)[\chi]\), the right side is

\[
c_0\cdot\operatorname{soc}_{R(F')}\bigl(\lambda\cdot A\cdot\kappa\cdot\delta_0\cdot\delta_1\bigr).
\]

:::

*Proof.* Let \(\pi:\mathcal Y\to Z\) be the family of the threefolds \(\widetilde Y_{s_z}\). By [@nodal-resolution] it is proper and smooth. It resolves \(\mathcal Y^\flat\), and it maps to \(\mathcal X'_Z\) and to \(X\). Let \(\Phi\in H^2(\mathcal Y,\Omega^2_{\mathcal Y})\) be the pullback of the class of \(\mathcal W\), and \(\Psi\in H^1(\mathcal Y,\Omega^3_{\mathcal Y})\) the pullback of \(\alpha\).

*Fiber integration.* On \(\mathcal Y^\flat\), the class \(\Gamma\) is the cap product of its fundamental class with the restriction of the class of \(\mathcal W\). The resolution \(\mathcal Y\to\mathcal Y^\flat\) is birational, so by the projection formula \(\Gamma\) is the pushforward of the cap product of the fundamental class of \(\mathcal Y\) with the pullback of the class of \(\mathcal W\). The cycle class in Hodge cohomology is compatible with proper pushforward to \(Z\times X\). Hence \(\Gamma^*\alpha=\pi_*(\Phi\cup\Psi)\). As in the fiber integration lemma of [§7.5](07-hodge-loci.md#75-the-criterion-from-weight-one), the map \(\pi_*\) from \(H^3(\mathcal Y,\Omega^5_{\mathcal Y})\) to the two-forms on \(Z\) is induced by \(\Omega^5_{\mathcal Y}=\pi^*\Omega^2_Z\otimes\Omega^3_{\mathcal Y/Z}\) and the relative trace.

The rest of the proof is local on \(Z\). Let \(\Delta\subset Z\) be a polydisc around \(z_0\), with coordinates \((t_1,t_2)\) and \(\partial_a=v_a\) at \(z_0\), and restrict the families to it.

*The two classes as residues.* Let \(N\to\Delta\) be the family of the fourfolds \(\widehat Q_{s_z}\). It is smooth over \(\Delta\), it maps to \(\Delta\times\mathbb P^5\) through \(\rho\), and the preimages of \(\Delta\times X\) and of \(\mathcal X'_\Delta\) in it are both the smooth divisor \(\mathcal Y\), with multiplicity one. Residues commute with pullback along such a map.

The form \(A\cdot\Omega/F^2\) is closed on \(\mathbb P^5\setminus X\). So \(\Psi=[\varpi_\Psi]_{\mathcal Y}\), in the notation of the lemma on residues in a family, where \(\varpi_\Psi\) is the pullback of \(A\cdot\Omega/F^2\) to \(N\), with a pole of order two.

By the residue theorem of Chapter 1, \(\gamma_z\) is the residue of \(G_z\cdot\Omega/(F'_z)^3\) for polynomials \(G_z\in S_{12}\) that depend holomorphically on \(z\), with \(G_{z_0}=G\). The class \(\gamma_z\) is flat, and the residue of \(\partial_a(G_z\cdot\Omega/(F'_z)^3)\), a form with a pole of order four, is its derivative. So this residue is zero, and the class of the form in \(H^5(\mathbb P^5\setminus X'_z,\mathbb C)\) is zero. By the pole-order lemma and the degeneration of the logarithmic Hodge spectral sequence ([Deligne, Corollaire 3.2.13](https://www.numdam.org/item/PMIHES_1971__40__5_0/)), the class of the form in \(\mathbb H^5(\mathbb P^5,P^2\Omega^\bullet(*X'_z))\) is then zero. By Bott vanishing, as in the proof of the residue theorem, this group is computed by global sections. So the form is the differential of a global section of \(\Omega^4_{\mathbb P^5}(3X'_z)\). Such a section is \((\xi_a\mathbin{\lrcorner}\Omega)/(F'_z)^3\) for a vector field \(\xi_a\) with homogeneous polynomial coefficients of degree thirteen, which can be taken holomorphic in \(z\), and

\[
d\,\frac{\xi\mathbin{\lrcorner}\Omega}{(F')^3}=\frac{\bigl(F'\cdot\operatorname{div}\xi-3\cdot\xi(F')\bigr)\cdot\Omega}{(F')^4}.
\]

Comparing numerators shows that \(\xi_a(F'_z)-G_z\cdot\partial_aF'_z\) is a multiple of \(F'_z\). The Euler field \(\epsilon\) satisfies \(\epsilon(F')=6\cdot F'\) and \(\epsilon\mathbin{\lrcorner}\Omega=0\), so after adding a multiple of it to \(\xi_a\),

\[
\xi_a(F'_z)=G_z\cdot\partial_aF'_z,
\qquad
\partial_aF'_z=-\dot R_a\cdot q_s\cdot q_{-s}+2\cdot s\cdot\dot s_a\cdot R\cdot\delta_1^2 .
\qquad(1)
\]

Hence there is a closed meromorphic five-form on \(\Delta\times\mathbb P^5\), with a pole of order three along \(\mathcal X'_\Delta\),

\[
\varpi=\frac{G_z\cdot\Omega}{(F'_z)^3}+\sum_{a=1}^2dt_a\wedge\frac{\xi_a\mathbin{\lrcorner}\Omega}{(F'_z)^3}+dt_1\wedge dt_2\wedge c_z .
\]

Here \(c_z\) is a global section of \(\Omega^3_{\mathbb P^5}(3X'_z)\), holomorphic in \(z\). It exists by the argument just given: the form \(\partial_1(\xi_2\mathbin{\lrcorner}\Omega/(F'_z)^3)-\partial_2(\xi_1\mathbin{\lrcorner}\Omega/(F'_z)^3)\) is closed, with a pole of order four, so it is a cocycle of degree four of \(P^1\Omega^\bullet(*X'_z)\), and \(H^4(\mathbb P^5\setminus X'_z,\mathbb C)=0\). The residue of \(\varpi\) and the class of \(\mathcal W\) are two classes in \(\mathbb H^4(\mathcal X'_\Delta,\sigma_{\ge2}\Omega^\bullet)\) with the same image \(\gamma\) in \(H^4(\mathcal X'_\Delta,\mathbb C)=H^4(X',\mathbb C)\). They are equal, because the kernel of the map to \(H^4(\mathcal X'_\Delta,\mathbb C)\) is a quotient of \(\mathbb H^3(\mathcal X'_\Delta,\mathcal O\to\Omega^1)\), which vanishes: a smooth sextic fourfold has \(h^{0,2}=h^{0,3}=h^{1,2}=0\). Therefore \(\Phi=[\varpi_\Phi]_{\mathcal Y}\), where \(\varpi_\Phi\) is the pullback of \(\varpi\) to \(N\), with a pole of order three.

*The symbols.* By [@family-residue], \(\Phi\) and \(\Psi\) are the images of classes with coefficients in \(\mathcal L^1\Omega^2_{\mathcal Y}\) and \(\mathcal L^1\Omega^3_{\mathcal Y}\), with images

\[
\overline\Phi\in H^0\bigl(\Delta,\Omega^1_\Delta\otimes R^2\pi_*\Omega^1_{\mathcal Y/\Delta}\bigr),
\qquad
\overline\Psi\in H^0\bigl(\Delta,\Omega^1_\Delta\otimes R^1\pi_*\Omega^2_{\mathcal Y/\Delta}\bigr)
\]

given by residues of contractions. Since \(\Delta\) has dimension two, \(\mathcal L^3=0\), and the product of two classes with coefficients in \(\mathcal L^1\) depends only on these images. Up to a sign that depends on nothing, therefore,

\[
(\Gamma^*\alpha)(v_1,v_2)
=\bigl\langle\overline\Phi(v_1),\overline\Psi(v_2)\bigr\rangle-\bigl\langle\overline\Phi(v_2),\overline\Psi(v_1)\bigr\rangle,
\qquad(2)
\]

for the Serre pairing of \(H^2(\widetilde Y,\Omega^1)\) and \(H^1(\widetilde Y,\Omega^2)\).

Let \(\Omega_s\) be the Poincaré residue of \(\Omega/q_s\) on the smooth part of \(Q_s\). For a vector field \(\zeta\) on \(\mathbb P^5\), the restriction of \(\zeta\mathbin{\lrcorner}\Omega\) to \(Q_s\) is \(\zeta(q_s)\,\Omega_s\). A lift of \(\partial_a\) to \(N\) is \(\partial_a+\zeta_a\) with \(\zeta_a(q_s)=-\dot s_a\cdot\delta_1\) on \(Q_s\), since \(\partial q_s/\partial s=\delta_1\). On \(Q_s\) we have \(F=F'\). So the contractions of \(\varpi_\Psi\) and \(\varpi_\Phi\) with this lift restrict to

\[
-\dot s_a\cdot\frac{A\cdot\delta_1\cdot\Omega_s}{(F')^2}
\qquad\text{and}\qquad
\frac{\bigl(\xi_a(q)-\dot s_a\cdot\delta_1\cdot G\bigr)\cdot\Omega_s}{(F')^3}.
\]

By the lemma, with the same sign for both,

\[
\overline\Psi(v_a)=-\dot s_a\cdot\beta,
\qquad
\overline\Phi(v_a)=\Bigl[\operatorname{Res}_{\widetilde Y}\frac{(\xi_a(q)-\dot s_a\cdot\delta_1\cdot G)\cdot\Omega_s}{(F')^3}\Bigr]^{1,2},
\]

where \(\beta\in H^1(\widetilde Y,\Omega^2)\) is the component of the residue of \(A\cdot\delta_1\cdot\Omega_s/(F')^2\). In (2) the terms with \(\delta_1\cdot G\) cancel. With \(\xi=\dot s_1\cdot\xi_2-\dot s_2\cdot\xi_1\),

\[
(\Gamma^*\alpha)(v_1,v_2)=\pm\Bigl\langle\operatorname{Res}_{\widetilde Y}\frac{\xi(q)\cdot\Omega_s}{(F')^3},\ \operatorname{Res}_{\widetilde Y}\frac{A\cdot\delta_1\cdot\Omega_s}{(F')^2}\Bigr\rangle,
\qquad(3)
\]

the cup product on \(H^3(\widetilde Y,\mathbb C)\): the first class lies in \(F^1\) and the second in \(F^2\), so their product is that of the two components. By (1),

\[
\xi(F')=q\cdot\nu,\qquad \nu=\kappa\cdot q^-\cdot G\in S_{16}.
\qquad(4)
\]

The vector \(\dot s_1\cdot v_2-\dot s_2\cdot v_1\) is tangent to the curve \(s=s_{z_0}\) of \(Z\), along which the threefold does not move. The first class in (3) is the derivative along it of the Abel–Jacobi images of the one-cycles, read from the extension of \(H^4(\widetilde X')\) by \(H^3(\widetilde Y)\) as in the remark of §13.1. Its numerator \(\xi(q)\) is the counterpart, for a quadric section, of the polynomial \(A_5\) of [Voisin, Corollaire 2.14](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf).

*Duality on the fourfold.* For a smooth divisor \(D\) in a complex manifold \(M\), write \(\Omega^\bullet_{(M,D)}=\Omega^\bullet_M(\log D)(-D)\) for the kernel of the restriction \(\Omega^\bullet_M\to\Omega^\bullet_D\). It computes \(H^\bullet(M,D;\mathbb C)\), and \(\Omega^\bullet_M(\log D)\) computes \(H^\bullet(M\setminus D,\mathbb C)\). The product \(\Omega^\bullet_{(M,D)}\otimes\Omega^\bullet_M(\log D)\to\Omega^\bullet_M\) induces the Poincaré pairing of these two groups. When \(M\) is compact, for this pairing and the one of \(D\), the connecting map \(H^k(D)\to H^{k+1}(M,D)\) is the transpose of the residue, up to a fixed factor.

Consider the forms

\[
\eta=\frac{\xi\mathbin{\lrcorner}\Omega}{(F')^3},
\qquad
\vartheta=\frac{A\cdot\delta_1\cdot\Omega}{q\cdot(F')^2}
\]

on \(\widehat P\). The first is regular outside \(\widetilde X'\). The second has a pole of order two along \(\widetilde X'\) and a simple pole along \(\widehat Q=\widehat Q_s\). It is regular along \(E\), where \(\rho^*\Omega\) vanishes to order three and \(\rho^*q\) to order two. Their restriction and residue on \(\widehat Q\) are the two forms of (3). Residues along \(\widehat Q\) and \(\widetilde X'\) anticommute, so the second class in (3) is, up to sign, the residue along \(\widetilde Y\) of the class \(\operatorname{Res}_{\widetilde X'}\vartheta\) on \(\widetilde X'\setminus\widetilde Y\). By this transposition, (3) becomes

\[
(\Gamma^*\alpha)(v_1,v_2)=\pm\bigl\langle\partial\operatorname{Res}_{\widetilde Y}(\eta|_{\widehat Q}),\ \operatorname{Res}_{\widetilde X'}\vartheta\bigr\rangle,
\qquad(5)
\]

with \(\partial:H^3(\widetilde Y)\to H^4(\widetilde X',\widetilde Y)\) and the pairing of \(H^4(\widetilde X',\widetilde Y)\) with \(H^4(\widetilde X'\setminus\widetilde Y)\).

The divisors \(\widetilde X'\) and \(\widehat Q\) are transverse. The proof of the pole-order lemma therefore applies to the forms of \(\Omega^\bullet_{(\widehat P,\widehat Q)}\) and of \(\Omega^\bullet_{\widehat P}(\log\widehat Q)\) with poles along \(\widetilde X'\): in both cases the graded quotients are exact, because \(dF'\) is nowhere zero on \(\widetilde X'\) as a logarithmic form. It defines residues along \(\widetilde X'\) with values in \(\Omega^\bullet_{(\widetilde X',\widetilde Y)}\) and in \(\Omega^\bullet_{\widetilde X'}(\log\widetilde Y)\), in which a five-form with a pole of order \(k\) has a residue in the hypercohomology of the truncation \(\sigma_{\ge5-k}\). These residues are compatible with the restriction sequences of the pairs \((\widehat P,\widehat Q)\) and \((\widetilde X',\widetilde Y)\). The connecting map of the first sequence carries the class of \(\eta|_{\widehat Q}\) to that of \(d\eta\), a five-form, which vanishes on \(\widehat Q\). By (4) and the formula above for the differential,

\[
\partial\operatorname{Res}_{\widetilde Y}(\eta|_{\widehat Q})=\pm\operatorname{Res}_{\widetilde X'}(d\eta),
\qquad
d\eta=\frac{\operatorname{div}\xi\cdot\Omega}{(F')^3}-\frac{3\cdot q\cdot\nu\cdot\Omega}{(F')^4}.
\]

The residue of the first term lies in the image of \(\mathbb H^4(\sigma_{\ge2}\Omega^\bullet_{(\widetilde X',\widetilde Y)})\), and that of \(\vartheta\) in the image of \(\mathbb H^4(\sigma_{\ge3}\Omega^\bullet_{\widetilde X'}(\log\widetilde Y))\). Their product lies in the image of \(\mathbb H^8(\widetilde X',\sigma_{\ge5}\Omega^\bullet)=0\). For the second term the product factors through the leading components

\[
x\in H^3\bigl(\widetilde X',\Omega^1_{\widetilde X'}(\log\widetilde Y)(-\widetilde Y)\bigr),
\qquad
y\in H^1\bigl(\widetilde X',\Omega^3_{\widetilde X'}(\log\widetilde Y)\bigr)
\]

of the residues of \(q\cdot\nu\cdot\Omega/(F')^4\) and of \(\vartheta\), and (5) is \(\pm3\cdot\langle x,y\rangle\) for the Serre pairing.

*The Jacobian ring.* In the proof of the pole-order lemma the graded quotients have \(\mathcal O\)-linear differentials, and the leading component of a residue is the image of the polar part of the form under their iterated connecting maps, as recalled in Chapter 1 after [Diamond, Lemma 2.2](https://arxiv.org/html/2603.29157#S2.SS1). These components are therefore compatible with multiplication by sections of line bundles. Both \(q\) and \(\delta_1\) vanish to order two along \(L\). Let \(\widehat q\) and \(\widehat\delta_1\) be the sections of \(\mathcal O_{\widehat P}(\widehat Q)\) they define, so that \(\widehat\delta_1/\widehat q=\delta_1/q\).

The form \(q\cdot\nu\cdot\Omega/(F')^4\) is \(\widehat q\) times a form with values in \(\mathcal O(-\widehat Q)\), and multiplication by \(\widehat q\) carries \(\Omega^\bullet_{\widehat P}\otimes\mathcal O(-\widehat Q)\) into \(\Omega^\bullet_{(\widehat P,\widehat Q)}\). So \(x\) is the image of the leading component \(x_0\in H^3(\widetilde X',\Omega^1_{\widetilde X'}(-\widetilde Y))\) of that form. A logarithmic form has at most a simple pole, and \(\vartheta=(\widehat\delta_1/\widehat q)\cdot A\cdot\Omega/(F')^2\). So the image of \(y\) in \(H^1(\widetilde X',\Omega^3_{\widetilde X'}(\widetilde Y))\) is \(\widehat\delta_1\cdot\alpha'\), where \(\alpha'\in H^1(\widetilde X',\Omega^3_{\widetilde X'})\) is the pullback of the \((3,1)\)-component of the residue of \(A\cdot\Omega/(F')^2\) on \(X'\). Hence

\[
\langle x,y\rangle=\langle x_0,\widehat\delta_1\cdot\alpha'\rangle=\langle\widehat\delta_1\cdot x_0,\alpha'\rangle,
\]

and \(\widehat\delta_1\cdot x_0\) is the pullback of the \((1,3)\)-component of the residue of \(\delta_1\cdot\nu\cdot\Omega/(F')^4\) on \(X'\). The last pairing is the Serre pairing on \(X'\) of the classes with numerators \(\delta_1\cdot\nu\in S_{18}\) and \(A\in S_6\). By the theorem of Carlson and Griffiths, in the form of [Voisin, Theorem 0.5](https://arxiv.org/abs/2004.09310), it is a fixed nonzero multiple of \(\operatorname{soc}_{R(F')}(\delta_1\cdot\nu\cdot A)\). With (4) this is the first formula.

For the second, \(\delta_1\cdot q^-=\delta_0\cdot\delta_1-s\cdot\delta_1^2\). If \(\lambda\in R(F')^{[\det]}\) and \(A\in S_6^{[\chi\det]}\), the product \(\lambda\cdot A\cdot\kappa\cdot\delta_1^2\) changes sign under \(\sigma_0\), and \(\operatorname{soc}_{R(F')}\) vanishes on it. ∎

::: remark two-form-checks Three checks on the formula

The right side of [@two-form] has the properties that the left side requires.

1. For a linear vector field \(\ell\), the residue of \(\ell(F)\cdot\Omega/F^2\) has no \((3,1)\)-component, so the right side must vanish for \(A=\ell(F)\). By (1), the polynomials \(\kappa\cdot q\cdot q^-\cdot G\) and \(\kappa\cdot R\cdot\delta_1^2\cdot G\) lie in \(J(F')\), and hence so does \(\kappa\cdot R\cdot\delta_0^2\cdot G\). Modulo \(J(F')\), the polynomial \(\ell(F)\) is \(\ell(R)\cdot q\cdot q^-+R\cdot\ell(q)\cdot q^-+R\cdot q\cdot\ell(q^-)\). After multiplication by \(G\cdot\kappa\cdot\delta_1\cdot q^-\), the first and third terms contain \(\kappa\cdot q\cdot q^-\cdot G\), and the second is \(\kappa\cdot R\cdot G\cdot\ell(q)\cdot\delta_1\cdot(q^-)^2\), each monomial of which in \(\delta_0,\delta_1\) contains \(\delta_0^2\) or \(\delta_1^2\).
2. The same fourfolds and threefolds are described by \((\delta_1,\delta_0,-s^2\cdot R,s^{-1})\) in place of \((\delta_0,\delta_1,R,s)\). This leaves \(\kappa\) unchanged and replaces \(\delta_1\cdot q^-\) by \(-s^{-1}\cdot\delta_0\cdot q^-\). The right side is unchanged, because \(\kappa\cdot G\cdot q^-\cdot(\delta_0+s\cdot\delta_1)\) lies in \(J(F')\).
3. The exchange \(\sigma_0\) carries \(Y_s\) to \(Y_{-s}\) and fixes an invariant class on \(X'\), and it multiplies \(\alpha\in H^{3,1}(X)[\chi]\) by \(-1\). Correspondingly, replacing \(s\) by \(-s\) changes the sign of \(\kappa\) and of the second formula.

At the Fermat seed below, where \(R=0\) and \(F=F'=F_0\), the first check holds automatically because \(\ell(F_0)\in J(F_0)\).

:::

::: remark jacobian-annihilators Degree of the split section and Jacobian annihilators

The same residue argument applies to a split-section family \(F'=F-R\cdot q_s\cdot q_{-s}\) with \(q_{\pm s}=\delta_0\pm s\cdot\delta_1\in S_d\) and \(R\in S_{6-2d}\) for \(d\in\{1,2,3\}\), whenever the base locus \(\{\delta_0=\delta_1=0\}\) is resolved: the pairing is proportional to \(\operatorname{soc}_{R(F')}(\lambda\cdot A\cdot\kappa\cdot\delta_0\cdot\delta_1)\) with \(\kappa=\dot R_1\cdot\dot s_2-\dot R_2\cdot\dot s_1\in S_{6-2d}\) (or, when \(d=3\) and \(R\) is constant while \(q_{\pm}=a\pm b\) vary, \(\operatorname{soc}_{R(F')}(\lambda\cdot A\cdot(\dot a_1\cdot\dot b_2-\dot a_2\cdot\dot b_1))\)). However, outside \(d=2\), symmetries of \(X'\) create automatic Jacobian annihilators that absorb kernel directions of \(\mu_\lambda\) without producing a nonzero two-form:

- At \(d=1\), if \(X'\) retains separate sign changes on the linear forms \(\delta_0\) and \(\delta_1\) (for instance from a paired sign together with a coordinate exchange \(X_2\leftrightarrow Y_2\)), then \(F'\) is even in both, so \(G_4=\partial_{\delta_0}F'/(2\cdot\delta_0)\) and \(H_4=\partial_{\delta_1}F'/(2\cdot\delta_1)\) lie in \(S_4\) and satisfy \(\delta_0\cdot\delta_1\cdot G_4,\delta_0\cdot\delta_1\cdot H_4\in J(F')\). Two directions of \(\dot R\in S_4\) therefore pair to zero with \(\delta_0\cdot\delta_1\) modulo \(J(F')\), lowering the effective moving dimension by two.
- At \(d=3\), if \(F'\) is invariant under \(X_2\leftrightarrow Y_2\) and \((X_2,Y_2)\mapsto(\omega X_2,\omega^2Y_2)\) and \(b=X_2^3-Y_2^3\) is fixed up to scale, every term of \((X_2\cdot\partial_{X_2}-Y_2\cdot\partial_{Y_2})F'\in J(F')\) is divisible by \(b\), yielding a symmetric cubic \(H_3\in S_3\) with \(b\cdot H_3\in J(F')\) that absorbs one kernel direction of \(\dot a\).

At \(d=2\) the partial derivatives of \(F'\) have degree five and create no such annihilators in \(S_2\), allowing the two-dimensional kernel of \(\mu_\lambda\) below to produce a nonzero pairing.

:::

### The finite calculations at Fermat

Let \(\mathcal I^\circ\subset\mathcal I\) be the open set of triples \((F,R,s)\) with \(\operatorname{Sing}(Y_s)=\Sigma\). A class with numerator \(\lambda\in R(F')_{12}^{[\det]}\) stays of type \((2,2)\) to first order along a tangent vector \((\dot R,\dot s)\) of \(\mathcal K\) exactly when that vector lies in the kernel of

\[
\mu_\lambda:(\dot R,\dot s)\longmapsto\bigl[(-\dot R\cdot q_s\cdot q_{-s}+2\cdot s\cdot\dot s\cdot R\cdot\delta_1^2)\cdot\lambda\bigr]\in R(F')_{18}^{[\det]} .
\]

At the Fermat member \(F_0\), work modulo \(109\) and order exponent tuples lexicographically in \(X_0,X_1,X_2,Y_0,Y_1,Y_2\). For \(P\)-invariance take even total degree in each pair. The \(Y\)-degree is even for \(H\)-invariant polynomials and odd for the numerators of the four sectors, since \(\det\tau=-1\). Take one signed sum per exchange orbit, discarding zero sums and counting each distinct monomial once. The two exchange signs on numerators are opposite to those on residues. In the Jacobian ring discard monomials with an exponent above four.

The resulting bases of \(R(F_0)_6^H\), \(R(F_0)_6^{[\chi\det]}\) and \(R(F_0)_{12}^{[\chi\det]}\) consist of \(36,33,102\) unsigned orbit sums. Read the products of the first two bases at the least exponent tuple of each target orbit. For the last test order the first basis \(g_1,\ldots,g_{36}\) by least tuple. List the pairs \(1\le i\le j\le36\) lexicographically, omitting only those with \(g_i\cdot g_j=0\) in the Jacobian ring. Number the remaining pairs \((i_k,j_k)\) from \(1\) to \(411\), keeping repeated products. Use
\[
 \theta^{(r)}=\sum_{k=1}^{411} k^r\cdot\theta_{g_{i_k},g_{j_k}},\qquad r=0,1,2 .
\]
Up to a common nonzero factor, \(\theta_{g,h}(v,w)\) is the coefficient of \((X_0\cdot X_1\cdot X_2\cdot Y_0\cdot Y_1\cdot Y_2)^4\) in \(g\cdot h\cdot v\cdot w\). Taking the strict upper triangles of \(\Xi^{\mathsf T}\cdot\theta^{(r)}-\theta^{(r)}\cdot\Xi\) gives \(3\cdot\binom{33}{2}=1584\) linear equations.

| Calculation | Result |
| --- | --- |
| \(\dim S_6^H\) and the four \(P\)-invariant sectors at \(F_0\) | \(40\), and the table above |
| Rank of the multiplication \(R(F_0)_6^H\otimes R(F_0)_6^{[\chi\det]}\to R(F_0)_{12}^{[\chi\det]}\) | \(102\), the dimension of the target |
| Matrices \(\Xi\) on \(R(F_0)_6^{[\chi\det]}\) with \(\Xi^{\mathsf T}\cdot\theta=\theta\cdot\Xi\) for \(\theta=\theta^{(0)},\theta^{(1)},\theta^{(2)}\) | only scalars (rank \(1088\) of \(1089\)) |

These three lines verify the hypotheses of [@weight-four-higgs] at \(F_0\). A rank modulo \(109\) is a lower bound for the rank in characteristic zero, and scalar matrices always satisfy the equations. The [span calculation](../scripts/verify-hodge-locus-span.py) reproduces these ranks and the preceding seed calculations.

For the seed point, take \(p_0=(F_0,0,2)\), where \(R=0\) and \(F=F'=F_0\). By Fermat nodality above, \(p_0\in\mathcal I^\circ\). In the Fermat Jacobian ring \(R(F_0)=\mathbb Q[Z_0,\ldots,Z_5]/(Z_0^5,\ldots,Z_5^5)\), the space \(R(F_0)_{18}^{[\det]}\) is three-dimensional with basis

\[
\begin{aligned}
e_1&=(X_0^3Y_0-X_0Y_0^3)\cdot(X_1^4Y_1^2-X_1^2Y_1^4)\cdot X_2^4Y_2^4,\\
e_2&=(X_0^4Y_0^2-X_0^2Y_0^4)\cdot(X_1^3Y_1-X_1Y_1^3)\cdot X_2^4Y_2^4,\\
e_3&=(X_0^4Y_0^2-X_0^2Y_0^4)\cdot(X_1^4Y_1^2-X_1^2Y_1^4)\cdot X_2^3Y_2^3,
\end{aligned}
\]

and the socle \(R(F_0)_{24}^H\) is spanned by \(X_0^4X_1^4X_2^4Y_0^4Y_1^4Y_2^4\). Take

\[
\begin{aligned}
\lambda_0&=(X_0^2-Y_0^2)\cdot(X_1^4-Y_1^4)\cdot X_2^3Y_2^3+(X_0^2-Y_0^2)\cdot(X_1^3Y_1-X_1Y_1^3)\cdot X_2^2Y_2^4+(X_0^3Y_0-X_0Y_0^3)\cdot(X_1^2-Y_1^2)\cdot X_2^4Y_2^2\in R(F_0)_{12}^{[\det]},\\
A'&=(X_0^2+Y_0^2)\cdot X_1Y_1X_2^2\in S_6^{[\chi\det]}.
\end{aligned}
\]

On the basis \((X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2;\,\partial_s)\) of \(T_{(0,2)}\mathcal K\), the derivative \(\partial F'=-\dot R\cdot q_2\cdot q_{-2}\) gives \(\mu_{\lambda_0}(X_0^2+Y_0^2,0)=0\), \(\mu_{\lambda_0}(0,1)=0\), and

\[
\mu_{\lambda_0}(X_1^2+Y_1^2,0)=3\cdot e_3,\qquad
\mu_{\lambda_0}(X_2^2,0)=3\cdot e_2,\qquad
\mu_{\lambda_0}(Y_2^2,0)=-12\cdot e_1
\]

in \(R(F_0)_{18}^{[\det]}\). Thus \(\mu_{\lambda_0}\) is surjective of rank three, with kernel spanned by \(v_1=(X_0^2+Y_0^2,0)\) and \(v_2=(0,1)\). Then \(\kappa=X_0^2+Y_0^2\), and in \(R(F_0)_{24}\)

\[
\lambda_0\cdot A'\cdot\kappa\cdot\delta_0\cdot\delta_1=4\cdot X_0^4X_1^4X_2^4Y_0^4Y_1^4Y_2^4\ne0.
\]

The vanishing for linear vector fields in the first of the three checks also applies to \((F_0+R\cdot q_2\cdot q_{-2},R,2)\) with \(R=5\cdot(X_0^2+Y_0^2)\). Here \(F'=F_0\) and \(R\cdot\delta_1^2\cdot\lambda_0=0\) in the Fermat Jacobian ring. Indeed \(\delta_1^2\) kills the first two summands of \(\lambda_0\), and \(R\) kills the third since \((X_0^2+Y_0^2)\cdot(X_0^3\cdot Y_0-X_0\cdot Y_0^3)=X_0^5\cdot Y_0-X_0\cdot Y_0^5\). Thus \(\mu_{\lambda_0}\) and \(\kappa\) are unchanged.

### Proof of the paired-exchange theorem

*Proof of [@paired-exchange].* By the table of sectors, it remains to prove the assertion for \(e_\chi\) and \(H^4(X,\mathbb Q)[\chi]\). Throughout, \(A'=(X_0^2+Y_0^2)\cdot X_1Y_1X_2^2\in S_6^{[\chi\det]}\), with class \(\alpha_{A'}\in H^{3,1}(X)[\chi]\) on each member \(X\), and "the pairing" at a point of \(\mathcal I^\circ\) and a class with numerator \(\lambda\) and surjective \(\mu_\lambda\) is the number \(\operatorname{soc}_{R(F')}(\lambda\cdot A'\cdot\kappa\cdot\delta_0\cdot\delta_1)\) for a basis of \(\ker\mu_\lambda\).

*A rational class.* Let \(X_0=V(F_0)\). The finite diagonal group \(G_6=\mu_6^6/\Delta(\mu_6)\) acts by automorphisms of \(X_0\) fixing the hyperplane class, hence \(\mathbb Q\)-linearly on \(H^4(X_0,\mathbb Q)_{\mathrm{prim}}\). Under Griffiths's residue isomorphism, each reduced monomial \(Z_0^{a_0}\cdots Z_5^{a_5}\) (\(0\le a_j\le4\)) of degree \(6q\) spans a one-dimensional \(G_6\)-eigenspace \(V_\alpha\subset H^{4-q,q}(X_0,\mathbb C)_{\mathrm{prim}}\) with character \(\chi_\alpha(g)=\prod_{j=0}^5\zeta_j^{\alpha_j}\), where \(\alpha_j=a_j+1\in\{1,\ldots,5\}\) and \(\sum_{j=0}^5\alpha_j=6\cdot(q+1)\). These characters are pairwise distinct on \(G_6\), and \(H^{2,2}(X_0,\mathbb C)_{\mathrm{prim}}=\bigoplus_{\alpha\in I_{2,2}}V_\alpha\) for \(I_{2,2}=\{\alpha\in\{1,\ldots,5\}^6:\sum_j\alpha_j=18\}\). Complex conjugation \(\zeta_6\mapsto\zeta_6^{-1}\) generates \(\operatorname{Gal}(\mathbb Q(\zeta_6)/\mathbb Q)\) and sends \(\chi_\alpha\) to \(\chi_{\bar\alpha}\) with \(\bar\alpha_j=6-\alpha_j\), preserving \(I_{2,2}\). The sums \(\sum_{\alpha\in I_{2,2}}\chi_\alpha(g)^{-1}\) therefore lie in \(\mathbb Z\) for all \(g\in G_6\), and the projector

\[
\Pi_{2,2}=\frac1{|G_6|}\cdot\sum_{g\in G_6}\biggl(\sum_{\alpha\in I_{2,2}}\chi_\alpha(g)^{-1}\biggr)\cdot g^*\in\mathbb Q[G_6]
\]

maps \(H^4(X_0,\mathbb Q)_{\mathrm{prim}}\) onto \(H^{2,2}(X_0,\mathbb Q)_{\mathrm{prim}}\) and induces the projection \(H^4(X_0,\mathbb C)_{\mathrm{prim}}\to H^{2,2}(X_0,\mathbb C)_{\mathrm{prim}}\) after extending scalars. Taking \(H\)-invariants gives \(H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\otimes_{\mathbb Q}\mathbb C=H^{2,2}(X_0,\mathbb C)^H_{\mathrm{prim}}\simeq R(F_0)_{12}^{[\det]}\). Because surjectivity of \(\mu_\lambda\) and nonvanishing of the pairing are Zariski-open conditions on \(R(F_0)_{12}^{[\det]}\) witnessed by \(\lambda_0\), they hold for a rational class \(\gamma\in H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\) at \(p_0=(F_0,0,2)\).

*Algebraic representatives.* Let \(\mathbb B\subset\widetilde{\mathcal B}_H\) be a small ball around \(F_0=\pi_2(p_0)\). Let \(N_\gamma\subset\mathbb B\) be the locus on which the flat transport of \(\gamma\) stays of type \((2,2)\). As in the integration lemma of [§7.1](07-hodge-loci.md#71-invariant-sections-and-the-dimension-count), it is the zero set of a section of the bundle of the spaces \(H^{1,3}(X')^H\), of rank three, with derivative \(\mu_\gamma\). This derivative is surjective already on the tangent space of \(\mathcal K\). So, for \(\mathbb B\) small, \(N_\gamma\) is a connected submanifold of codimension three, and \(\pi_2^{-1}(N_\gamma)\) is a submanifold of \(\mathcal I\) that \(\pi_2\) maps submersively to \(N_\gamma\). The points of \(\pi_2^{-1}(N_\gamma)\cap\mathcal I^\circ\) at which \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\) and the pairing is nonzero form an open subset that contains \(p_0\). Shrink \(\mathbb B\) until every point of \(N_\gamma\) lies under such a point.

At every point of \(N_\gamma\) the class \(\gamma\) is an \(H\)-invariant rational Hodge class on a smooth \(H\)-invariant sextic. It is algebraic, so a positive multiple of it is the difference of the classes of two effective cycles of dimension two. As in the proof of the specialization lemma of §2.6, such pairs of cycles, with their integral multiplicities, are parametrized by countably many products of relative Hilbert schemes, projective over \(\widetilde{\mathcal B}_H\), each with finitely many irreducible components. Over \(\mathbb B\), the difference of the two classes is locally constant on each of them. Consider the connected components of their parts over \(\mathbb B\) on which this difference is a multiple of the transport of \(\gamma\), and intersect them with the irreducible components. This gives countably many analytic spaces, proper over \(\mathbb B\), whose images are closed analytic subsets of \(\mathbb B\) that lie in \(N_\gamma\) and cover it. By Baire's theorem one image contains a nonempty open subset of \(N_\gamma\). It is then all of \(N_\gamma\), a connected manifold.

So there are an integer \(m>0\), an irreducible component \(\mathcal M\) of one of these parameter spaces, and an open subset \(\mathcal M_\gamma\subset\mathcal M\) that maps onto \(N_\gamma\), such that the pairs of \(\mathcal M_\gamma\) have class \(m\cdot\gamma\). The image \(M\) of \(\mathcal M\) in \(\widetilde{\mathcal B}_H\) is an irreducible closed subvariety that contains \(N_\gamma\) and has its dimension. Replace \(\mathcal M\) by an irreducible subvariety through a general point of \(\mathcal M_\gamma\) that is generically finite over \(M\). At a general point of \(N_\gamma\) the variety \(M\) is smooth and coincides with \(N_\gamma\), and \(\mathcal M\to M\) is étale over it. So there are a point \(F'_2\in N_\gamma\) and a point \(m_2\in\mathcal M_\gamma\) over it such that, near \(m_2\), the map \(\mathcal M\to\widetilde{\mathcal B}_H\) is an isomorphism onto \(N_\gamma\) near \(F'_2\).

*A family of surfaces.* Let \(p_2\in\mathcal I^\circ\) be a point over \(F'_2\) at which \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\) and the pairing is nonzero. Let \(\mathcal T=\mathcal I^\circ\times_{\widetilde{\mathcal B}_H}\mathcal M\), formed with \(\pi_2\), and let \(\psi:\mathcal T\to\widetilde{\mathcal B}_H\) be induced by \(\pi_1\). Near \(t_2=(p_2,m_2)\) the variety \(\mathcal T\) is \(\pi_2^{-1}(N_\gamma)\), a submanifold of \(\mathcal I^\circ\) of codimension three. The map \(\psi\) is submersive at \(t_2\), because \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\). Near \(t_2\) its fiber \(Z\) through \(t_2\) is a smooth algebraic surface, and its map to \(\mathcal K^\circ\) is unramified, with tangent plane \(\ker\mu_\gamma\). The universal pairs of cycles, with the coefficients \(\pm1/m\), give a cycle \(\mathcal W\) over \(\mathcal T\) near \(t_2\) whose fibers have class \(\gamma\). By the two-form formula, for a basis \(v_1,v_2\) of \(\ker\mu_\gamma\) and the correspondence \(\Gamma\) of that formula,

\[
(\Gamma^*\alpha_{A'})(v_1,v_2)=c_0\cdot\operatorname{soc}_{R(F')}\bigl(\lambda\cdot A'\cdot\kappa\cdot\delta_0\cdot\delta_1\bigr)\ne0
\qquad\text{at }t_2 ,
\]

where \(\lambda\) is the numerator of \(\gamma\).

Let \(\mathcal T_0\) be the irreducible component of \(\mathcal T\) through \(t_2\). It dominates \(\widetilde{\mathcal B}_H\) with fibers of dimension two, and it carries the universal cycles and their intersections with the threefolds \(Y_s\). Complete \(\psi:\mathcal T_0\to\widetilde{\mathcal B}_H\) to a projective morphism, resolve its singularities, and restrict to a nonempty Zariski-open \(\mathcal U\subset\widetilde{\mathcal B}_H\) over which the result is smooth. After a finite étale cover \(B'\to\mathcal U\), this gives a smooth projective family of surfaces \(\overline{\mathcal Z}\to B'\), whose fibers may be disconnected, with a section through each component of each fiber and a relatively ample class \(\ell\). It also gives a relative correspondence \(\Gamma\in\operatorname{CH}^3(\overline{\mathcal Z}\times_{B'}\mathcal X_{B'})_{\mathbb Q}\), the closure of the one above. The classes \(\Gamma_{b'}^*\alpha_{A'}\) form a holomorphic section of the bundle of the spaces \(H^{2,0}(\overline Z_{b'})\). At the points \(b'\) over sextics near \(\psi(t_2)\), it restricts to a nonzero two-form on an open subset of \(\overline Z_{b'}\), by the display and the openness of nonvanishing. So \(\Gamma_{b'}^*\alpha_{A'}\ne0\) for general \(b'\).

*The sector.* On each component of \(\overline Z_{b'}\), with its point \(p\), let

\[
\pi_{\mathrm{prim}}=\Delta-[p]\times\overline Z_{b'}-\overline Z_{b'}\times[p]-\frac1{\ell^2}\cdot\ell\times\ell ,
\]

a symmetric correspondence that kills \(H^0\), \(H^4\) and \(\ell\), and fixes the rest of the cohomology. Put \(\Gamma'=e_\chi\circ\Gamma\circ\pi_{\mathrm{prim}}\). The odd cohomology of \(X_{b'}\) vanishes, and \(e_\chi\) kills \(h^2\) and \(H^{2k}(X_{b'})\) for \(k\ne2\). So \(\Gamma'_*\) vanishes outside \(H^2(\overline Z_{b'})_{\mathrm{prim}}\), the orthogonal complement of \(\ell\), and maps it into \(H^4(X_{b'})[\chi]\). The projector \(e_\chi\) is self-adjoint for the intersection form and fixes \(\alpha_{A'}\), and holomorphic two-forms are primitive. So \(\Gamma'^*\alpha_{A'}=\Gamma^*\alpha_{A'}\ne0\) for general \(b'\), and the spaces \(\Gamma'_*H^2(\overline Z_{b'},\mathbb Q)_{\mathrm{prim}}\) form a nonzero rational sub-variation of the pullback of \(H^4(\mathcal X/\mathcal B_H,\mathbb Q)[\chi]\) to \(B'\). The three finite results at \(F_0\) verify the hypotheses of [@weight-four-higgs], and \(B'\) dominates \(\mathcal B_H\). The sub-variation is therefore everything: for every \(b'\),

\[
\Gamma'_*H^2(\overline Z_{b'},\mathbb Q)_{\mathrm{prim}}=H^4(X_{b'},\mathbb Q)[\chi].
\]

*The projector.* Let \(D\subset X_{b'}\) be an \(H\)-stable divisor that contains the image of \(\Gamma_{b'}\). Then \(\Gamma'_{b'}\) is supported on \(\overline Z_{b'}\times D\). On \(H^2(\overline Z_{b'})_{\mathrm{prim}}\) the intersection form has the signs \((+,-,+)\) on the types \((2,0)\), \((1,1)\), \((0,2)\). On \(H^4(X_{b'})_{\mathrm{prim}}\) it has the signs \((-,+,-)\) on the types \((3,1)\), \((2,2)\), \((1,3)\). The map \(\Gamma'_*\) raises both Hodge indices by one, so \(-{}^t\Gamma'_*\) is the adjoint of \(\Gamma'_*\) for the two positive definite Hodge metrics. Consequently \(\Gamma'\circ{}^t\Gamma'\) is invertible on \(H^4(X_{b'},\mathbb Q)[\chi]\), and it is zero on the other degrees and sectors of \(H^*(X_{b'},\mathbb Q)\). A polynomial in it without constant term has the class of \(e_\chi\), and it is a rational cycle supported on \(D\times D\).

This holds for every member in \(\mathcal U\). Since \(e_\chi\) is a relative algebraic correspondence over the connected family \(\mathcal B_H\), [@projector-specialization] extends the supported representative to every smooth member. ∎

Although the rational Hodge class \(\gamma\) is produced directly at \(F_0\) without a density argument, moving it along \(N_\gamma\) still uses the Hodge conjecture on the nearby smooth fourfolds \(X'\) and Baire's theorem on relative Hilbert schemes.

::: example fermat-paired-exchange An explicit cycle at the Fermat member

Let \(r=2^{1/3}\) and let \(w=e^{\pi i/6}\) be a primitive twelfth root of unity (so \(w^6=-1\), \(w^3=i\), and \(w^4-w^2+1=0\)). On \(X_0=V(F_0)\), consider the Aoki–Shioda surface ([Braun–Fortin–Lopez Garcia–Villaflor Loyola, §2.2](https://arxiv.org/abs/2401.00470)) and two Fermat planes

\[
\begin{aligned}
S_{\mathrm{AS}}&=V\bigl(X_2^2-r\cdot X_0Y_2,\;Y_0^3-i\cdot(X_0^3+Y_2^3),\;X_1-w\cdot Y_1\bigr),\\
\Pi_1&=V\bigl(X_0-w\cdot X_2,\;X_1-w\cdot Y_1,\;Y_0-w\cdot Y_2\bigr),\\
\Pi_2&=V\bigl(X_0-w\cdot Y_0,\;X_1-w\cdot Y_2,\;X_2-w\cdot Y_1\bigr),
\end{aligned}
\]

each cut out as a complete intersection \(f_1=f_2=f_3=0\) in a decomposition \(F_0=f_1\cdot g_1+f_2\cdot g_2+f_3\cdot g_3\). Set \(\gamma=[S_{\mathrm{AS}}]^H_{\mathrm{prim}}+[\Pi_1]^H_{\mathrm{prim}}+[\Pi_2]^H_{\mathrm{prim}}\in H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\). By [Villaflor Loyola, Theorem 1](https://arxiv.org/abs/1812.03964), the \(H\)-invariant primitive class of each surface is represented in \(R(F_0)_{12}^{[\det]}\) by a nonzero scalar multiple (\(c_{\mathrm{AS}},c_{\Pi_1},c_{\Pi_2}\in\mathbb C^\times\)) of the \(\det\)-projection \(e_{\det}=\frac1{|H|}\cdot\sum_{g\in H}\det(g)\cdot g^*\) applied to \(\det(\partial(f_1,g_1,f_2,g_2,f_3,g_3)/\partial(Z_0,\ldots,Z_5))\). In the basis \((e_1,e_2,e_3)\) of \(R(F_0)_{18}^{[\det]}\) and \((X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2;\,\partial_s)\) of \(T_{(0,2)}\mathcal K\), the three surfaces decouple across the three rows of \(\mu_\gamma\)—\(\Pi_2\) in \(e_1\), \(\Pi_1\) in \(e_2\), and \(S_{\mathrm{AS}}\) in \(e_3\)—with matrix

\[
\begin{pmatrix}
0 & 0 & -648\cdot c_{\Pi_2}\cdot w^2 & -648\cdot c_{\Pi_2}\cdot(w^2-1) & 0\\
0 & 0 & -162\cdot c_{\Pi_1}\cdot w^2 & 162\cdot c_{\Pi_1}\cdot w^2 & 0\\
0 & 486\cdot c_{\mathrm{AS}}\cdot r\cdot(2w^2-1) & 0 & 0 & 0
\end{pmatrix}.
\]

Since \((2w^2-1)^2=-3\), the map \(\mu_\gamma\) has rank three and kernel \(\langle(X_0^2+Y_0^2,0),(0,1)\rangle\) for any nonzero \(c_{\mathrm{AS}},c_{\Pi_1},c_{\Pi_2}\). Taking \(\kappa=X_0^2+Y_0^2\), only \(\Pi_1\) contributes to the pairing on \(A'=(X_0^2+Y_0^2)\cdot X_1Y_1X_2^2\), giving \(\operatorname{soc}_{R(F_0)}(\lambda_\gamma\cdot A'\cdot\kappa\cdot\delta_0\cdot\delta_1)=-216\cdot c_{\Pi_1}\cdot w^2\ne0\) (and \(-216\cdot c_{\Pi_1}\ne0\) on \(X_1Y_1X_2^4\)), independently of the relative proportionality constants. This realizes the seed class \(\gamma\) explicitly by algebraic cycles at \(F_0\); the Hodge conjecture is still needed to lift its flat transport to algebraic cycles across \(N_\gamma\).

:::

### The divisor swept out by Pfaffian curves

For a general member of the paired-exchange family one can specify a support for the projector by equations. We give a second construction of the correspondence, using [@pfaffian-curves]. The parameter surface now consists of presentations of the **same** fourfold.

Put \(z=(X_0^2+Y_0^2,X_1^2+Y_1^2,X_2^2,Y_2^2)\), \(p_i=X_i\cdot Y_i\) and \(p=(p_0,p_1,p_2)^{\mathsf T}\). The invariant sextics are cubics in \(z\) plus linear forms in \(z\) times the products \(p_i\cdot p_j\), omitting \(p_2^2=z_2\cdot z_3\). These give \(20+20\) independent coefficients. Let \(N\) be a three by three matrix of linear forms in \(z\) and \(R\) another linear form. With \(c,s\in\mathbb G_m\), write
\[
 F=c\cdot\det N+p^{\mathsf T}\cdot N\cdot p+q_s\cdot q_{-s}\cdot R .
\]
Let \(J(p)\) be the alternating matrix with upper entries \(p_2,-p_1,p_0\) in lexicographic order. Start with
\[
 \begin{pmatrix}
 c\cdot J(p)&c\cdot N\\
 -c\cdot N^{\mathsf T}&-J(p)
 \end{pmatrix}
\]
and scale the final row and column by \(-1/c^2\) to obtain \(M\). Pfaffian expansion gives \(F=\operatorname{Pf}M+q_s\cdot Q\) with \(Q=q_{-s}\cdot R\).

For fixed \(F\) take the open set of presentations where the differential to the forty coefficients is onto and the locus
\[
 Z_b=\{q_s=0,\ \operatorname{rank}M_{\{1,\ldots,5\}}\le 2\}\subset X
\]
has dimension at most one. Here \(b\) denotes the presentation and the submatrix is the leading principal block. This open set is a smooth surface when nonempty. Denote by \(D_F\) the union of the divisorial components of the closure of the swept locus and their \(H\)-translates.

::: proposition pfaffian-support A divisor on the given fourfold

There is a Zariski open neighborhood of the smooth diagonal members in this family on which
\[
 H^{3,1}(X)[\chi]\ \text{is supported on}\ D_F .
\]
The same conclusion holds for **every** member over a number field reducing to a smooth diagonal member at a place above five. In particular one can form the supporting locus directly over the given fourfold, without taking limits of divisors on other fourfolds.

:::

*Proof.* We span the conjugate \(33\)-space using the values and one vertical derivative of the trace in §6.3. Each component of the surface contributes by the span assertion there. A component of the incidence projecting to codimension at least two in \(X\) contributes zero in these types by coniveau. Thus the indicated divisorial components suffice.

**The divided trace.** Use \(\Theta/5\), which has integral coefficients in the universal variables. Indeed, writing \(C=dM\cdot P\), the expansion in §6.3 gives
\[
 f^3\cdot\operatorname{Tr}\big((dM\wedge dP)^3\big)
 =3\cdot\operatorname{Tr}(C^5)\wedge df .
\]
In the trace on the right, cyclic rotation groups the terms in fives with positive sign. Constant index tuples give zero. Reduction modulo five and cancellation of the nonzero polynomial \(f^3\) prove divisibility. Dividing before reduction retains information in characteristic five.

Take \(c=4,\ s=2,\ R=2z_0+2z_1+3z_2+4z_3\) and the following coefficient vectors for \(N\) over \(\mathbb F_5\).
\[
 \begin{pmatrix}
 (0,3,2,1)&(4,1,2,4)&(2,0,3,1)\\
 (1,4,3,1)&(3,0,2,1)&(0,2,2,4)\\
 (3,0,2,4)&(0,3,3,1)&(4,4,1,3)
 \end{pmatrix}.
\]
Expand \(F\) in the forty monomials above using \(p_2^2=z_2\cdot z_3\) and \(\delta_i^2=z_i^2-4p_i^2\) for \(i=0,1\). Since \(X_i^6+Y_i^6=z_i^3-3\cdot z_i\cdot p_i^2\) for the same two indices, the result is diagonal with coefficients \((1,1,1,1,1,2)\) in the order \(X_0,X_1,X_2,Y_0,Y_1,Y_2\). The differential has columns
\[
 \det N,\qquad z_k\cdot(c\cdot\operatorname{cof}_{ij}(N)+p_i\cdot p_j),\qquad
 z_k\cdot q_s\cdot q_{-s},\qquad -2\cdot s\cdot R\cdot\delta_1^2
\]
for \(c\), the coefficients of \(N_{ij}\), those of \(R\) and \(s\), respectively. Deleting the columns for \(R_1=[z_1]R\) and \(s\) leaves a matrix of rank forty. On the three-space
\[
 Y_1=X_0+3X_1+4X_2+3Y_0,\qquad Y_2=4X_0+4X_2
\]
multiply the quadric by the \(120\) monomials of degree seven and each of the five quartic Pfaffians by the \(56\) monomials of degree five. The resulting \(400\) rows have rank \(220=\binom{12}{3}\) in degree nine. Thus \(Z_b\) misses this three-space and has dimension at most one.

**The two rows.** Use \(R_1,s\) in that order as local coordinates on the presentation surface. Form the coefficient of the divided trace and its derivative in \(s\) at fixed \(F,R_1\), projecting both numerators to \(\chi\cdot\det\). In the diagonal Jacobian ring retain exponents \(0\le e_i\le4\). Take one representative per exchange orbit, even in each pair and odd in the \(Y\)-block. Group the resulting \(33\) columns by
\[
 (e_0+e_3,\ e_1+e_4,\ e_2,\ e_5\bmod 6),\qquad (e_3,e_4\bmod 2),
\]
with each modulus applying throughout its tuple. Use the lexicographically least exponent tuple in each orbit and sum the four exchanged coefficients, including repetitions. Order the columns lexicographically and the groups by their first column. There are \(25\) singleton columns, all nonzero, and four pairs with determinants \(4,4,3,2\) modulo five.

Lift the sample point arbitrarily and solve the two linear systems for the normalized tangent vectors. Choose a second point congruent modulo \(25\) to the first plus five times its normalized \(s\)-tangent. This keeps \(F,R_1\) fixed modulo \(25\). Recompute both vectors at the second point. Evaluate the ordinary trace modulo \(125\) at the two points, divide by five, then divide the difference by five to recover the derivative modulo five. Regularity of the divided trace and the normalized vectors at the sample makes the result independent of these choices. To extract \(x^e\) from either degree-eighteen row, sum its values against \(x^{4\mathbf1-e}\) on \(\mathbb F_5^6\). The total degree is \(24\), so all six exponents must equal four for the sum to survive. The [Pfaffian calculation](../scripts/verify_pfaffian.py) reproduces these tests.

These weights describe the action of independent sixth roots on the first two pairs and the last two individual coordinates, with independent signs on \(Y_0,Y_1\), up to the common volume character. The action preserves the diagonal equation and commutes with the numerator projection. Indeed conjugating either exchange by a sign only adds a paired sign. Character orthogonality now shows that the translates of the two rows span all \(33\) dimensions.

To see these translates inside the same construction, let a diagonal substitution scale \(p\) by a diagonal matrix \(L\) and send \(z\) to \(z'\). Put \(\Delta=\det L\). Replace \(N\) by \(L\cdot N(z')\cdot L\) and \(c\) by \(c/\Delta^2\). The substituted \(q_{\pm s}\) are a common scalar times \(q_{\pm s'}\), so absorb the square of this scalar into \(R(z')\). This gives an invertible transformation of presentations. The normalized alternating matrix differs from the substituted one by a constant diagonal congruence of determinant one. Indeed \(L\cdot J(Lp)\cdot L=\Delta\cdot J(p)\), so before last-coordinate normalization the congruence has blocks \(\Delta^{-3/2}\cdot L,\Delta^{-1/2}\cdot L\), and normalization multiplies its last entry by \(\Delta^4\). Hence the leading rank condition is preserved and the trace transforms by pullback. The coordinate change on the two motions is a constant rescaling.

Finally the same substitutions over the algebraic closure take the sample equation to any smooth invariant diagonal sextic. The incidence of finitely many presentations over a common sextic is smooth over the coefficient space at this tuple by the forty-column test. The dimension bound on the curves is open by properness. The rank condition on the two rows at all these points together is open as well. The degree-eighteen Jacobian quotient has constant rank by the Koszul resolution, and the character projection is defined over \(\mathbb Z_{(5)}\). The image of the resulting smooth open is open, contains the diagonal locus in characteristic five and contains its characteristic-zero diagonal lifts. Equivalently, at any given lift one may lift the presentations simultaneously by the invertible minors. Nonemptiness of this open fiber persists over \(\mathbb C\). This proves [@pfaffian-support]. ∎

### The universal Pfaffian divisor

In each presentation impose \(q_s=0\) and rank at most two on the leading five by five block of \(M\). These equations imply \(F=0\). In the product of the presentation space with \(\mathbb P^5\) they have just one component of codimension four, which is rational, and no component of smaller codimension. Indeed work first where \(p_2\cdot\delta_1\ne0\). Using the first two indices as a pivot, the vanishing of the remaining alternating Schur complement gives
\[
 p^{\mathsf T}\cdot N_{\bullet 0}=p^{\mathsf T}\cdot N_{\bullet 1}=0,\qquad
 c\cdot(N_{00}\cdot N_{11}-N_{01}\cdot N_{10})+p_2^2=0 .
\]
Together with the quadric these solve successively for \(s\), the coefficients of \(z_2\) in \(N_{20},N_{21}\), and \(c\).

Here are the boundary checks. The locus \(z=0\) already has codimension four and \(q_s\) cuts it properly. At \(p=0,\ z\ne0\) the quadric cuts each coordinate plane properly and the first two columns of \(N(z)\) must be dependent. Where \(p,z\) are both nonzero, use any nonzero pivot of \(c\cdot J(p)\). The first two columns of \(N(z)\) vary freely. The rank condition puts both in the image of \(J(p)\), then imposes one determinant equation on their four free coordinates. This gives codimension three over every such point. The excluded locus \(p_2\cdot\delta_1=0\) cuts the irreducible quadric family \(q_s=0\) properly.

Take a general \(F\) and a smooth open surface \(B\) in a component of its space of presentations where the trace test holds. After shrinking, the incidence has codimension at least three in \(X\times B\) by the dimension bound. The Pfaffian criterion supplies a contributing component even after shrinking, so one obtains a family of curves. Close the component over a smooth projective completion \(\bar B\). For an appropriate choice of the component its projection to \(X\), together with its \(H\)-translates, supports the whole \(\chi\)-sector.

Indeed one can spread the completions and component cycles over a generically finite dominant base change of the coefficient space and shrink to a smooth family. The components at the geometric generic point and a resolution of the completion are defined over a finite extension. At least one projected correspondence has nonzero image on the primitive second cohomology of the surface. As in the sector and projector steps above, [@weight-four-higgs] makes its image the whole sector, and composition with the transpose gives the supported projector.

Consequently the rational chart above maps dominantly to an irreducible divisor in the universal fourfold over the forty coefficients. Its image has dimension at most \(43\), and a general fiber of the image over the coefficients has dimension at least three since a subset of codimension two in \(X\) cannot support a nonzero \((3,1)\) class. The image closure is \(H\)-stable. An exchange replaces \(s\) by \(-s\), while negating all \(Y_i\) negates \(p\) and preserves the three displayed equations. [@projector-specialization] again gives [@paired-exchange] for every smooth member. At a special member one specializes the correspondence. The equations for a general fiber need not retain the same dimensions there.

::: example quadric-contact A quadric-contact sextic

Consider

\[
F=\sum_{i=0}^2\bigl(X_i^6+Y_i^6\bigr)
+5\cdot(X_0^2+Y_0^2)\cdot\bigl(X_0^2Y_0^2+X_1^2Y_1^2+X_1X_2Y_1Y_2+X_2^2Y_2^2\bigr)
+\tfrac57\cdot X_0X_1Y_0Y_1\cdot\bigl(X_2^2+2Y_2^2\bigr).
\]

Every term is invariant under \(H\), and modulo \(5\) the equation reduces to the smooth Fermat sextic \(F_0\). Hence \(X=V(F)\) is smooth and \(H^4(X,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X,\mathbb Q)\). By [Chapter 1](01-support-and-certificates.md) and the [pole-order reduction of §2.5](02-geometric-support.md#25-from-divisor-support-to-every-pole-order), every \(Y\)-odd numerator admits a rational certificate at every positive pole order. In particular, at \(q=1\) the numerator \(A=X_0^3Y_0^3\) is invariant under both exchanges and even in each pair \((X_i,Y_i)\), so its residue lies in \(H^{3,1}(X)[\chi]\). [@pfaffian-support] supports this residue on \(D_F\). Thus a reduced equation cutting out that divisor on \(X\) suffices as denominator by [@prescribed-support]. Such an equation exists by the Lefschetz theorem on the Picard group and projective normality. The construction specifies the locus by incidence, leaving the elimination to obtain an equation.

:::

## 13.5 Weierstrass pencils, moving curves, and singular-pencil specialization

The moving-curve and supported-projector mechanism also applies to pencils of Calabi–Yau Weierstrass threefolds over \(\mathbb P^1_a\times\mathbb P^1_s\) carrying an involution \(\beta\) that negates the holomorphic three-form, and extends across pencils whose every member is singular.

On \(B=\mathbb P^1_a\times\mathbb P^1_s\) with \(L=-K_B=\mathcal O(2,2)\), consider a smooth Weierstrass threefold \(W\subset\mathbb P(\mathcal O_B\oplus L^{-2}\oplus L^{-3})\),
\[
Y^2Z=X^3+P(a,s)\cdot XZ^2+Q(a,s)\cdot Z^3,
\qquad
P\in H^0(B,\mathcal O(8,8)),\quad Q\in H^0(B,\mathcal O(12,12)).
\]
For general \(P,Q\) the discriminant \(\Delta=4\cdot P^3+27\cdot Q^2=0\) has \(192\) cusps at \(P=Q=0\), giving \(\chi(W)=-60\cdot c_1(B)^2=-480\), \(h^{1,1}(W)=3\), \(h^{2,1}(W)=243\), and \(b_3(W)=488\). Let \(\iota(a,s,X,Y)=(a,s,X,-Y)\) be the fiber inversion and restrict to the \(\beta\)-even subfamily where \(P\) and \(Q\) are invariant under \((a,s)\mapsto(-a,-s)\) (\(\dim H^0(\mathcal O(8,8))^{\mathrm{even}}=41\), \(\dim H^0(\mathcal O(12,12))^{\mathrm{even}}=85\)), equipped with the commuting involution
\[
\beta(a,s,X,Y)=(-a,-s,X,-Y).
\]
On \(W\), \(\iota\) acts by \(+1\) on all even cohomology \(H^{2k}(W)\) and by \(-1\) on all of \(H^3(W)\). Meanwhile \(\beta\) negates the holomorphic three-form \(\omega_W=da\wedge ds\wedge dX/(2\cdot Y)\) and fixes exactly \(4\times 4=16\) isolated points (the four two-torsion points in each smooth fiber over \((a,s)\in\{0,\infty\}^2\)). By the topological Lefschetz fixed-point formula, \(\operatorname{Tr}(\beta\mid H^3(W))=(1+3+3+1)-16=-8\), so the \((\beta=+1,\iota=-1)\) eigenspace
\[
H^3(W,\mathbb Q)^{\beta=+1}
\]
has dimension \(240\) and pure level-one Hodge type \((0,120,120,0)\) (matching the \(40+84-4=120\) \(\beta\)-odd deformations of \((P,Q)\) modulo odd automorphisms of \(\mathbb P^1\times\mathbb P^1\)).

If the given pencil lies entirely in the discriminant, the support calculation for smooth Weierstrass members cannot be applied to its fibers. [@relative-support] would require support on smooth models of the actual fibers. Here we instead specialize a correspondence on a smooth open of the total space.

::: theorem weierstrass-pencil Support for a possibly singular Weierstrass pencil

Let \(\mathcal W_0\to\mathbb P^1_\lambda\) be a pencil of \(\beta\)-even Weierstrass threefolds over \(\mathbb P^1_a\times\mathbb P^1_s\) whose total space \(\mathcal W_0\) is reduced and irreducible with a nonempty smooth locus \(U_0=\mathcal W_0^{\mathrm{sm}}\), even if every individual fiber \(W_\lambda\) is singular. Let \(\widetilde W_0\) be a \(\langle\beta,\iota\rangle\)-equivariant smooth projective resolution of \(\mathcal W_0\) isomorphic to \(\mathcal W_0\) over \(U_0\). Then
\[
H^4(\widetilde W_0,\mathbb Q)^{\beta=+1,\,\iota=-1}\subseteq N^1_{\text{a}}H^4(\widetilde W_0,\mathbb Q).
\]

:::

*Proof.* We construct a supported projector over the smooth part of the universal family. To specialize it we first turn the fiberwise identity into an identity on a relative product.

**Moving curves and Gorenstein socle duality.** On the universal \(\beta\)-even family write
\[
Q=c^2+e\cdot f-h^3-P\cdot h
\]
with \(h\in H^0(\mathcal O(4,4))^{\mathrm{even}}\) (\(\dim 13\)), \(e,f\in H^0(\mathcal O(6,6))^{\mathrm{even}}\) (\(\dim 25\) each), and \(c\in H^0(\mathcal O(6,6))^{\mathrm{odd}}\) (\(\dim 24\)). On \(W\), the curve \(C=\{e=0,\;X=h,\;Y=c\}\) is \(\beta\)-invariant. Removing the one-dimensional scaling \((e,f)\mapsto(\mu e,\mu^{-1}f)\) leaves \(13+25+25+24-1=86\) parameters mapping to the \(85\)-dimensional space \(H^0(\mathcal O(12,12))^{\mathrm{even}}\).

In the three-dimensional Gorenstein diagonal section ring \(R=\bigoplus_{d\ge0}H^0(B,\mathcal O(d,d))\) (with canonical module \(R(-2)\)), a generic regular sequence \((e,f,c)\) of bidegrees \((6,6,6)\) and parities \((\mathrm{even},\mathrm{even},\mathrm{odd})\) yields an Artinian Gorenstein quotient \(A=R/(e,f,c)\) whose one-dimensional socle \(A_{16}^{\mathrm{odd}}\) has odd parity. Socle duality identifies \(A_{12}^{\mathrm{even}}\simeq(A_4^{\mathrm{odd}})^\vee\) of dimension \(12\), and the differential \(dQ\bmod(e,f,c)\) is multiplication by \(-(3h^2+P):R_4^{\mathrm{even}}\to A_{12}^{\mathrm{even}}\). We verify rank \(12\) by one minor.

On the affine chart with coordinates \(a,s\) take
\[
e=1+a^6s^6,\qquad f=a^6+s^6,\qquad c=a^4s^3\cdot(1+as),\qquad h=0,\qquad P=a^6+s^2.
\]
Homogenize each entry to its prescribed bidegree. The common zeros of \(e,f\) lie in the torus and have \((as)^6=-1\), so \(c\) misses them. In \(R_{12}^{\mathrm{even}}\) form the coefficient columns of
\[
eR_6^{\mathrm{even}},\quad fR_6^{\mathrm{even}},\quad cR_6^{\mathrm{odd}},\quad PR_4^{\mathrm{even}}.
\]
Use the monomials \(a^is^j\), \(0\le i,j\le d\), of the indicated parity in each \(R_d\), in increasing lexicographic order of \((i,j)\). Omitting the two columns \(f\cdot a^6s^6\) and \(P\cdot a^4\) gives an \(85\times85\) matrix of determinant \(4\). Thus the last block surjects modulo the first three.

This proves dominance over the universal \(\beta\)-even base \(\mathcal B\) and gives a one-dimensional vertical curve family over generic \((P,Q)\in\mathcal U\) with nonzero first-order motion \(L=\dot h\in R_4^{\mathrm{even}}\setminus\{0\}\).

Pairing the normal velocity of \(C\) with an odd perturbation \(B\in H^0(\mathcal O(12,12))^{\mathrm{odd}}\) of \(Q\) (representing a class in \(H^{2,1}(W)^{\beta=+1}\) via \(\iota_{\kappa_B}\omega_W\)) computes the Čech residue along \(\{c\ne0\}\cap\{f\ne0\}\) of \(-\frac{L\cdot B}{2\cdot c\cdot f}\cdot\sigma_C\), where \(\sigma_C=\operatorname{Res}_{e=0}(da\wedge ds/e)\in H^0(C,\omega_C)\), which equals the socle trace of \(L\cdot B\in A_{16}^{\mathrm{odd}}\). By Gorenstein socle nondegeneracy on \(A_4^{\mathrm{even}}\times A_{12}^{\mathrm{odd}}\to A_{16}^{\mathrm{odd}}\), there exists \(B\) making this normal-function pairing nonzero.

**Picard–Lefschetz irreducibility and supported projector.** Write \(\mathcal U\subset\mathcal B\) for the smooth locus. The discriminant in \(\mathcal B\) has two types of codimension-one components. At each of the four corners \(b\) of the base, the first derivatives of the even coefficients vanish. The singularity condition there is \(P(b)=-3X^2,\ Q(b)=2X^3\) for some \(X\), giving the irreducible hypersurface \(4\cdot P(b)^3+27\cdot Q(b)^2=0\). The remaining component parametrizes a free pair of conjugate nodes \(\{x,\beta(x)\}\) at a general point. In the chart \(Z=1\) its incidence over \(\{Y=0\}\setminus\operatorname{Fix}(\beta)\) has affine fibers cut out by the value and first derivative conditions on \(P,Q\). At a free orbit the even sections supply arbitrary second jets at one point by interpolation at the two distinct base points followed by averaging. Thus the Hessian is generically nonsingular.

At a corner node, \(\beta\) acts on the local coordinates \((a,s,\tilde X,Y)\) as \(\operatorname{diag}(-1,-1,+1,-1)\) of determinant \(-1\), so \(\beta_*(\delta_{\mathrm{corner}})=-\delta_{\mathrm{corner}}\) is orthogonal to \(H^3(W)^{\beta=+1}\) and its Picard–Lefschetz reflection acts trivially on the signed sector. A free pair of nodes yields a single conjugacy class of symplectic transvections \(\gamma\mapsto\gamma-\frac12\cdot\langle\gamma,\delta_+\rangle\cdot\delta_+\) along \(\delta_+=\delta_x+\delta_{\beta(x)}\in H^3(W)^{\beta=+1}\).

To compute the invariant cycles, compactify the family by the linear system
\[
 t\cdot(Y^2Z-X^3)-P\cdot XZ^2-Q\cdot Z^3=0
\]
on the projective plane bundle over \(B\). Its base locus is supported on the section \(X=Z=0\). In local coordinates \(Y=1,\ w=Z-X^3\) its ideal is
\[
 (w,XZ^2,Z^3)=(w,X^7),
\]
since the two even coefficient spaces are basepoint-free. Blow up the reduced section. The transformed system has no base points on the \(w\)-chart and has ideal \((w/X,X^6)\) on the \(X\)-chart. Repeating gives a basepoint-free system after seven blowups, all centered on copies of \(B\). Each blowup leaves the members with \(t\ne0\) unchanged because the center is Cartier on them.

The resolved incidence is a projective bundle over this iterated blowup. Its \(H^3\) vanishes by the projective bundle and blowup formulas, since \(H^1(B)=H^3(B)=0\). Deligne's invariant-cycle theorem now gives \((H^3(W,\mathbb Q)^{\beta=+1})^{\pi_1(\mathcal U)}=0\). The meridians around the discriminant components generate monodromy, so the translates of \(\delta_+\) span the signed sector, their common orthogonal being the invariant space. Any nonzero invariant subspace pairs nontrivially with one translate, hence contains it by the transvection formula. It then contains all translates. This proves irreducibility.

Complete and normalize the parameter curves over a dense open of \(\mathcal U\), taking all components. Their moving-curve correspondence, projected to the signed sector, has nonzero image by the normal pairing. This image is a sub-local system, hence fills all \(240\) dimensions by irreducibility. Here shrinking the base preserves the monodromy image. The signed projector is self-adjoint, acts only in degree three and has primitive image since \(H^5(W)=0\). Apply [@curve-projector] in this family, using the constant characteristic polynomial of the correspondence composed with its transpose. This gives a relative cycle representing the signed projector over that open. Take its closure
\[
 \Gamma_{\mathcal U}\in\operatorname{CH}^3(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U})_{\mathbb Q},
\]
supported on \(\mathcal D_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\) for the closure \(\mathcal D_{\mathcal U}\) of the swept divisor and its translates. Its class agrees fiberwise with the projector throughout \(\mathcal U\) by flatness of the cohomology classes.

**Leray collapse on the universal fiber square.** Projecting the relative fiber square \(\pi^{(2)}:\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\to\mathcal U\) onto the \((\beta=+1,\iota=-1)^{\otimes2}\) eigenspace kills every Künneth summand \(R^a\pi_*\mathbb Q\otimes R^b\pi_*\mathbb Q\) except \((a,b)=(3,3)\), because \(\iota=+1\) on all even cohomology of \(W\). The doubly projected higher direct images therefore vanish outside degree \(6\), so the Leray spectral sequence collapses to \(H^6(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U},\mathbb Q)^{\mathrm{signed}}\cong H^0(\mathcal U,(R^6\pi^{(2)}_*\mathbb Q)^{\mathrm{signed}})\). Since \([\Delta_{\mathcal W_{\mathcal U}/\mathcal U}-\Gamma_{\mathcal U}]^{\mathrm{signed}}\) vanishes fiberwise, it vanishes globally on \(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\).

**Specializing the projector.** Work over a dense affine open \(A\subset\mathbb P^1_\lambda\) where the coefficients of the pencil are regular. Deform \(\mathcal W_0\) in one general direction in the \(\beta\)-even coefficient space, with parameter \(\tau\in\Delta=\mathbb A^1\). Choose the direction so that the generic point of \(A\times\Delta\) maps into the open of smooth members where the swept divisor is proper. Let \(\mathcal Y\to A\times\Delta\) denote the resulting family. Let \(V\subset A\times\Delta^*\) be the inverse image of that open away from \(\tau=0\). The closure of \((A\times\Delta^*)\setminus V\) meets \(\tau=0\) in only finitely many points. Remove its inverse image and \(\operatorname{Sing}(\mathcal W_0)\) (in the central fiber) to obtain a smooth open \(U_{\mathrm{sm}}\subset\mathcal Y\) whose \(\tau\ne0\) slice is the smooth family \(\mathcal Y_V\to V\) and whose \(\tau=0\) slice is a nonempty smooth open \(U_0^\circ\subset U_0\).

On \(\mathcal Y_V\times_{\Delta^*}\mathcal Y_V\), pushing \([\Delta_{\mathcal Y_V/V}-\Gamma_V]^{\mathrm{signed}}=0\) forward along the closed codimension-one diagonal \(\iota_\lambda:\mathcal Y_V\times_V\mathcal Y_V\hookrightarrow\mathcal Y_V\times_{\Delta^*}\mathcal Y_V\) (imposing \(\lambda_1=\lambda_2\)) gives the degree-eight identity \([\Delta_{\mathcal Y_V/\Delta^*}-(\iota_\lambda)_*\Gamma_V]^{\mathrm{signed}}=0\) in \(H^8(\mathcal Y_V\times_{\Delta^*}\mathcal Y_V,\mathbb Q)\).

Let \(\overline{\mathcal D}\subset U_{\mathrm{sm}}\) be the Zariski closure of the \(\langle\beta,\iota\rangle\)-stable swept divisor \(\mathcal D_V\); no component of \(\overline{\mathcal D}\) lies in \(\tau=0\), so \(\mathcal D_0=\overline{\mathcal D}\cap U_0^\circ\) is a proper closed subset of \(U_0^\circ\).

On the smooth ninefold \(\mathcal M=(U_{\mathrm{sm}}\setminus\overline{\mathcal D})\times_\Delta U_{\mathrm{sm}}\) with smooth principal central fiber \(i:M_0=(U_0^\circ\setminus\mathcal D_0)\times U_0^\circ\hookrightarrow\mathcal M\) and open complement \(j:\mathcal M^*\hookrightarrow\mathcal M\), the cycle \((\iota_\lambda)_*\Gamma_V\) misses \(\mathcal M^*\), so \(j^*([\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}})=0\). Exactness of \(H^6(M_0,\mathbb Q)\xrightarrow{i_*}H^8(\mathcal M,\mathbb Q)\xrightarrow{j^*}H^8(\mathcal M^*,\mathbb Q)\) writes \([\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}}=i_*\eta\). Because \(M_0=\{\tau=0\}\) is globally principal in \(\mathcal M\), its normal line bundle \(N_{M_0/\mathcal M}\cong\mathcal O_{M_0}\) is trivial, so the self-intersection formula gives
\[
[\Delta_{U_0^\circ}]^{\mathrm{signed}}=i^*[\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}}=i^*i_*\eta=c_1(N_{M_0/\mathcal M})\smile\eta=0
\qquad\text{in }H^8\bigl((U_0^\circ\setminus\mathcal D_0)\times U_0^\circ,\mathbb Q\bigr).
\]

To pass to the smooth projective resolution \(\widetilde W_0\), choose a \(\langle\beta,\iota\rangle\)-invariant ample hyperplane section \(H_{\mathrm{amp}}\subset\widetilde W_0\) and set \(U_0''=(U_0^\circ\setminus\mathcal D_0)\setminus H_{\mathrm{amp}}\subset U_0^\circ\subset\widetilde W_0\). Let \(K_1''=\ker(H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\to H^4(U_0'',\mathbb Q)^{\mathrm{signed}})\) and \(K_2=\ker(H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\to H^4(U_0^\circ,\mathbb Q)^{\mathrm{signed}})\). Because \(U_0''\) misses \(H_{\mathrm{amp}}\), \(K_1''\) contains \(L\cdot H^2(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\), so its orthogonal complement \((K_1'')^\perp=\operatorname{im}(H^4_c(U_0'',\mathbb Q)\to H^4(\widetilde W_0,\mathbb Q))^{\mathrm{signed}}\) is a rational sub-Hodge structure of the primitive cohomology \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\).

Pairing \(H^4_c(U_0'')^{\mathrm{signed}}\otimes H^4_c(U_0^\circ)^{\mathrm{signed}}\) against \([\Delta_{U_0^\circ}]^{\mathrm{signed}}=0\) on \(U_0''\times U_0^\circ\) forces \((K_1'')^\perp\perp K_2^\perp\supseteq(K_1'')^\perp\). By the Hodge–Riemann bilinear relations on \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)\)—which are strictly definite on each individual \((p,q)\) component—no nonzero rational sub-Hodge structure of \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)\) can be isotropic. Hence \((K_1'')^\perp=0\), so \(K_1''=H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\subseteq N^1_{\text{a}}H^4(\widetilde W_0,\mathbb Q)\). ∎

### Twisted divergence for Weierstrass equations

Over a field \(k\) of characteristic zero, give \(x_0,x_1,s_1,X,s_0\) the respective bidegrees \((1,0),(1,0),(0,1),(4,4),(0,1)\). Parity refers to simultaneous negation of \(x_1,s_1\). Let \(\mathcal H\) be a nonzero even form of bidegree \((12,12)\). For a form \(\mathcal G\) write \(h,g_*\) for the respective restrictions of \(\mathcal H,\mathcal G\) at \(s_0=1\) in the variables \(z=(x_0,x_1,s_1,X)\).

::: theorem weierstrass-divergence Twisted divergence in bidegree \((12,12)\)

For every odd form \(\mathcal G\) of bidegree \((12,12)\) there exists \(w\in k(z)^4\) with
\[
\mathcal D_{h,1/2}(w)=-g_*/h.
\]
This [twisted divergence](01-support-and-certificates.md#twisted-divergence-and-singular-specialization) requires no smoothness or discriminant hypothesis on \(\mathcal H\).

:::

*Outline of the trace argument.* The universal even family has \(85+41+13+1=140\) coefficients. A quadratic presentation
\[
\mathcal H=-c^2+e\cdot f+(X+h_0)\cdot B
\]
of respective diagonal bidegrees \(6,6,6,4,8\) for \(c,e,f,h_0,B\), with only \(c\) odd, gives a curve of presentations after normalizing one coefficient. The [ordinary trace in §6.2](06-rational-propagation.md#moving-matrix-factorizations) uses the Clifford matrix squaring to \(-\mathcal H\), with **four** logarithmic derivations in **five** variables. One takes the ideal generated by the four derivatives of \(\mathcal H\) and the 61st powers of the five variables. The added powers make the quotient supported at the origin and do not affect bidegree \((30,30)\), where the determinant lies.

The determinant survives in this quotient, so the trace supplies a nonzero regular differential on the parameter curve. Projection along its velocity followed by the quadratic homotopy of §6.2 produces a rational primitive for one nonzero numerator. Parameter differentiation and the Euler equations propagate this relation to the interior Laurent exponents. For an odd monomial of bidegree \((12,12)\), adding one to each exponent accounts for the logarithmic volume form and puts all five exponents in the interior. [@singular-specialization] gives the assertion for every nonzero specialization of the equation.

::: corollary weierstrass-higher Higher poles

For every integer \(r\ge1\) and every odd form \(\mathcal G\) of bidegree \((12r,12r)\), the function \(g_*/h^r\) is a twisted divergence at \(\alpha=1/2\).

:::

*Proof.* Induct on \(r\), starting with [@weierstrass-divergence]. By linearity take \(\mathcal G\) to be a monomial. For \(r\ge2\) it has an even factor \(\mathcal M\) of bidegree \((12,12)\). Take \(X^3\) if it divides \(\mathcal G\). Otherwise each binary block has degree at least \(12r-8\ge16\). In each block \(u_0^a u_1^b\) take \(u_0^{12-j}u_1^j\) with \(j=\min(12,2\cdot\lfloor b/2\rfloor)\). The product of these two factors has the required parity and bidegree.

Write \(\mathcal G=\mathcal M\cdot\mathcal G_0\) and put \(m=\mathcal M|_{s_0=1}\), \(g_0=\mathcal G_0|_{s_0=1}\). Apply the induction hypothesis over \(k(t)\) to \(\mathcal H+t\cdot\mathcal M\), with restriction \(h_t=h+t\cdot m\). The twisted parameter derivative commutes with every twisted spatial derivative, so it preserves their sum of images. Hence
\[
\left(\partial_t-\frac{m}{2\cdot h_t}\right)\frac{g_0}{h_t^{r-1}}
=-\left(r-\frac12\right)\cdot\frac{g_*}{h_t^r}
\]
is a twisted divergence. The scalar is nonzero and the right-hand side is regular at \(t=0\) since \(h\ne0\). Singular specialization now gives the result even if the primitive has a pole in \(t\). ∎

**Localization.** The degree condition identifies the exceptional case of Euler integration. With \(E=x_0\cdot\partial_{x_0}+x_1\cdot\partial_{x_1}+4\cdot X\cdot\partial_X\), one has \(\operatorname{div}E=6\) and \(E(h)=12\cdot h\). If \(\mathcal G\) has diagonal degree \(d\), then
\[
\mathcal D_{h,\alpha}\!\left(\frac{g_*}{h^r}\cdot E\right)
=\bigl(d+6-12\cdot(r+\alpha)\bigr)\cdot\frac{g_*}{h^r}.
\]
This integrates every nonresonant degree without a parity hypothesis. At \(\alpha=1/2\) the resonant degree is \(d=12r\). [@weierstrass-higher] handles its odd part for \(r\ge1\), and for \(r=0\) the odd part is zero. It follows by decomposition into homogeneous parts that every odd element of the diagonal polynomial ring localized at \(\mathcal H\) restricts to a twisted divergence.

::: example weierstrass-denominator A rational numerator with nonzero residue

The restriction on the denominator is essential. Take
\[
\mathcal H=x_0^{12}s_0^{12},\qquad
\mathcal G=\frac{2x_0^{18}s_0^{17}}{(x_1^2-x_0^2)\cdot s_1\cdot X}.
\]
The rational numerator \(\mathcal G\) is odd of bidegree \((12,12)\). With \(s_0=1\) and \(a=x_1/x_0\), however,
\[
h^{-1/2}\cdot\frac{g_*}{h}\,dx_0\wedge dx_1\wedge ds_1\wedge dX
=d\log x_0\wedge d\log\frac{a-1}{a+1}
 \wedge d\log s_1\wedge d\log X.
\]
Its iterated residue at \(x_0=0,a=1,s_1=0,X=0\) is \(1\), so it is not rationally exact. Thus degree and parity alone do not extend the theorem to arbitrary rational numerators.

:::

### A sextic with broken paired signs

Consider the sextic
\[
F=X_0^6+X_1^6+X_2^6+Y_0^6+Y_1^6+Y_2^6+\tfrac12\cdot X_0^3X_1Y_0Y_1+\tfrac13\cdot X_0^2X_1X_2Y_0Y_2+\tfrac12\cdot X_1^3X_2Y_1Y_2.
\]
At any coordinate of maximum modulus \(1\), the pure derivative has modulus \(6\) while the sum of mixed partial-derivative coefficients is at most \(\frac12+\frac13+\frac32=\frac73<6\), so \(X=V(F)\subset\mathbb P^5\) is smooth. Its projective diagonal symmetry group \(G_{36}=\langle g,h\rangle\) of order \(36\) (with \(g=\operatorname{diag}(1,\zeta_6^2,1,\zeta_6,-1,-1)\) and \(h=\operatorname{diag}(1,1,\zeta_6,1,1,\zeta_6^5)\)) fixes \(\operatorname{Res}_X(X_0^3Y_0^3\cdot\Omega/F^2)\), and its invariant primitive cohomology \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\) has Hodge numbers \((0,22,50,22,0)\), on which the coordinate exchange \(\sigma_2:X_2\leftrightarrow Y_2\) acts by \(-1\) identically.

Write \((x,r,z,u,y,v)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). On the affine chart \(y=1\), the order-\(18\) subgroup \(H_{18}=\langle g^2,h\rangle\le G_{36}\) (which has determinant \(1\) on \(\Omega\)) has invariants \(a=x\), \(p=ru\), \(Q=zv\), \(R=r^3\), \(q=(z/v)^3\), presenting the quotient \(X/H_{18}\) as the quartic
\[
R^4+\tfrac12\cdot Q\cdot R^3+d\cdot R^2+p^6=0,
\qquad
d=1+a^6+\tfrac12\cdot a^3\cdot p+\tfrac13\cdot a^2\cdot p\cdot Q+(q+q^{-1})\cdot Q^3.
\]
The pair correspondence in [@pair-transfer] applies to this quartic over a rational base. Unordered root pairs \(\{R_1,R_2\}\) with product \(R_1\cdot R_2=p^3\cdot t\) satisfy \((R^2+u_1\cdot R+p^3\cdot t)\cdot(R^2+u_2\cdot R+p^3\cdot t^{-1})=0\); putting \(k=t+t^{-1}\) and \(J=k^2-4\) yields the plane cubic \(d-k\cdot p^3+Q^2/(4\cdot J)=0\) in \((p,Q)\) together with the two-sheeted cover \(w^2=J\) (\(w=t-t^{-1}\)) swapped by pair complementation \(\tau_{\mathrm{pair}}:t\mapsto t^{-1}\).

Sending \(P\mapsto[3P-D_\infty]\) on the Jacobian of the cubic, twisting by \(J\) so that \(\tau_{\mathrm{pair}}\) induces fiber inversion \(\iota\), substituting \(q=i\cdot(s+1)/(s-1)\) and \(k=(\lambda\cdot s^2+2-\lambda)/s\), and rescaling \((X,Y)\) by \((s^2,s^3)\) cancels all poles and yields a \(\beta\)-even Weierstrass pencil \(\mathcal W_0\to\mathbb P^1_\lambda\) of exact coefficient bidegrees \((8,8)\) and \((12,12)\) on \(\mathbb P^1_a\times\mathbb P^1_s\).

Every member \(W_\lambda\) is singular at \(a=0\), \(\lambda\cdot s^2+2-\lambda=0\), \(X=Y=0\) (where \(P_\lambda=\partial_a Q_\lambda=0\) and \((\lambda\cdot s^2+2-\lambda)^2\mid Q_\lambda\)), while generic slices of the discriminant are squarefree, so \(\mathcal W_0\) is reduced and irreducible with a dense smooth open.

On \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\), the map \(g\circ\sigma_2\) acts by \(-1\) and induces \(\beta\circ\iota\) on \(\mathcal W_0\), while \(\tau_{\mathrm{pair}}\) acts by \(-1\) modulo base support and induces \(\iota\); hence the target sector maps into \(H^4(\widetilde W_0,\mathbb Q)^{\beta=+1,\,\iota=-1}\). Combining the degree-\(18\) quotient, root-pair incidence (factor \(2\)), two sheets of \(w^2=J\) (factor \(2\)), and multiplication by three (factor \(9\)) yields a dominant generically finite fourfold correspondence \(\Gamma\subset X\times\widetilde W_0\) with \({}^t\Gamma\circ\Gamma=648\) on \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\) modulo \(N^1_{\text{a}}H^4(X,\mathbb Q)\). Applying [@weierstrass-pencil] and pulling back along \(\Gamma\) proves
\[
H^4(X,\mathbb Q)^{G_{36}}\subseteq N^1_{\text{a}}H^4(X,\mathbb Q),
\]
so all \(94\) primitive invariant dimensions are supported. By [@generic-residue] and [@all-pole-orders] this gives certificates at every pole order \(q\ge1\) for numerators whose **residues** are \(G_{36}\)-invariant. Indeed, the numerator compensates for the volume character, which is \(-1\) on \(g\) and \(+1\) on \(h\). The cohomological argument gives no bound on the denominator. The algebraic argument of [@weierstrass-divergence] and [@weierstrass-higher] applies directly to the singular pencil.
