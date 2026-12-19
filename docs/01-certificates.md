# 1B. From invariant cohomology to rational certificates

[Previous: the generic fiber](01a-generic-fiber.md) · [Contents](README.md) · [Next: explicit constructions](02-explicit-constructions.md)

We shall express the vanishing of \(H^4_\eta(X)^\tau\) in terms of residues. A primitive in the function field of \(X\) can be lifted to a rational vector field in the ambient space. Keeping track of its poles will give a criterion for support on a prescribed divisor.

## The hypersurface and its targets

Write \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and \(\tau(X,Y)=(X,-Y)\). Let \(F\) be a homogeneous sextic over a field \(k\subset\mathbb C\) with \(F\circ\tau=F\) and \(X=V(F)\subset\mathbb P^5\) smooth. A polynomial is **\(Y\)-even** or **\(Y\)-odd** if all its monomials have respectively even or odd total degree in the three \(Y\) variables. Individual coordinate reflections need not preserve \(F\).

Put \(\epsilon=\sum_i Z_i\partial_i\) and \(\Omega=\iota_\epsilon(dZ_0\wedge\cdots\wedge dZ_5)\). For \(0\le q\le4\) consider the Griffiths forms
\[
\omega_A=\frac{A\,\Omega}{F^{q+1}},\qquad \deg A=6q.
\]
Their residues fill the Hodge filtration step \(F^{4-q}H^4(X,\mathbb C)_{\mathrm{prim}}\) by the [residue theorem](01-certificates.md#residues-of-forms-with-higher-poles). Since \(\tau^*\Omega=-\Omega\), odd numerators give precisely its invariant part.

**Reduction to pole order three.** The equality \(H^4_\eta(X,\mathbb Q)^\tau=0\) holds if and only if the generic residues vanish for all \(Y\)-odd monomials \(A\) of degree twelve at \(q=2\).

*Proof.* The ambient class is the square of the hyperplane class, and hence is supported. The primitive targets at \(q=2\) span the invariant part of \(F^2\). They include those at \(q=1\) by replacing \(A\) by \(AF\). By [Chapter 1A](01a-generic-fiber.md#restriction-to-the-generic-point) the kernel of restriction is defined over \(\mathbb Q\). If it contains the invariant part of \(F^2\), it contains its complex conjugate as well. Together \(F^2\) and its conjugate exhaust \(H^4\), also after taking invariants. ∎

## The key equation

For a rational vector field \(v=(v_{0},\ldots ,v_{n})\), write \(v(F)=\sum _{i=0}^{n}v_{i}\cdot\partial _{i}F\) and \(\operatorname{div}(v)=\sum _{i=0}^{n}\partial _{i}v_{i}\).

**Definition (Diamond certificate).** Let \(F\in k[Z_{0},\ldots ,Z_{n}]\) be a nonzero homogeneous polynomial of degree \(d\) over a characteristic-zero field \(k\), let \(q\ge 0\) be an integer, and let \(A\in k[Z_{0},\ldots ,Z_{n}]\) be homogeneous of degree \(d\cdot(q+1)-(n+1)\) (so \(A=0\) if this degree is negative). A **Diamond certificate** (or simply **certificate**) for \((F,q,A)\) is a tuple \(v=(v_{0},\ldots ,v_{n})\) of rational functions in \(k(Z)\), each homogeneous of degree \(d\cdot q-n\) with denominator coprime to \(F\), satisfying the key equation

\[
F^{q+1} \;\bigm|\; A - q\cdot v(F) + F\cdot\operatorname{div}(v)
\]

in the localization of \(k[Z]\) obtained by inverting all polynomials coprime to \(F\). For irreducible \(F\) this is the local ring \(k[Z]_{(F)}\). The certificate is **strict** when \(A - q\cdot v(F) + F\cdot\operatorname{div}(v)=0\) identically as a rational function.

For a smooth sextic fourfold \(X=V(F)\subset\mathbb P^{5}\) (\(n=5,d=6\)), the degrees are \(\operatorname{deg} A=6\cdot q\) and \(\operatorname{deg} v_{i}=6\cdot q-5\). Divisibility in \(k[Z]_{(F)}\) means that after clearing the denominators of \(v\), which are units in \(k[Z]_{(F)}\), the resulting polynomial is divisible by \(F^{q+1}\). At \(q=0\), this reduces to \(F\mid A\) and hence \(A=0\) (since \(\operatorname{deg} A=d-(n+1)<d\)), matching the fact that a nonzero holomorphic \((n-1)\)-form \(\operatorname{Res}_X(A\cdot\Omega/F)\in H^{n-1,0}(X)\) cannot vanish on any Zariski open. When \(F\) is \(Y\)-even and \(A\) is \(Y\)-odd, averaging \(v\) with respect to \(\tau\) produces a certificate with \(Y\)-odd components \(v_{0},v_{1},v_{2}\) and \(Y\)-even components \(v_{3},v_{4},v_{5}\) without changing the target.

The bridge to geometry is the rational four-form \(\beta =-\iota _v\Omega /F^q\). It descends to projective space since it has weight zero and its contraction with \(\epsilon\) vanishes. Its differential satisfies

\[
\omega _A - d\beta  = \bigl(A - q\cdot v(F) + F\cdot\operatorname{div}(v)\bigr)\cdot\frac{\Omega}{F^{q+1}}.
\]

To prove the identity, put \(\mathrm{vol}=dZ_{0}\wedge \cdots \wedge dZ_{5}\). Cartan's formula and \(\operatorname{deg} v_{i}=6\cdot q-5\) give

\[
\begin{gathered}
d(\iota _v\Omega )=\operatorname{div}(v)\cdot\Omega -6\cdot q\cdot\iota _{v}\mathrm{vol},\\
dF\wedge \iota _v\Omega =v(F)\cdot\Omega -6\cdot F\cdot\iota _{v}\mathrm{vol}.
\end{gathered}
\]

Applying the quotient rule to \(\beta \) cancels the two terms containing \(\iota _{v}\mathrm{vol}\) and yields the displayed formula. The same calculation in \(\mathbb P^{n}\) for \(d=\operatorname{deg} F\) uses \(\operatorname{deg} A=d\cdot(q+1)-(n+1)\) and \(\operatorname{deg} v_{i}=d\cdot q-n\), and replaces \(6\cdot q\) by \(d\cdot q\).

Thus the key equation says that \(\omega_A-d\beta\) has no pole along \(X\).

## Restriction to the generic point

We first allow the poles of a certificate away from \(X\) to vary freely. Let \(n\) denote the ambient dimension, so that the middle degree of \(X\) is \(n-1\).

**Generic residue criterion.** Let \(X=V(F)\subset\mathbb P^n_k\) be smooth of degree \(d\ge2\), with \(n\ge2\), and let \(1\le q\le n-1\). A certificate exists for \((F,q,A)\) if and only if the following \((n-1)\)-form has a rational primitive on \(X\). Choose \(G=\partial_n F\) nonzero on \(X\) at its generic point, set \(a_q=A\), and put
\[
a_{h-1}=\partial_n\left(\frac{a_h}{hG}\right)\quad(h=q,\ldots,1),\qquad
\rho_A=\left.\frac{a_0}{G}\right|_{X,\ Z_0=1}\,dx_1\wedge\cdots\wedge dx_{n-1},
\quad x_i=Z_i/Z_0.
\]
All differentiations precede restriction to \(X\). Up to the orientation of the residue, \([\rho_A]\) is the image of \(\operatorname{Res}_X(\omega_A)\) in \(H^{n-1}_\eta(X/k)\).

*Proof.* The field \(a_h\partial_n/(hG)\) lowers the pole by one, with new numerator \(a_{h-1}\), by the differential identity of the key equation. After \(q\) steps only a simple pole remains. Its residue is \(\rho_A\) up to sign.

To see directly what a primitive does, work in the chart \(Z_0=1\) and put \(u=F(1,x)\). Complete at the generic point of \(X\). Since \(G\) is a unit there, solving for \(x_n\) in powers of \(u\) identifies the completed local ring with \(k(X)[[u]]\), keeping \(x_1,\ldots,x_{n-1}\) fixed. Expand rational forms coefficientwise in the basis given by \(dx_1,\ldots,dx_{n-1},du\). With \(du\) last, taking the coefficient of \(du/u\) commutes with exterior differentiation. Indeed, the \(u\)-derivative of a Laurent series has zero residue. A certificate therefore makes \(\rho_A\) exact.

Conversely, given \(d\sigma=\rho_A\), lift the coefficients of \(\sigma\) to rational functions regular at the generic point of \(X\). Wedge the resulting form with \(du/u\), choosing the sign of the simple residue. Its differential cancels the remaining pole. Together with the pole reductions this gives an ambient primitive of pole order at most \(q\) along \(X\). Write this primitive as \(\beta\) and define \(v\) by \(\iota_v(dx_1\wedge\cdots\wedge dx_n)=-u^q\beta\). The field is regular at the generic point of \(X\). Take its zeroth component to be zero and homogenize the other components to degree \(dq-n\) using \(Z_0\). This is a certificate over \(k\). ∎

For instance at \(q=1\) the coefficient is \((\partial_n A)/G^2-A(\partial_n G)/G^3\). A change of normal replaces this expression, with its volume element, by the same cohomology class. A transport calculation can therefore be made modulo exact forms on \(X\). The [prescribed-support theorem](01-certificates.md#prescribed-support-and-pole-multiplicity) gives finer control of the ambient denominator.

**Corollary (certificates over a fibration).** Suppose \(k\subset E\subset L=k(X)\) is as in [§1A.1](01a-generic-fiber.md#1a1-the-image-from-the-projective-fiber), with a smooth projective generic fiber \(T/E\) of dimension \(r=n-1-b\). Choose a separating transcendence basis \(t_1,\ldots,t_b\) of \(E/k\). Write \(\rho_A=dt_1\wedge\cdots\wedge dt_b\wedge\omega\) with \(\omega\) a relative top form. The class of \(\rho_A\) belongs to \(I(T/E/k)\), and a certificate exists exactly when
\[
[\omega]=\sum_{i=1}^b\nabla_{\partial_{t_i}}v_i,
\qquad v_i\in M=H^r_{\mathrm{dR}}(L/E).
\]

*Proof.* Apply the [middle degree theorem](01a-generic-fiber.md#1a2-the-middle-degree-theorem) to the residue on \(X\). The right side describes the coefficient of a covariant derivative in base degree \(b\). The top-degree formula and the generic residue criterion give the equivalence. ∎

The assertion about \(I\) concerns the class after taking cohomology in the base. A particular coefficient \([\omega]\) need not belong to \(P\). When a representative in \(P\) is known, the [boundary criterion](01a-generic-fiber.md#testing-one-class) tests it within \(H^b_\nabla(E,P)\).

## One denominator and the normalized equations

Return to the sextic fourfold. Every finite rational tuple has a common denominator. We may choose it \(Y\)-even, multiplying by its involution conjugate when necessary, and write

\[
\begin{gathered}
v=N/D,       \operatorname{deg} N_{i}=\operatorname{deg}(D)+6\cdot q-5,       \operatorname{gcd}(D,F)=1.
\end{gathered}
\]

A common denominator introduces no restriction on certificate existence. The quotient rule gives

\[
A - q\cdot(N/D)(F) + F\cdot\operatorname{div}(N/D) = \frac{D\cdot\bigl(A\cdot D-q\cdot N(F)\bigr) + F\cdot\bigl(D\cdot \operatorname{div}(N)-N(D)\bigr)}{D^{2}}.
\]

For this fixed \(D\), existence is equivalent to solvability of the polynomial system

\[
\begin{gathered}
E_{1}: q\cdot N(F)=A\cdot D,\\
E_{2}: D\cdot \operatorname{div}(N)-N(D) \in  (F^q).
\end{gathered}
\]

For \(q\ge 1\), the forward implication follows by Euler normalization. Indeed, the key equation first forces \(A\cdot D-q\cdot N(F)=F\cdot H\) for a polynomial \(H\). Replacing \(N\) by \(N'=N+H\cdot\epsilon /(6\cdot q)\) makes \(E_{1}\) exact. Since \(\operatorname{deg} H=\operatorname{deg}(D)+6\cdot q-6\), Euler's identity also gives

\[
\begin{gathered}
D\cdot \operatorname{div}(N')-N'(D) = D\cdot \operatorname{div}(N)-N(D)+D\cdot H,
\end{gathered}
\]

which is precisely the expression already required to lie in \((F^q)\). Degrees and parities are preserved. At \(q=0\), the key equation already forces \(A=0\), so \(E_{1}\) and \(E_{2}\) hold without normalization.

For fixed \(D\), both equations are linear in the coefficients of \(N\). One can compare coefficients after reducing \(E_{2}\) modulo \(F^q\), or introduce a quotient polynomial and impose an exact identity. Thus the unrestricted fixed-denominator question is finite linear algebra. Restricting \(N\) to a convenient smaller space changes that question and requires a separate completeness argument.

In normalized form, a certificate is **strict** (that is, \(A - q\cdot v(F) + F\cdot\operatorname{div}(v)=0\)) when \(E_{1}\) holds and \(E_{2}\) vanishes identically, rather than merely modulo \(F^q\). Strictness distinguishes individual witnesses. Ordinary and strict certificates have the same existence problem when the denominator is unrestricted, by the normal-form theorem in [§5.3](05-computation.md). That conversion may change the support and denominator degree, so the fixed-\(D\) system must retain the full \(E_2\) quotient.

## Euler freedom and denominator gauges

For every homogeneous rational \(\phi \) of degree \(6\cdot q-6\),

\[
\begin{gathered}
q\cdot(\phi\cdot\epsilon )(F)=6\cdot q\cdot\phi\cdot F=F\cdot \operatorname{div}(\phi\cdot\epsilon ).
\end{gathered}
\]

Consequently \(v\) and \(v+\phi\cdot\epsilon \) give the same value of \(A - q\cdot v(F) + F\cdot\operatorname{div}(v)\). An Euler shift preserves strictness as well as ordinary solvability. With \(\phi\) \(Y\)-odd it also preserves parity. The preceding normalization uses \(\phi =H/(6\cdot q\cdot D)\), whose poles remain legal.

There are also formally invisible Euler fields with poles on \(X\), such as \((P/F)\cdot\epsilon \) for \(\operatorname{deg} P=6\cdot q\). These are not legal certificate fields: the coprimality requirement forbids their denominator. A coefficient search which admits \(D\) proportional to \(F\) can therefore detect spurious solutions. Homogeneity and small residual alone do not certify legality.

One further gauge is useful for sextic denominators at \(q=1\):

\[
\begin{gathered}
(D,N) \mapsto  (D+t\cdot F, N+t\cdot A\cdot \epsilon /6).
\end{gathered}
\]

It preserves \(E_{1}\) and \(E_{2}\) modulo \(F\), and \(V(F,D+t\cdot F)=V(F,D)\). Coprimality is preserved as well. It need not preserve strictness, since it changes the rational field itself. This gauge is distinct from adding an Euler field to a fixed \(v\).

Indeed, put \(B_D(N)=D\cdot \operatorname{div}(N)-N(D)\). For \(q=1\) and \(\operatorname{deg} D=6\), the shifted numerator has \(N'(F)=A\cdot(D+t\cdot F)\). Euler's identity gives \(\operatorname{div}(A\cdot \epsilon /6)=2\cdot A\) and \((A\cdot \epsilon /6)(D)=A\cdot D\). Expanding then gives

\[
B_{D+t\cdot F}(N+t\cdot A\cdot \epsilon /6) = B_D(N)+t\cdot F\cdot(\operatorname{div} N+t\cdot A),
\]

using \(E_{1}\) to cancel the remaining terms. This proves precisely the stated modulo-\(F\) invariance.

## Residues of forms with higher poles

To prove that Diamond certificates capture divisor support in \(H^{n-1}(X,\mathbb C)\), we recall the higher-pole residue calculus for a smooth hypersurface \(X\subset P=\mathbb P^{n}\) of degree \(d\) with equation \(F\), where \(n\ge 2\). Complexes of forms are unshifted. Forms are holomorphic; the lemma below and its proof hold verbatim for algebraic forms.

The sheaf \(\Omega ^{j}_P(\log X)\) consists of the forms \(\alpha \) such that \(\alpha \) and \(d\alpha \) have at most simple poles along \(X\). For a local equation \(f\) of \(X\), such a form is \(\alpha '\wedge df/f+\alpha ''\) with \(\alpha '\) and \(\alpha ''\) regular, and its residue is the restriction of \(\alpha '\) to \(X\). The residue commutes with \(d\) and gives the exact residue sequence

\[
0 \to  \Omega ^{j}_P \to  \Omega ^{j}_P(\log X) \to  \Omega ^{j-1}_X \to  0.
\]

A form of top degree with a pole of order \(q+1\) is logarithmic only when \(q=0\). Its residue is defined through the pole-order filtration. For \(0\le p\le n\), let \(P^{p}\Omega ^{\bullet}_P(*X)\) be the complex with terms

\[
\begin{gathered}
P^{p}\Omega ^{j}_P(*X)=\Omega ^{j}_P((j-p+1)X) \;\text{for}\; j\ge p,\\
P^{p}\Omega ^{j}_P(*X)=0 \;\text{for}\; j<p.
\end{gathered}
\]

Differentiation raises the pole order by at most one, so this is a complex. It contains \(\sigma _{\ge p}\Omega ^{\bullet}_P(\log X)\), the logarithmic complex truncated to degrees at least \(p\).

**Pole-order lemma.** The inclusion \(\sigma _{\ge p}\Omega ^{\bullet}_P(\log X)\subset P^{p}\Omega ^{\bullet}_P(*X)\) is a quasi-isomorphism.

*Proof.* For \(p=n\) both complexes are \(\Omega ^{n}_P(X)\) in degree \(n\). Let \(p<n\). The quotient of \(\sigma _{\ge p}\Omega ^{\bullet}_P(\log X)\) by \(\sigma _{\ge p+1}\Omega ^{\bullet}_P(\log X)\) is \(\Omega ^{p}_P(\log X)\) in degree \(p\). The quotient of \(P^{p}\Omega ^{\bullet}_P(*X)\) by \(P^{p+1}\Omega ^{\bullet}_P(*X)\) is

\[
\Omega ^{p}_P(X) \to  \Omega ^{p+1}_P(2X)/\Omega ^{p+1}_P(X) \to  \cdots  \to  \Omega ^{n}_P((n-p+1)X)/\Omega ^{n}_P((n-p)X).
\]

Its differential sends the class of \(\gamma /f^{m}\) to the class of \(-m\cdot df\wedge \gamma /f^{m+1}\). Up to these nonzero factors it is exterior multiplication by \(df\) on the restriction of \(\Omega ^{\bullet}_P\) to \(X\), which is exact because \(df\) vanishes nowhere on the smooth \(X\). The quotient is therefore exact above degree \(p\). In degree \(p\) its cohomology consists of the \(\gamma /f\) with \(df\wedge \gamma \) divisible by \(f\), and these are the sections of \(\Omega ^{p}_P(\log X)\). So the inclusion is a quasi-isomorphism on these quotients, and descending induction on \(p\) proves the lemma. ∎

This is the case of a smooth divisor in [Deligne, Théorie de Hodge II, Proposition 3.1.11](https://www.numdam.org/item/PMIHES_1971__40__5_0/).

**The residue.** Let \(0\le q\le n-1\), and let \(\omega \) be a section of \(\Omega ^{n}_P((q+1)X)\) over an open set \(W\subset P\). It is a cocycle of degree \(n\) in \(P^{n-q}\Omega ^{\bullet}_P(*X)\). Its residue \(\operatorname{Res}_X(\omega )\) is the image of its class under

\[
\begin{gathered}
\mathbb H^{n}(W,P^{n-q}\Omega ^{\bullet}_P(*X)) \cong  \mathbb H^{n}(W,\sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X))\\
\to  \mathbb H^{n-1}(X\cap W,\sigma _{\ge n-q-1}\Omega ^{\bullet}_X) \to  H^{n-1}(X\cap W,\mathbb C).
\end{gathered}
\]

The isomorphism is the inverse of the one given by the lemma. The second map is induced by the residue, and the third by the inclusion into the holomorphic de Rham complex, which resolves \(\mathbb C\).

The residue is compatible with restriction to a smaller open set, and it does not change when \(q\) is replaced by a larger integer. It does not change when \(d\beta \) is added to \(\omega \), for a section \(\beta \) of \(\Omega ^{n-1}_P(q\cdot X)\) over \(W\), because \(\beta \) is a cochain of the same complex. When \(\omega \) has a simple pole, it is the class of the Poincaré residue of \(\omega \); in particular it vanishes when \(\omega \) is regular. For \(W=P\) it lies in \(F^{n-1-q}H^{n-1}(X,\mathbb C)\), the image of \(\mathbb H^{n-1}(X,\sigma _{\ge n-1-q}\Omega ^{\bullet}_X)\).

**Čech representatives.** Let \(\mathscr U\) be a cover of \(P\) by affine open sets, and let \(\omega \) be a global section of \(\Omega ^{n}_P((q+1)X)\). [Diamond, Construction 2.1](https://arxiv.org/html/2603.29157#S2.SS1) produces cochains \(\vartheta ^{(k)}\in \check C^{k}(\mathscr U,\Omega ^{n-1-k}_P((q-k)X))\) for \(0\le k<q\), and a cocycle \(s\) of the Čech complex of \(\sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X)\), such that \(s-\omega \) is the total differential of the cochain with components \(\pm \vartheta ^{(k)}\). That cochain has degree \(n-1\) in the Čech complex of \(P^{n-q}\Omega ^{\bullet}_P(*X)\). Hence \(s\) represents the class of \(\omega \) in \(\mathbb H^{n}(P,\sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X))\), and the residue of \(s\), taken term by term, is a Čech–de Rham cocycle on \(X\) representing \(\operatorname{Res}_X(\omega )\). The construction is the induction in the proof of the lemma, carried out on cochains: each step lifts through the exact graded quotient, using the vanishing of higher cohomology on affine sets. The lemma adds that the class of \(s\) does not depend on the choices made. [Diamond, Lemma 2.2](https://arxiv.org/html/2603.29157#S2.SS1) identifies the class of the last component of \(s\) in \(H^{q}(P,\Omega ^{n-q}_P(\log X))\), up to sign, with the image of \(\omega \) under the iterated connecting maps of that quotient.

**Residue theorem.** For \(0\le q\le n-1\), the residues of the global sections of \(\Omega ^{n}_P((q+1)X)\) are exactly the classes in \(F^{n-1-q}H^{n-1}(X,\mathbb C)\) annihilated by the Gysin map to \(H^{n+1}(P,\mathbb C)\). These classes form \(F^{n-1-q}H^{n-1}(X,\mathbb C)_{\mathrm{prim}}\).

*Proof.* Bott vanishing gives \(H^{i}(P,\Omega ^{j}_P(b))=0\) for \(i>0\) and \(b>0\), as recalled in [Mustaţă–Popa, Hodge ideals, §25](https://people.math.harvard.edu/~mpopa/papers/SI.pdf). The terms of \(P^{n-q}\Omega ^{\bullet}_P(*X)\) therefore have no higher cohomology. Its hypercohomology is the cohomology of its global sections, and every class of degree \(n\) is the class of a global section of \(\Omega ^{n}_P((q+1)X)\). By the lemma, the residues are the images in \(H^{n-1}(X,\mathbb C)\) of the classes in \(\mathbb H^{n}(P,\sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X))\). The residue sequences form an exact sequence of complexes

\[
0 \to  \sigma _{\ge n-q}\Omega ^{\bullet}_P \to  \sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X) \to  \sigma _{\ge n-q-1}\Omega ^{\bullet}_X[-1] \to  0.
\]

The image of the residue map in \(\mathbb H^{n-1}(X,\sigma _{\ge n-q-1}\Omega ^{\bullet}_X)\) is therefore the kernel of the connecting map to \(\mathbb H^{n+1}(P,\sigma _{\ge n-q}\Omega ^{\bullet}_P)\). Since \(H^{i}(P,\Omega ^{j}_P)=0\) for \(i\ne j\), the latter group injects into \(H^{n+1}(P,\mathbb C)\). So a class in \(F^{n-1-q}H^{n-1}(X,\mathbb C)\) is a residue exactly when the connecting map of the untruncated sequence annihilates it. That map is the Gysin map up to a nonzero factor, and for a hypersurface in projective space its kernel is the primitive cohomology; see [Voisin, Hodge Theory and Complex Algebraic Geometry II, §6.1.1 and Remark 6.8](https://doi.org/10.1017/CBO9780511615177). ∎

The theorem is due to Griffiths. Write \(\mathcal R_q\) for the space of residues of the global sections of \(\Omega ^{n}_P((q+1)X)\), and \(j\) for the inclusion of \(X\) in \(P\). [Diamond, Theorem 2.3](https://arxiv.org/html/2603.29157#S2.SS1) states that, for each \(q\), \(F^{n-1-q}H^{n-1}(X,\mathbb C)\) is the sum of \(\mathcal R_q\) and the classes of \(j^{*}H^{n-1}(P,\mathbb C)\) lying in \(F^{n-1-q}\). The space \(H^{n-1}(X,\mathbb C)\) is the direct sum of \(j^{*}H^{n-1}(P,\mathbb C)\) and the kernel of the Gysin map, compatibly with \(F\), and \(\mathcal R_q\) lies in that kernel. Given this, the two statements are equivalent. The two proofs use the same exact sequences and Bott vanishing. That proof treats one graded quotient at a time, on Čech cochains of \(X\), and passes to total classes through Construction 2.1. It then uses the inclusion \(\mathcal R_{q-1}\subset \mathcal R_q\), which is immediate for residues of forms and is proved there by comparing two runs of that construction. The proof above works with the truncated complexes, whose classes are total from the start.

Let \(\Omega =\iota _\epsilon (dZ_{0}\wedge \cdots \wedge dZ_{n})\) for the Euler field \(\epsilon \). The global sections of \(\Omega ^{n}_P((q+1)X)\) are the forms \(A\cdot \Omega /F^{q+1}\) with \(A\) homogeneous of degree \(d\cdot(q+1)-(n+1)\). The residue of such a form lies in \(F^{n-q}H^{n-1}(X,\mathbb C)\) exactly when \(A\) belongs to the Jacobian ideal \(J(F)\) of \(S=\mathbb C[Z_{0},\ldots ,Z_{n}]\). Hence the Hodge-graded quotient \(F^{n-1-q}/F^{n-q}\) of the primitive cohomology is the piece of \(S/J(F)\) of degree \(d\cdot(q+1)-(n+1)\); see [Voisin, Theorem 6.10 and Corollary 6.12](https://doi.org/10.1017/CBO9780511615177).

## Prescribed support and pole multiplicity

Every effective divisor on the sextic is cut out by an ambient equation. Indeed the Lefschetz theorem gives \(\operatorname{Pic}(X)=\mathbb Z[\mathcal O_X(1)]\), and a section of \(\mathcal O_X(e)\) lifts since \(H^1(\mathbb P^5,\mathcal O(e-6))=0\). For a \(\tau\)-stable support we may replace a defining equation \(D\) by \(D\cdot\tau(D)\). This leaves the open complement unchanged. We now ask how much multiplicity the denominator of a primitive needs.

**Prescribed-support theorem.** Let \(D\) be nonconstant, homogeneous, \(Y\)-even and coprime to \(F\), and let \(D_{\mathrm{red}}\) be a squarefree equation of \(V(D)\). For \(1\le q\le 4\), the following statements are equivalent:

1. \(\operatorname{Res}_X(\omega _A)\) vanishes on \(X\setminus V(D)\).
2. A certificate exists with poles confined to \(V(D)\).
3. A certificate exists with denominator \(D_{\mathrm{red}}^q\).

In particular, \(D^q\) also suffices. Over the field of definition of \(F,A,D\), the numerator can be chosen over that same field. The field can be chosen with the prescribed component parities. With the even presentation \(D^q\), its numerator has those same parities; a squarefree equation \(D_{\mathrm{red}}\) can itself be odd, in which case its numerator transforms accordingly. No smoothness or normal-crossing hypothesis is imposed on \(V(D)\) or its intersection with \(X\). Without a field-parity requirement, the same equivalence applies to arbitrary homogeneous \(D\).

We prove the slightly more general statement for a smooth degree-\(d\) hypersurface \(X\subset P=\mathbb P^{n}\), with \(n\ge 2, 1\le q\le n-1\) and \(\operatorname{deg} A=d\cdot(q+1)-(n+1)\). Put \(R=V(D_{\mathrm{red}}), e=\operatorname{deg} D_{\mathrm{red}}\), and work over \(\mathbb C\) until the final linear descent. We use unshifted de Rham complexes, with differential forms in degrees \(0,\ldots ,n\).

The two implications from support to certificates differ in nature. The second statement follows from the pole-order lemma on the affine complement of \(R\), without Hodge theory. The pole bound of the third statement uses the degeneration of a logarithmic Hodge spectral sequence on a resolution of the support.

**Forms and fields.** Let \(m\ge 0\). The identity \(\Omega ^{n-1}_P\cong T_P(-n-1)\) and the twisted Euler sequence give

\[
0 \to  \mathcal O_P(q\cdot d+m\cdot e-n-1) \to  \mathcal O_P(q\cdot d+m\cdot e-n)^{n+1} \to  \Omega ^{n-1}_P(q\cdot X+m\cdot R) \to  0.
\]

The left term has zero \(H^{1}\). Therefore every global section \(\beta \) of the right term is represented by a homogeneous polynomial tuple \(N\) of degree \(q\cdot d+m\cdot e-n\):

\[
\begin{gathered}
\beta =-\iota _N\Omega /(F^q\cdot D_{\mathrm{red}}^m).
\end{gathered}
\]

With \(v=N/D_{\mathrm{red}}^m\), the differential identity of the key equation shows that \(v\) is a certificate exactly when \(\omega _A-d\beta \) has no pole along \(X\).

**Proof of \(2\Longrightarrow 1\).** Put \(U=P\setminus R\) and \(X^{\circ}=X\cap U\). A certificate \(v\) with poles confined to \(V(D)\) yields \(\beta=-\iota_v\Omega/F^q\in\Gamma(U,\Omega^{n-1}_P(q\cdot X))\) such that \(\omega_A-d\beta\) is regular on \(U\). By the invariance of the residue under adding \(d\beta\) and its vanishing on regular forms, \(\operatorname{Res}_X(\omega_A)\) vanishes on \(X^{\circ}\). ∎

**Proof of \(1\Longrightarrow 2\).** Keep \(U=P\setminus R\) and \(X^{\circ}=X\cap U\); both are smooth affine varieties. Taking sections over \(U\) is therefore exact on quasi-coherent sheaves, and the hypercohomology over \(U\) of a complex of such sheaves is the cohomology of its sections. All forms in this proof are algebraic.

By the pole-order lemma for algebraic forms, the cocycle \(\omega _A\) of \(\Gamma (U,P^{n-q}\Omega ^{\bullet}_P(*X))\) is cohomologous to a logarithmic one:

\[
\begin{gathered}
\omega _A=d\psi +\omega _{1},       \psi \in \Gamma (U,\Omega ^{n-1}_P(q\cdot X)),       \omega _{1}\in \Gamma (U,\Omega ^{n}_P(X)).
\end{gathered}
\]

No hypothesis has been used so far. Let \(\rho \in \Gamma (X^{\circ},\Omega ^{n-1}_X)\) be the Poincaré residue of \(\omega _{1}\). By the properties of the residue, \(\rho \) represents \(\operatorname{Res}_X(\omega _A)\) on \(X^{\circ}\). By [Grothendieck's comparison theorem](https://www.numdam.org/item/PMIHES_1966__29__95_0/), the cohomology of the smooth affine variety \(X^{\circ}\) is that of its complex of algebraic forms. In top degree this reads

\[
H^{n-1}(X^{\circ},\mathbb C)=\Gamma (X^{\circ},\Omega ^{n-1}_X)/d\Gamma (X^{\circ},\Omega ^{n-2}_X).
\]

The first statement therefore gives an algebraic \(\sigma \) with \(d\sigma =\rho \). The residue sequence

\[
0 \to  \Omega ^{n-1}_P \to  \Omega ^{n-1}_P(\log X) \to  \Omega ^{n-2}_X \to  0
\]

is exact on sections over \(U\), so \(\sigma \) is the residue of a logarithmic form \(\widetilde\sigma \) over \(U\). Residues commute with \(d\). Thus \(\omega _{1}-d\widetilde\sigma \) is logarithmic with zero residue, and so it is regular on \(U\).

Put \(\beta =\psi +\widetilde\sigma \). It has poles of order at most \(q\) along \(X\), and \(\omega _A-d\beta \) is regular on \(U\). A section over \(U\) is a rational section with poles along \(R\), so \(\beta \) is a global section of \(\Omega ^{n-1}_P(q\cdot X+m\cdot R)\) for some \(m\). The paragraph on forms and fields turns it into a certificate with denominator \(D_{\mathrm{red}}^m\). ∎

**The Čech form.** Let \(s\) be a cocycle representing \(\omega _A\), as in the paragraph on Čech representatives. The first statement says that the residue of \(s\) is a coboundary on \(X^{\circ}\). Equivalently, \(s\) restricted to \(U\) is the total differential of a logarithmic cochain \(\widetilde s\), up to a cochain of regular forms. [Diamond, Theorem 2.7](https://arxiv.org/html/2603.29157#S2.SS2) is the equivalence of this with the existence of a holomorphic section \(\beta \) of \(\Omega ^{n-1}_P(q\cdot X)\) over \(U\) such that \(\omega _A-d\beta \) is regular along \(X\). [Diamond, Theorem 2.13](https://arxiv.org/html/2603.29157#S2.SS3) replaces \(\beta \) by an algebraic section over \(U\). Together they are the equivalence of the first two statements.

The proof of \(1\Longrightarrow 2\) above is [Diamond, Construction 2.14](https://arxiv.org/html/2603.29157#S2.SS3) with the exactness of \(\rho \) as its hypothesis; there it is deduced from the holomorphic \(\beta \). That construction makes \(\psi \) explicit. The partial derivatives of \(F\) have no common zero, so \(D_{\mathrm{red}}^{N}\) lies in the Jacobian ideal for large \(N\). A form \(a\cdot \Omega /F^{h+1}\) over \(U\) with \(h\ge 1\) therefore satisfies \(a\cdot D_{\mathrm{red}}^{k}=\sum _{j}b_j\cdot \partial _jF\) for some \(k\) and polynomials \(b_j\). By the differential identity of the key equation, the field with components \(b_j/(h\cdot D_{\mathrm{red}}^{k})\) gives a form \(\gamma \) with a pole of order \(h\) along \(X\) such that \(a\cdot \Omega /F^{h+1}-d\gamma \) has a pole of order at most \(h\). Applying this \(q\) times to \(\omega _A\) gives \(\psi \).

Theorem 2.7 passes between \(\widetilde s\) and \(\beta \) explicitly on cochains, in [Diamond, Constructions 2.8 and 2.10](https://arxiv.org/html/2603.29157#S2.SS2); the proof above does not. In the present terms, the passage from the vanishing of the residue to a holomorphic \(\beta \) is the proof above with holomorphic forms. The sets \(U\) and \(X^{\circ}\) are Stein, the pole-order lemma gives \(\omega _A=d\psi +\omega _{1}\) with \(\psi \) holomorphic, and the holomorphic de Rham complex of sections over \(X^{\circ}\) computes \(H^{n-1}(X^{\circ},\mathbb C)\). No comparison theorem is needed, and the argument applies over every Stein open subset of \(P\).

Neither argument bounds \(m\), the pole order along \(R\). That bound is the third statement.

**Remark: primitives with unbounded singularities.** The first statement already follows from the existence of a holomorphic form \(\beta \) of degree \(n-1\) on \(U\setminus X\), with no condition on its singularities along \(X\), such that \(\omega _A-d\beta \) extends to a holomorphic form \(h\) on \(U\). To see this, keep the notation of the proof of \(1\Longrightarrow 2\). On \(U\setminus X\),

\[
\omega _{1}=d(\beta -\psi )+h.
\]

Let \(c\) be a cycle of dimension \(n-1\) on \(X^{\circ}\), and let \(\tau (c)\) be the boundary of a small tube around \(c\) in \(U\), made of discs normal to \(X\). It is a cycle in \(U\setminus X\). For a suitable orientation of the tube, [Leray's residue formula](https://www.numdam.org/item/BSMF_1959__87__81_0/) for the closed form \(\omega _{1}\), which has a simple pole, reads

\[
\int _{\tau (c)}\omega _{1}=2\pi i\int _{c}\rho .
\]

By Stokes's theorem the integral of \(d(\beta -\psi )\) over \(\tau (c)\) is zero. So is the integral of \(h\), because \(h\) is closed on \(U\) and \(\tau (c)\) is a boundary there. Hence \(\rho \) has no periods, and its class in \(H^{n-1}(X^{\circ},\mathbb C)\), which is \(\operatorname{Res}_X(\omega _A)\) on \(X^{\circ}\), is zero. The form \(\beta \) enters only through integrals over compact cycles away from \(X\), so nothing is assumed about its singularities. By the theorem, it can then be replaced by a rational form with poles of order at most \(q\) along \(X\) and along \(R\), and no others.

**Proof of \(1\Longrightarrow 3\).** Forms in this proof are holomorphic; global sections of coherent sheaves on \(P\) are algebraic. Beyond Bott vanishing, the proof uses resolution of singularities and two facts.

- Let \(E\) be a divisor with simple normal crossings on a smooth projective variety \(\widetilde X\). Then \(\mathbb H^{m}(\widetilde X,\Omega ^{\bullet}_{\widetilde X}(\log E))=H^{m}(\widetilde X\setminus E,\mathbb C)\), and for every \(p\) the map from \(\mathbb H^{m}(\widetilde X,\sigma _{\ge p}\Omega ^{\bullet}_{\widetilde X}(\log E))\) to this group is injective. The injectivity is the degeneration at \(E_{1}\) of the logarithmic Hodge spectral sequence. See [Deligne, Théorie de Hodge II, Proposition 3.1.8 and Corollaire 3.2.13](https://www.numdam.org/item/PMIHES_1971__40__5_0/).
- Let \(\mathcal L\) be a holomorphic line bundle on a complex manifold. The currents of type \((j,i)\) with values in \(\mathcal L\), for varying \(i\), form a resolution of \(\Omega ^{j}\otimes \mathcal L\) under \(\bar\partial \), by modules over the smooth functions. See [Demailly, §1.C](https://arxiv.org/abs/alg-geom/9410022).

*Reduction to \(X\).* For \(n-q\le j\le n\) put \(a_j=j-n+q+1\) and introduce the finite complex

\[
\begin{gathered}
K^{j}=\Omega ^{j}_P\otimes [\mathcal O_P(a_j(X+R))/\mathcal O_P(a_jR)],\\
K^{j}=0 \;\text{for}\; j<n-q.
\end{gathered}
\]

Differentiation increases each pole order by at most one, so it gives the differential of \(K^{\bullet} \). Sending a form to its class is a map of complexes \(P^{n-q}\Omega ^{\bullet}_P(*X)\to K^{\bullet} \). We show that the class of \(\omega _A\) in \(\mathbb H^{n}(P,K^{\bullet} )\) is zero.

Let \(T\) be the divisor cut on \(X\) by \(D_{\mathrm{red}}\); it need not be reduced. The forms with logarithmic poles along \(X\) define a subcomplex \(\Lambda ^{\bullet} \subset K^{\bullet} \) with terms

\[
\begin{gathered}
\Lambda ^{j}=\Omega ^{j}_P(\log X)(a_jR)/\Omega ^{j}_P(a_jR) \cong  \Omega ^{j-1}_X(a_jT),
\end{gathered}
\]

where the isomorphism is the residue. For an integer \(p\) and \(j\ge p\), put \(P^{p}\Omega ^{j}_X(*T)=\Omega ^{j}_X((j-p+1)T)\), as for the pair \((P,X)\). Then \(\Lambda ^{\bullet} \) is the complex \(P^{n-q-1}\Omega ^{\bullet}_X(*T)\), placed one degree higher. On \(\sigma _{\ge n-q}\Omega ^{\bullet}_P(\log X)\), the map to \(K^{\bullet} \) is the residue followed by the inclusion of \(\sigma _{\ge n-q-1}\Omega ^{\bullet}_X\) in \(P^{n-q-1}\Omega ^{\bullet}_X(*T)\). By the pole-order lemma and the definition of the residue, the class of \(\omega _A\) in \(\mathbb H^{n}(P,K^{\bullet} )\) is therefore the image of a class

\[
\begin{gathered}
c\in \mathbb H^{n-1}(X,\sigma _{\ge n-q-1}\Omega ^{\bullet}_X)
\end{gathered}
\]

whose image in \(H^{n-1}(X,\mathbb C)\) is \(\operatorname{Res}_X(\omega _A)\). By hypothesis, that image vanishes on \(X\setminus T\). The following lemma, with \(m=n-1\) and \(p=n-q-1\), shows that \(c\) maps to zero in \(\mathbb H^{n-1}(X,P^{n-q-1}\Omega ^{\bullet}_X(*T))\), and so the class of \(\omega _A\) in \(\mathbb H^{n}(P,K^{\bullet} )\) is zero.

**Pole-bound lemma.** Let \(T\) be an effective divisor on \(X\), and let \(c\in \mathbb H^{m}(X,\sigma _{\ge p}\Omega ^{\bullet}_X)\). If the image of \(c\) in \(H^{m}(X,\mathbb C)\) vanishes on \(X\setminus T\), then the image of \(c\) in \(\mathbb H^{m}(X,P^{p}\Omega ^{\bullet}_X(*T))\) is zero. The proof uses only that \(X\) is smooth and projective.

*Proof.* Choose a projective birational morphism \(\pi :\widetilde X\to X\) from a smooth variety which is an isomorphism over \(X\setminus T\) and for which \(E=\pi ^{-1}(T)_{\mathrm{red}}\) has simple normal crossings. Let \(\widetilde c\) be the image of the pullback of \(c\) in \(\mathbb H^{m}(\widetilde X,\sigma _{\ge p}\Omega ^{\bullet}_{\widetilde X}(\log E))\). Its image in \(H^{m}(\widetilde X\setminus E,\mathbb C)=H^{m}(X\setminus T,\mathbb C)\) is the restriction of the image of \(c\), which is zero. By the first fact, \(\widetilde c=0\).

It remains to construct a map \(\mu \) from \(\mathbb H^{m}(\widetilde X,\sigma _{\ge p}\Omega ^{\bullet}_{\widetilde X}(\log E))\) to \(\mathbb H^{m}(X,P^{p}\Omega ^{\bullet}_X(*T))\) that sends \(\widetilde c\) to the image of \(c\).

The source is computed by the double complex of smooth forms \(\mathcal A^{j,i}_{\widetilde X}(\log E)=\Omega ^{j}_{\widetilde X}(\log E)\otimes \mathcal A^{0,i}_{\widetilde X}\), for \(j\ge p\), with the differentials \(\partial \) and \(\bar\partial \). For the target, let \(\mathcal D^{j,i}_X\) be the sheaf of currents of type \((j,i)\), put \(a=j-p+1\), and let \(\mathcal C^{j,i}=\mathcal D^{j,i}_X\otimes \mathcal O_X(a\cdot T)\) for \(j\ge p\). For a local equation \(g\) of \(T\), a section of \(\mathcal C^{j,i}\) is \(S\otimes g^{-a}\) for a unique current \(S\). The differentials are \(\bar\partial S\otimes g^{-a}\) and

\[
\begin{gathered}
\nabla (S\otimes g^{-a})=(g\cdot \partial S-a\cdot \partial g\wedge S)\otimes g^{-(a+1)}.
\end{gathered}
\]

The second is the formula for the derivative of \(S/g^{a}\). It does not depend on \(g\), it squares to zero, and it anticommutes with \(\bar\partial \). By the second fact, the column \(\mathcal C^{j,\bullet }\) resolves \(\Omega ^{j}_X(a\cdot T)\), and on these subsheaves \(\nabla \) is the exterior derivative. So the total complex of \(\mathcal C\) computes the hypercohomology of \(P^{p}\Omega ^{\bullet}_X(*T)\).

A current \(S\) on \(\widetilde X\) has a pushforward, defined by \(\langle \pi _*S,\varphi \rangle =\langle S,\pi ^{*}\varphi \rangle \) for test forms \(\varphi \) on \(X\). The pushforward preserves the type, commutes with \(\partial \) and \(\bar\partial \), and satisfies the projection formula \(\pi _*(\pi ^{*}u\wedge S)=u\wedge \pi _*S\) for a smooth form \(u\). Since \(\pi \) is birational, \(\pi _*\pi ^{*}\alpha =\alpha \) for every smooth form \(\alpha \) on \(X\).

Let \(\eta \) be a section of \(\mathcal A^{j,i}_{\widetilde X}(\log E)\) over the preimage of an open set on which \(g\) is defined. The function \(\pi ^{*}g\) vanishes on \(E\) and \(\eta \) has at most simple poles along \(E\), so \(\pi ^{*}g^{a}\cdot \eta \) is a smooth form. Put

\[
\begin{gathered}
\pi _\sharp (\eta )=\pi _*(\pi ^{*}g^{a}\cdot \eta )\otimes g^{-a}.
\end{gathered}
\]

This does not depend on \(g\), and it commutes with \(\bar\partial \) because \(\pi ^{*}g\) is holomorphic. In \(\nabla \pi _\sharp (\eta )\) the two terms containing \(\partial g\) cancel, by the product rule and the projection formula, and what remains is

\[
\begin{gathered}
\nabla \pi _\sharp (\eta )=\pi _*(\pi ^{*}g^{a+1}\cdot \partial \eta )\otimes g^{-(a+1)}=\pi _\sharp (\partial \eta ).
\end{gathered}
\]

So \(\pi _\sharp \) is a map of double complexes. Let \(\mu \) be the map it induces. For a smooth form \(\alpha \) on \(X\) of type \((j,i)\),

\[
\begin{gathered}
\pi _\sharp (\pi ^{*}\alpha )=g^{a}\cdot \pi _*\pi ^{*}\alpha \otimes g^{-a}=\alpha \otimes 1.
\end{gathered}
\]

Hence \(\mu \) composed with the pullback is the map induced by the inclusion of \(\sigma _{\ge p}\Omega ^{\bullet}_X\) in \(P^{p}\Omega ^{\bullet}_X(*T)\). The image of \(c\) is therefore \(\mu (\widetilde c)=0\). ∎

In the language of mixed Hodge modules, the lemma combines the strictness of the Hodge filtration under projective direct image with the bound \(\mathcal F_{k}\mathcal O_X(*T)\subset \mathcal O_X((k+1)T)\) of [Mustaţă–Popa, Hodge ideals, equation (0.1)](https://people.math.harvard.edu/~mpopa/papers/SI.pdf).

*Conclusion.* Each \(K^{j}\) has zero higher cohomology. Indeed, in

\[
\begin{gathered}
0 \to  \Omega ^{j}_P(a_jR) \to  \Omega ^{j}_P(a_j(X+R)) \to  K^{j} \to  0
\end{gathered}
\]

both twists are positive because \(a_j\ge 1\) and \(e>0\). Bott vanishing and the long exact sequence give the claim. Hence \(\mathbb H^{n}(P,K^{\bullet} )\) is computed by global sections. The zero class of the top section \(\omega _A\) supplies a global section \(\overline{\beta }\) of \(K^{n-1}\) with \(d\overline{\beta }=\omega _A\). The same sequence in degree \(n-1\), and \(H^{1}(P,\Omega ^{n-1}_P(q\cdot R))=0\), lift it to

\[
\begin{gathered}
\beta  \in  H^{0}(P,\Omega ^{n-1}_P(q\cdot X+q\cdot R)).
\end{gathered}
\]

Thus \(\omega _A-d\beta \) has poles only on \(R\). In particular, the primitive has at most \(q\)-fold poles along every component of \(R\) and along \(X\), with no added support.

The paragraph on forms and fields, with \(m=q\), turns \(\beta \) into a certificate with denominator \(D_{\mathrm{red}}^q\). This proves \(1\Longrightarrow 3\). The implication \(3\Longrightarrow 2\) is immediate, and \(2\Longrightarrow 1\) was proved above. Multiplying \(N\) by \((D/D_{\mathrm{red}})^q\) gives the prescribed denominator \(D^q\). Averaging the field under \(\tau \) preserves this even denominator and the target, and enforces the component parities. It can also retain \(D_{\mathrm{red}}^q\), since stability of its reduced support implies \(D_{\mathrm{red}}\circ \tau =\pm D_{\mathrm{red}}\). Finally, the fixed-denominator normalized equations form a finite linear system over the original coefficient field. Consistency over \(\mathbb C\) implies consistency over that field by Gaussian elimination. ∎

This also proves the claimed necessity of certificates for an arbitrary divisor support: choose an ambient \(D\) cutting that divisor, apply the theorem, and use the resulting polynomial tuple. If the original coefficients lie in a smaller field, the descent argument below gives a certificate over that field, possibly with a different support. The proof bounds poles on a chosen support; it supplies no bound on the degree \(e\) of the support itself.

The first statement depends only on the form \(\omega _A\), and \(A\cdot \Omega /F^{q+1}=(A\cdot F)\cdot \Omega /F^{q+2}\). For \(q\le 3\), a certificate for \((F,q,A)\) with poles confined to \(V(D)\) therefore exists exactly when one exists for \((F,q+1,A\cdot F)\). One direction is explicit: if \(v\) is a certificate for \((F,q,A)\), then \(F\cdot v\) is a certificate for \((F,q+1,A\cdot F)\), because the product rule gives \(A\cdot F-(q+1)\cdot (F\cdot v)(F)+F\cdot \operatorname{div}(F\cdot v)=F\cdot\bigl(A-q\cdot v(F)+F\cdot\operatorname{div}(v)\bigr)\). The targets for \(q=1\) are thus the targets \(A\cdot F\) among those for \(q=2\), for certificates as well as for residues.

At **\(q=1\)**, therefore, existence over \(D\) is equivalent to existence over any \(D^{m}\). An exact failure of the full fixed-\(D\) linear system excludes every higher power of that \(D\). At **\(q=2\)**, the definitive test on its support uses \(D^{2}\). Failure over \(D\) alone need not exclude support.

The distinction is sharp. Set

\[
\begin{gathered}
D=X_{0}^{6}+X_{1}^{6}+X_{2}^{6},       E=Y_{0}^{6}+Y_{1}^{6}+Y_{2}^{6},       F=D+E,\\
A=X_{0}^{3}\cdot X_{1}^{3}\cdot X_{2}^{3}\cdot Y_{0}\cdot Y_{1}\cdot Y_{2},       q=2.
\end{gathered}
\]

Writing \(\epsilon _X\) and \(\epsilon _Y\) for the two block Euler fields, the strict certificate is

\[
\begin{gathered}
v=A(F\epsilon _X-D\cdot \epsilon _Y)/(12\cdot D^{2}).
\end{gathered}
\]

For the numerator \(N_{2}=A(F\epsilon _X-D\cdot \epsilon _Y)/12\), direct blockwise differentiation gives

\[
\begin{gathered}
2\cdot N_{2}(F)=A\cdot D^{2},       \operatorname{div} N_{2}=A\cdot F,       N_{2}(D^{2})=A\cdot F\cdot D^{2}.
\end{gathered}
\]

These identities prove both normalized equations, with \(E_{2}\) identically zero. The field has degree seven and the required parities. Fermat smoothness is immediate from its partial derivatives, and \(D\) is coprime to \(F\) because \(D\) and \(E\) involve disjoint variables and have no common factor.

There is no numerator over \(D\). To prove this without an ansatz, normalize \(E_{1}\) and average a hypothetical numerator over the six independent sixth-root coordinate scalings, projecting onto the character of \(A\). Both \(F\) and \(D\) are invariant, so this operation preserves the fixed denominator and the two equations. The retained monomials in \(N_{i}\) have exponent vector congruent modulo six to \((3,3,3,1,1,1)+e_{i}\). These six residues are all less than six and already sum to the required numerator degree thirteen. Thus \(N_{i}=c_{i}AZ_{i}\) is the entire surviving space, not a selected family. \(E_{1}\) forces \(c_{0}=c_{1}=c_{2}=1/12\) and \(c_{3}=c_{4}=c_{5}=0\). For this numerator, \(\operatorname{div} N=A\) and \(N(D)=A\cdot D/2\), so \(E_{2}\) is \(A\cdot D/2\). It is not divisible even by \(F\). This excludes every original numerator because normalization and averaging preserve existence.

These bounds leave the central search problem untouched: they do not bound the degree of the reduced support that must be found.

## Combining certificates and descending coefficients

For fixed \(F\) and \(q\), the equation is linear in the pair \((A,v)\). If \(v_j\) serves \(A_j\), then \(\sum _{j}c_j\cdot v_j\) serves \(\sum _{j}c_jA_j\). A product of the denominators supplies a common denominator, so supported target spaces add when supports are united. A decomposition into symmetry characters can therefore organize a search without requiring one denominator to serve every component separately.

In cleared form, certificates \((D,N,Q)\) for \(A\) and \((E,M,R)\) for \(B\) combine as

\[
D_{A+B}=DE,\qquad N_{A+B}=EN+DM,\qquad
Q_{A+B}=E^2Q+D^2R.
\]

The resulting defect is \(E^2\mathcal E_A+D^2\mathcal E_B=F^{q+1}(E^2Q+D^2R)\). Nonzero quotient terms therefore cause no obstruction to addition. Denominator legality is preserved by products, and for positive \(q\) each numerator has degree \(\deg D+\deg E+6q-5\).

If \(F\) and \(A\) are rational and \(v\) is defined over a number field \(K\), normalized trace gives a rational certificate:

\[
\begin{gathered}
v_\mathbb Q = \operatorname{Tr}_{K/\mathbb Q}(v)/[K:\mathbb Q].
\end{gathered}
\]

To prove descent, sum the conjugate fields over all embeddings of \(K\) into a normal closure. Differentiation commutes with each embedding, so each conjugate serves the same \(A\). Their average is Galois-invariant and hence rational. The product of the conjugate denominators is the norm, clears that average, and has degree \([K:\mathbb Q]\operatorname{deg} D\) before cancellation. Each factor is coprime to \(F\), so the norm remains legal. Homogeneity and parity are unchanged.

The same argument works for every finite extension \(K/k\) in characteristic zero. It also suffices to descend an initially complex certificate for data over \(k\). Fix its denominator degree and write the normalized equations in the finitely many coefficients of \(D,N\) and the \(E_{2}\) quotient. These are polynomial equations over \(k\). Legality is an open condition: at least one coefficient of the remainder of \(D\) modulo \(F\) is nonzero. Choose such a coefficient and invert it using one additional variable. A complex point of this finite polynomial system implies a point over an algebraic closure of \(k\), by the Nullstellensatz; its finitely many coordinates generate a finite extension. Trace then gives a certificate over \(k\). This proves descent of existence, without claiming to preserve an initially transcendental supporting equation.

For a bundled target \(A+cB\), with \(1,c\) linearly independent over \(\mathbb Q\), the nondegenerate trace pairing supplies \(p\in K\) satisfying \(\operatorname{Tr}_{K/\mathbb Q}(p)=1\) and \(\operatorname{Tr}_{K/\mathbb Q}(p\cdot c)=0\). Indeed, evaluation of that pairing on the independent vectors \(1,c\) defines a surjective linear map \(K\to \mathbb Q^{2}\). Applying trace to the certificate identity for \(p\cdot v\) shows that \(\operatorname{Tr}_{K/\mathbb Q}(p\cdot v)\) serves \(A\). More generally a trace-dual basis extracts every rational component of an extension-field target. Trace over passive function fields appears in Chapter 2, where commutation with the relevant derivatives is proved for that setting.

For completeness, character averaging also has an explicit formula. Suppose a finite diagonal group acts by \(\gamma :Z_{i}\mapsto \gamma _{i}Z_{i}\), with \(F\circ \gamma =\mu _\gamma F\) and \(A\circ \gamma =\nu _\gamma A\). Define

\[
\begin{gathered}
(T_\gamma v)_{i}=\mu _\gamma (v_{i}\circ \gamma )/(\nu _\gamma \gamma _{i}).
\end{gathered}
\]

The chain rule gives \(A - q\cdot(T_\gamma v)(F) + F\cdot\operatorname{div}(T_\gamma v) = \bigl(A - q\cdot v(F) + F\cdot\operatorname{div}(v)\bigr)\circ \gamma /\nu _\gamma \). Thus averaging \(T_\gamma v\) preserves the certificate and projects onto the required character. A common denominator is the product of the conjugates, so its degree may grow by the group order. This does not justify imposing a single character on \(D\) at a previously chosen degree.

There is a useful exponent description when \(F\) contains all six pure sixth powers. Let \(L(F)\) be the lattice generated by differences of exponents in the support of \(F\). Diagonal substitutions preserving \(F\) up to scalar are exactly the characters of \(\mathbb Z^{6}/L(F)\). Modulo global scalar substitutions this is a finite group: the six pure powers force all \(\gamma _{i}^{6}\) to agree, and a common scalar makes them all one. Characters separate its exponent cosets at fixed degree. For a character field component, reduced numerator and denominator are both eigenvectors: the identity obtained by transforming their coprime quotient forces each factor to be carried to a scalar multiple of itself. Their characters differ by that of \(A\) times the \(i\)-th coordinate divided by the character of \(F\). This proves the support-coset rule without discarding rational fields, though averaging may increase degree.

For a full-support \(Y\)-even sextic, \(L(F)\) is exactly the lattice of vectors of total sum zero and even \(Y\)-sum. One inclusion follows from parity. Conversely, exponent differences realize all within-\(X\) and within-\(Y\) coordinate transfers, and also \(2(e_{X_{i}}-e_{Y_{j}})\); these generate that lattice. Hence all \(Y\)-odd targets of one degree belong to a single coset. Fine target-character decompositions are a property of structured \(F\), not an available simplification for general \(F\).

## Pencils and specialization

Two operations relate certificates across a family of hypersurfaces. A certificate on the generic member of a pencil of hyperplane sections lifts to the hypersurface, and a certificate on the generic member of a family specializes to every smooth member. Both are statements about rational forms of top degree. Neither parametrizes a support, and neither uses an algebraic correspondence.

In this section \(X=V(F)\subset \mathbb P^{n}\) is a smooth hypersurface of degree \(d\ge 2\) over \(k\), with \(n\ge 2\). Write

\[
K_q(F,A;v)=A-q\cdot v(F)+F\cdot \operatorname{div}(v)
\]

for the numerator in the certificate equation.

### Certificates on a pencil

Write the coordinates as \((x,s,t)\) with \(x=(x_{0},\ldots ,x_{n-2})\), let \(\lambda =t/s\), and put

\[
F_\lambda (x,s)=F(x,s,\lambda s),\qquad A_\lambda (x,s)=A(x,s,\lambda s).
\]

These are polynomials in the \(n\) variables \((x,s)\) over \(k(\lambda )\), and \(V(F_\lambda )\subset \mathbb P^{n-1}\) is the generic member of the pencil of hyperplane sections \(t=\lambda s\) of \(X\). A certificate on it is defined by the key equation in those variables: its components have degree \(d\cdot q-(n-1)\), and its target has degree \(d\cdot (q+1)-n\).

**Pencil lemma.** Let \(w=(w_{0},\ldots ,w_{n-1})\) be a certificate for \((F_\lambda ,q,s\cdot A_\lambda )\) over \(k(\lambda )\). Substitute \(\lambda =t/s\) in its components and put

\[
v=\frac{1}{s}\left(w_{0},\ \ldots ,\ w_{n-1},\ \frac{t}{s}\cdot w_{n-1}\right).
\]

Then \(v\) is a certificate for \((F,q,A)\), and after the same substitution

\[
K_q(F,A;v)=\frac{1}{s}\cdot K_q(F_\lambda ,s\cdot A_\lambda ;w).
\]

*Proof.* For a function \(g(x,s,\lambda )\) write \(\widetilde g(x,s,t)=g(x,s,t/s)\). The chain rule gives

\[
\partial _{x_i}\widetilde g=\widetilde{\partial _{x_i}g},\qquad
\partial _s\widetilde g=\widetilde{\partial _sg}-\frac{t}{s^{2}}\cdot \widetilde{\partial _\lambda g},\qquad
\partial _t\widetilde g=\frac{1}{s}\cdot \widetilde{\partial _\lambda g}.
\]

Let \(V=s\cdot v\). Its last two components are \(\widetilde w_{n-1}\) and \((t/s)\cdot \widetilde w_{n-1}\), so the terms containing a derivative in \(\lambda \) cancel in \(V(\widetilde g)\), for every \(g\). Since \(F=\widetilde F_\lambda \), this gives \(V(F)=\widetilde{w(F_\lambda )}\). The same cancellation occurs in the divergence, apart from the derivative of the factor \(t/s\):

\[
\operatorname{div}(V)=\widetilde{\operatorname{div}(w)}+\frac{\widetilde w_{n-1}}{s}.
\]

Hence \(v(F)=\widetilde{w(F_\lambda )}/s\) and \(\operatorname{div}(v)=\operatorname{div}(V)/s-V(s)/s^{2}=\widetilde{\operatorname{div}(w)}/s\). With \(A=\widetilde A_\lambda \) this is the displayed identity.

The substitution preserves degrees, because \(t/s\) has degree zero. The components of \(v\) are therefore homogeneous of degree \(d\cdot q-n\). It remains to check the denominators. Let \(D(x,s,\lambda )\) be a polynomial coprime to \(F_\lambda \) over \(k(\lambda )\), and choose \(m\) so that \(s^{m}\cdot \widetilde D\) is a polynomial. If \(F\) divided it, substituting \(t=\lambda s\) would show that \(F_\lambda \) divides \(s^{m}\cdot D\), and hence \(s^{m}\). Then \(F\) would be a form in \(s\) and \(t\) alone, and \(X\) would be singular. So the denominators of \(v\) and of the quotient \(K_q(F,A;v)/F^{q+1}\) are coprime to \(F\). ∎

The factor \(s\) in the target comes from the volume form. On the chart \(x_{0}=1\) one has \(ds\wedge dt=s\cdot ds\wedge d\lambda \), so \(\omega _A\) is the wedge product with \(d\lambda \) of the Griffiths form of numerator \(s\cdot A_\lambda \) on the hyperplane \(t=\lambda s\). An automorphism of \(X\) that fixes \(\lambda \) therefore acts on the two forms through the same character.

In the [fibration criterion](01-certificates.md#restriction-to-the-generic-point) the lemma realizes the case \([\omega]=0\) and gives the ambient field itself. The same sufficient condition underlies [polynomial integration on a finite parameterization](02-explicit-constructions.md#polynomial-integration-on-a-finite-parameterization). A nonzero relative class can still be a derivative in \(\lambda\).

**Corollary (one residue on a pencil).** Let \(n\ge 3\) and \(1\le q\le n-2\), and let \(\lambda _{0}\in \mathbb C\) be transcendental over \(k\), with \(V(F_{\lambda _{0}})\) smooth. Suppose that the residue of the Griffiths form of numerator \(s\cdot A_{\lambda _{0}}\) and pole order \(q+1\) along \(V(F_{\lambda _{0}})\) vanishes off a divisor of that hypersurface. Then \((F,q,A)\) has a certificate.

*Proof.* The prescribed-support theorem, applied in \(\mathbb P^{n-1}\), gives a complex certificate for \((F_{\lambda _{0}},q,s\cdot A_{\lambda _{0}})\). These data are defined over \(k(\lambda _{0})\), so coefficient descent gives a certificate over that field. It is isomorphic to \(k(\lambda )\) by \(\lambda _{0}\mapsto \lambda \), and the lemma applies. ∎

A support theorem valid at every smooth member of the pencil applies in particular at such a \(\lambda _{0}\). The corollary supports the class of one residue at a time.

### Specialization

Let \(C\) be a smooth curve over \(k\), with a point \(c\in C(k)\) and a local parameter \(\pi \) at \(c\). Let \(p:\mathcal X\to C\) be a dominant morphism from an irreducible variety, and let \(X_c\) be an irreducible component of \(p^{-1}(c)\), of dimension \(m\). Suppose that the local ring \(\mathcal O\) of \(\mathcal X\) at the generic point of \(X_c\) is a discrete valuation ring with uniformizer \(\pi \); this holds when \(\mathcal X\) is smooth along \(X_c\) and the fiber is reduced there. Its residue field is \(K_c=k(X_c)\). Its fraction field \(L=k(\mathcal X)\) is the function field of the generic fiber over \(E=k(C)\).

**Specialization lemma.** Let \(x_{1},\ldots ,x_{m}\in \mathcal O\) restrict to a transcendence basis of \(K_c\) over \(k\), and let \(r\in \mathcal O\). If \(r\cdot dx_{1}\wedge \cdots \wedge dx_{m}\) is exact in the de Rham complex of \(L\) over \(E\), then its restriction \(\overline r\cdot d\overline x_{1}\wedge \cdots \wedge d\overline x_{m}\) is exact in the de Rham complex of \(K_c\) over \(k\).

The primitive on the generic fiber may have a pole of any order along \(X_c\).

*Proof.* The \(x_i\) are algebraically independent over \(E\): a polynomial relation whose coefficients are regular at \(c\), and not all divisible by \(\pi \), would restrict to a relation among the \(\overline x_i\). Since \(L\) has transcendence degree \(m\) over \(E\), it is finite over \(E(x_{1},\ldots ,x_{m})\).

Let \(\widehat{\mathcal O}\) be the completion of \(\mathcal O\). The field \(k(x_{1},\ldots ,x_{m})\) lies in \(\mathcal O\), because a nonzero polynomial in the \(x_i\) has nonzero restriction and is a unit. Every element of \(K_c\) is a simple root of a polynomial over \(k(\overline x_{1},\ldots ,\overline x_{m})\). By Hensel's lemma it lifts uniquely to a root in \(\widehat{\mathcal O}\) of the same polynomial over \(k(x_{1},\ldots ,x_{m})\). The lifts form a field \(K_c'\) that maps isomorphically onto \(K_c\), and \(\widehat{\mathcal O}=K_c'[[\pi ]]\). The local ring of \(C\) at \(c\) has residue field \(k\), so it lies in \(k[[\pi ]]\), and \(E\subset k((\pi ))\).

Let \(\partial _i\) be the derivations of \(K_c'\) over \(k\) with \(\partial _ix_j=\delta _{ij}\), and extend them to \(K_c'((\pi ))\) coefficientwise. The extensions vanish on \(k((\pi ))\), hence on \(E\), and they satisfy \(\partial _ix_j=\delta _{ij}\). A derivation of \(E(x_{1},\ldots ,x_{m})\) into a field containing \(L\) extends uniquely to the finite extension \(L\). On \(L\) the coefficientwise derivations are therefore the derivations of \(L\) over \(E\) dual to \(dx_{1},\ldots ,dx_{m}\).

A relative form of degree \(m-1\) is

\[
\sigma =\sum _i(-1)^{i-1}s_i\cdot dx_{1}\wedge \cdots \wedge \widehat{dx_i}\wedge \cdots \wedge dx_{m},\qquad s_i\in L,
\]

and \(d\sigma =\left(\sum _i\partial _is_i\right)\cdot dx_{1}\wedge \cdots \wedge dx_{m}\). If \(d\sigma \) is the given form, then \(\sum _i\partial _is_i=r\) in \(K_c'((\pi ))\). The coefficients of \(\pi ^{0}\) give

\[
\sum _i\partial _i\bigl((s_i)_{0}\bigr)=r_{0},
\]

where \(r_{0}\in K_c'\) corresponds to \(\overline r\). Under \(K_c'\simeq K_c\) the \(\partial _i\) are the derivations dual to the \(d\overline x_i\). The form with coefficients \((s_i)_{0}\) is therefore a primitive of the restriction. ∎

**Specialization theorem.** Let \(F\) and \(A\) be homogeneous polynomials in \(Z_{0},\ldots ,Z_{n}\), of degrees \(d\) and \(d\cdot (q+1)-(n+1)\) with \(1\le q\le n-1\), whose coefficients are regular functions on \(C\). Suppose that \(V(F_c)\) is smooth. If \((F,q,A)\) has a certificate over \(k(C)\), then \((F_c,q,A_c)\) has a certificate over \(k\).

*Proof.* Choose coordinates in which \(G_c=\partial_n F_c\) does not vanish identically on \(X_c=V(F_c)\). The generic member is smooth by openness and properness. The hypersurface family is smooth along the irreducible reduced fiber \(X_c\). Work on the component containing it. In the [generic residue formula](01-certificates.md#restriction-to-the-generic-point), the only divisions are by nonzero integers, the chart coordinate and \(G=\partial_n F\). Thus the formula is regular at the generic point of \(X_c\) and specializes to the corresponding formula for \(F_c,A_c\). The remaining affine coordinates give the required transcendence basis on \(X_c\). The generic certificate makes the form exact over \(k(C)\). Apply the specialization lemma and then the generic residue criterion on \(X_c\). ∎

**Corollary.** Let \(B\) be an irreducible variety over \(k\), and let the coefficients of \(F\) and \(A\) be regular functions on \(B\). If \((F,q,A)\) has a certificate over \(k(B)\), then \((F_b,q,A_b)\) has a certificate over \(k\) for every \(b\in B(k)\) with \(V(F_b)\) smooth. A certificate at one complex point of \(B\) lying on no proper closed subvariety defined over \(k\) gives a certificate over \(k(B)\).

*Proof.* By coefficient descent we may replace \(k\) by its algebraic closure in \(\mathbb C\), and \(B\) by a component through \(b\). A certificate over \(k(B)\) restricts to a certificate at every point of a dense open subset \(B^{\circ}\): its coefficients are regular there, and legality of its denominator is an open condition. Join \(b\) to a point of \(B^{\circ}\) by an irreducible curve and normalize it. The certificates on \(B^{\circ}\) restrict to a certificate over the function field of this curve, and the theorem applies at a point above \(b\). For the last statement, evaluation at such a complex point embeds \(k(B)\) in \(\mathbb C\), the data at that point are defined over the image, and coefficient descent applies. ∎

### Twisted divergence and singular specialization

A rational top form on a cyclic cover can be integrated one character at a time. Write \(M=K(z_1,\ldots,z_r)\), \(H\in M^\times\), and \(\alpha=a/m\in\mathbb Q\) with \(m>0\). In the finite étale \(M\)-algebra \(u^m=H\), the summand \(u^{-a}M\) is preserved by differentiation. Indeed
\[
d(u^{-a}f)=u^{-a}\nabla_{H,\alpha} f,\qquad
\nabla_{H,\alpha}=d-\alpha\,d\log H\wedge .
\]
The direct sum over a complete set of exponents modulo \(m\) holds for differentials in every degree, even if the algebra is disconnected. Thus \(u^{-a}y\,dz_1\wedge\cdots\wedge dz_r\) is exact over \(K\) if and only if \(y\) is a **twisted divergence**
\[
\mathcal D_{H,\alpha}(W)=\sum_i\nabla_{H,\alpha,\partial_i}W_i
=\operatorname{div} W-\frac{\alpha}{H}W(H).
\]
Here \(\nabla_{H,\alpha,D}f=Df-\alpha D(H)f/H\). Flatness follows from \(d(d\log H)=0\). In particular coefficient derivations fixing the coordinates act on the quotient \(M/\operatorname{im}\mathcal D_{H,\alpha}\) by these operators. Multiplication by \(H^s\) intertwines twists \(\alpha-s\) and \(\alpha\) for every integer \(s\). For the strict ambient equation the twist is the integer \(q\) and \(y=-A/F\). The homogeneity and regularity of \(W\) along \(F=0\) are additional requirements there.

**Pole symbols.** For polynomial \(H\) over a ring \(R\), let \(\mathcal S(R,H)\) be generated by symbols \(\langle P,j\rangle\), linear in \(P\in R[z]\), \(j\ge0\), subject to
\[
\langle Q\,\partial_iH,j+1\rangle=\langle\partial_iQ,j\rangle .
\]
A coefficient derivation acts by \(\langle DP,j\rangle-\langle P\,D(H),j+1\rangle\). Applying this rule to a relation gives the relation for \(DQ\) at \(j\) minus that for \(Q\,D(H)\) at \(j+1\). Over a field \(K\) of characteristic zero with \(H\ne0\), choose the normalization \(s\in\mathbb Z\) and put \(\lambda=\alpha-s\). The map
\[
\rho_{\alpha,s}:\mathcal S(K,H)\longrightarrow M/\operatorname{im}\mathcal D_{H,\alpha},
\qquad
\langle P,j\rangle\longmapsto [(\lambda)_j P H^{s-j}],
\quad (\lambda)_j=\prod_{i=0}^{j-1}(\lambda+i)
\]
respects the relations and commutes with coefficient differentiation. Both assertions follow by applying \(\nabla_{H,\alpha,D}\) to the displayed representative, first with a spatial derivative, then with a coefficient derivative. The octic normalization is \((\alpha,s)=(1/2,0)\), and the cubic-cover normalization is \((5/3,1)\).

For a finite-dimensional space of symbols stable under the coefficient connection, the kernel of this map on that space is a differential submodule. It measures which of the chosen symbols admit rational primitives. To identify such a kernel with geometric coniveau one needs a comparison with a projective cohomology space and its restriction to the generic point. In particular a relation already present in a presentation of cohomology supplies no nonzero supported class.

**Singular specialization theorem.** Let \(B\) be a field of characteristic zero with commuting derivations \(D_1,\ldots,D_r\), let \(L=\operatorname{Frac}(B[s])\) carry the coefficientwise derivations \(D_i\) and \(\partial_s\), and fix \(\alpha\in\mathbb Q\). Suppose \(H(s)\in B[s]\) and \(y(s)\in L\) are regular at \(s=0\) with \(H(0)=h\ne0\) and \(y(0)=b\). If \(y(s)\in\operatorname{im}\mathcal D_{H(s),\alpha}\) over \(L\), then \(b\in\operatorname{im}\mathcal D_{h,\alpha}\) over \(B\), with no smoothness or squarefreeness assumption on \(h\).

*Proof.* Write \(\mathcal D_{H(s),\alpha}(W)=y(s)\) with \(W\in L^r\), and choose \(m\ge0\) so that every component of \(U=s^m\cdot W\) is regular at \(s=0\); then \(\mathcal D_{H(s),\alpha}(U)=s^m\cdot y(s)\). Since \(H(0)=h\ne0\), the operator \(\nabla_s(f)=\partial_s f-\alpha\cdot(\partial_s H(s)/H(s))\cdot f\) preserves regularity at \(s=0\) and commutes with \(\mathcal D_{H(s),\alpha}\). Applying \(\nabla_s^m\) yields \(\mathcal D_{H(s),\alpha}(\nabla_s^m U)=\nabla_s^m(s^m\cdot y(s))\). Induction on \(k\le m\) gives \(\nabla_s^k(s^m\cdot y(s))=\frac{m!}{(m-k)!}\cdot s^{m-k}\cdot y(s)+s^{m-k+1}\cdot r_k\) with \(r_k\) regular at \(s=0\). Evaluating at \(s=0\) for \(k=m\) and dividing by \(m!\) gives \(W_0=(\nabla_s^m U|_{s=0})/m!\in B^r\) with \(\mathcal D_{h,\alpha}(W_0)=b\). ∎

Thus even when the primitive acquires a pole in the parameter, regularity of the source and invertibility of the twisting function at the generic point of the special fiber suffice.

## Jacobian reduction and exact verification

Let \(J(F)=(\partial _{0}F,\ldots ,\partial _{5}F)\). If \(A=\sum _{i}G_{i}\cdot\partial _{i}F\), taking \(v=G/q\) gives

\[
A - q\cdot(G/q)(F) + F\cdot\operatorname{div}(G/q) = F\cdot \operatorname{div}(G)/q.
\]

This lowers the pole order by one: modulo an exact form, \(\omega _A\) becomes \((\operatorname{div} G/q)\Omega /F^q\). Membership in \(J(F)\) therefore kills the leading Hodge-graded piece; it need not kill the whole residue class. For invariant \(q=1\) targets it does kill the class: the lower contribution would lie in the anti-invariant (4,0) space. Equivalently, after parity averaging, \(\operatorname{div}(G)\) is a \(Y\)-odd constant and hence zero.

For a concrete \(q=2\) example in our diagonal involution coordinates, take Fermat \(F\) and

\[
\begin{gathered}
A=6\cdot X_{0}^{6}\cdot X_{1}^{3}\cdot X_{2}^{2}\cdot Y_{0},       G_{0}=X_{0}\cdot X_{1}^{3}\cdot X_{2}^{2}\cdot Y_{0},       G_{i}=0 \;\text{for}\; i>0.
\end{gathered}
\]

Then \(A=\sum G_{i}\partial _{i}F\) is \(Y\)-odd and belongs to \(J(F)\), but one reduction gives the \(q=1\) numerator \(X_{1}^{3}\cdot X_{2}^{2}\cdot Y_{0}/2\). All of its exponents are at most four, so it is nonzero in the Fermat Jacobian ring \(\mathbb C[Z]/(Z_{0}^{5},\ldots ,Z_{5}^{5})\). Griffiths's graded isomorphism makes its (3,1) class nonzero. Thus the original \(q=2\) residue is nonzero, despite Jacobian membership. A complete reduction algorithm must retain this lower-pole target.

For an explicit field, clearing denominators reduces verification to polynomial identities and the homogeneity and coprimality conditions. A nonzero remainder divisible by \(F^{q+1}\) is valid. [Chapter 5](05-computation.md) gives the complete polynomial criterion and proves equivalence with strict existence when the denominator may change.
