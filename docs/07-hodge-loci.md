# 7. Hodge loci and moving classes

[Previous: rational propagation](06-rational-propagation.md) · [Contents](README.md) · [Next: arithmetic support](08-arithmetic-support.md)

A divisor class on a surface section of a Calabi–Yau threefold stays algebraic along a locus of sections. When a symmetry moves the holomorphic three-form, the invariant part of this locus can have positive expected dimension. Curves in the class then move on the threefold, and the derivative of their Abel–Jacobi images is a trace on an Artinian algebra. If the invariant variation of Hodge structure has no proper sub-variation, one nonzero derivative supports the whole invariant sector of the third cohomology on a divisor.

Moving cycles along Hodge loci is the strategy of [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), and the loci of surface sections of a Calabi–Yau threefold are studied in [Voisin, §2](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf). We develop the dimension counts, trace formulas and criteria that turn a moving class into support of a whole sector. In [§7.3](#73-one-moving-class-and-the-higgs-field) we test the commutant of the Higgs maps. The strict-growth criterion of [§7.5](#75-the-criterion-from-weight-one) uses positivity only in weight one. The weight-four criteria concern moving surfaces.

## 7.1 Invariant sections and the dimension count

Let \(S=\mathbb C[z_0,\ldots,z_4]\) have weights \((w_0,\ldots,w_4)\) and put \(d=w_0+\cdots+w_4\). Let a finite abelian group \(G\) act diagonally, and let \(\delta\) be the product of the characters of the variables. For a character \(\chi\), the superscript \([\chi]\) denotes the \(\chi\)-isotypic part, and the superscript \(G\) the invariants.

Let \(F\in S_d^G\) define a quasismooth threefold \(T\subset\mathbb P(w_0,\ldots,w_4)\) that avoids the singular locus. It is a smooth Calabi–Yau threefold. With \(R(F)=S/J(F)\), the weighted residue theorems of [Dolgachev, §4.2–4.3](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/weighted82.pdf) give

\[
H^{3-j,j}(T)\simeq R(F)_{j\cdot d},
\]

and the residue of \(B\cdot \Omega/F^{j+1}\) has character \(\chi(B)\cdot \delta\). Thus \(G\) acts on \(H^{3,0}(T)\) through \(\delta\), and \(H^{2,1}(T)^G\simeq R(F)_d^{[\delta^{-1}]}\).

Let \(h\in S_e^G\), with \(0<e<d\), cut a smooth surface \(D=T\cap\{h=0\}\). Then \(K_D=N_{D/T}=\mathcal O_D(e)\) and \(H^1(D,\mathcal O_D)=0\). The invariant first-order motions of \(D\) in \(T\) and the invariant holomorphic two-forms are

\[
H^0(N_{D/T})^G=S_e^G/\mathbb Ch,
\qquad
H^{2,0}(D)^G\simeq(S_e/\mathbb Ch)^{[\delta^{-1}]},
\]

the second through the residues of \(\sigma\cdot \Omega/(F\cdot h)\).

Let \(\lambda\) be a \(G\)-invariant divisor class on \(D\). Its flat transport to \(T\cap\{h+\varepsilon\cdot L=0\}\) stays of type \((1,1)\) to first order exactly when \(L\) lies in the kernel of

\[
\operatorname{NL}_\lambda:S_e^G\longrightarrow\bigl(H^{2,0}(D)^G\bigr)^\vee,
\qquad
\operatorname{NL}_\lambda(L)(\sigma)=\langle\overline\nabla_L\lambda,\sigma\rangle .
\]

Modulo rescaling of \(h\), the expected dimension of the locus of invariant sections on which \(\lambda\) stays algebraic is therefore

\[
n-c=\dim S_e^G-1-\dim(S_e/\mathbb Ch)^{[\delta^{-1}]} .
\]

For \(\delta=1\) the two spaces coincide and the count is zero. This is necessary: the invariant part of \(H^3(T)\) then contains \(H^{3,0}(T)\), and for a general member of a family with irreducible invariant variation no nonzero part of it is supported on a divisor. For \(\delta\ne1\) the count is \(\dim S_e^G-1-\dim S_e^{[\delta^{-1}]}\). For invariant classes on invariant sections, a positive count therefore requires a symmetry that moves the holomorphic three-form.

::: lemma integrating-hodge-class Integrating a first-order motion

Suppose \(\operatorname{NL}_\lambda\) is surjective. Near \((F,h)\), the pairs \((F',h')\) of invariant polynomials for which \(\lambda\) remains of type \((1,1)\) form a smooth family. It is submersive over the invariant \(F'\), with fibers of dimension \(n-c\) modulo rescaling. On it \(\lambda\) is the class of a unique line bundle \(\mathcal L'\), which is \(G\)-invariant, and for large \(m\) the curves of \(|\mathcal L'(m)|\) form a projective bundle over it. This bundle is an open subset, in the classical topology, of the relative Hilbert scheme of curves in the surfaces \(D'\), and that scheme is smooth along it.

:::

*Proof.* The locus is the zero set of a holomorphic section of the bundle with fibers \(H^{0,2}(D')^G\): the \((0,2)\)-part of the flat transport of \(\lambda\). Its derivative is \(\overline\nabla\lambda\), as in [Voisin, §2, Lemma 2](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf). By hypothesis this derivative is already surjective on the directions in which only \(h\) moves. That gives smoothness and both dimension statements. A class of type \((1,1)\) is the class of a line bundle. It is unique because \(H^1(\mathcal O_{D'})=0\), hence invariant. Serre vanishing and base change give the projective bundle.

The bundle maps injectively and holomorphically to the relative Hilbert scheme of curves in the surfaces \(D'\), over the space of invariant pairs. Let \(\Gamma'\subset D'\) be one of its curves. A tangent vector to that scheme at \(\Gamma'\) lies over a tangent vector to the space of pairs along which the class of \(\Gamma'\) stays of type \((1,1)\) to first order, that is, over a tangent vector to the smooth family. The tangent vectors lying over zero form \(H^0(N_{\Gamma'/D'})\). Its dimension is \(h^0(\mathcal L'(m))-1\), that of the linear system, again because \(H^1(\mathcal O_{D'})=0\). The tangent space of the Hilbert scheme at \(\Gamma'\) therefore has at most the dimension of the bundle. So the scheme is smooth there, and the bundle is a neighborhood of \(\Gamma'\) in it. ∎

::: remark invariant-sections Symmetry fixing the three-form

The [character-sector calculation](#74-character-sectors) counts sections and classes of other characters, for which the symmetry may fix the three-form.

:::

## 7.2 Two trace formulas

Suppose

\[
F=f_1\cdot g_1+f_2\cdot g_2+h\cdot k
\]

with homogeneous \(f_i\), \(g_i\) and \(k\), not assumed to be eigenvectors of \(G\), and suppose that \(C=V(f_1,f_2,h)\) is a smooth curve. It lies on \(D\). Along \(C\) we have \(dF=g_1\cdot df_1+g_2\cdot df_2+k\cdot dh\), and \(D\) is smooth, so \(g_1\) and \(g_2\) have no common zero on \(C\). Hence

\[
\mathcal A=S/(f_1,f_2,g_1,g_2,h)
\]

is an Artinian complete intersection, with one-dimensional socle in degree \(d+e\). Let \(\tau:\mathcal A_{d+e}\to\mathbb C\) be a nonzero linear form.

::: lemma hodge-obstruction Obstruction to remaining of type \((1,1)\)

Let \(A\in S_d\) and \(L,\sigma\in S_e\). On \(V(F+\varepsilon\cdot A,\ h+\varepsilon\cdot L)\), the first-order obstruction to the class of \(C\) remaining of type \((1,1)\), paired with the two-form of numerator \(\sigma\), is a fixed nonzero multiple of

\[
\tau\bigl((A-k\cdot L)\cdot \sigma\bigr).
\]

In particular \(\operatorname{NL}_{[C]}(L)(\sigma)\) is a nonzero multiple of \(\tau(k\cdot L\cdot \sigma)\).

:::

*Proof.* Let \(\rho\in H^1(T_D)\) be the Kodaira–Spencer class of the deformation and \(\omega\) the two-form. The intersection form is flat and \(F^2\) is orthogonal to \(F^1\), so

\[
\langle\overline\nabla[C],\omega\rangle=-\langle\overline\nabla\omega,[C]\rangle=-\int_C(\rho\mathbin{\lrcorner}\omega)|_C .
\]

The integrand depends only on the image of \(\rho|_C\) in \(H^1(N_{C/D})\). That image is the class of the differences of local first-order deformations of \(C\) inside the moving surface. The normal bundle of \(C\) in the ambient space is \(\mathcal O_C(\deg f_1)\oplus\mathcal O_C(\deg f_2)\oplus\mathcal O_C(e)\), and a normal field \((u_1,u_2,u_3)\) follows the deformation when

\[
u_3=-L,\qquad g_1\cdot u_1+g_2\cdot u_2+k\cdot u_3=-A .
\]

Take \(u_2=0\) where \(g_1\ne0\), and \(u_1=0\) where \(g_2\ne0\). The two solutions differ by \((k\cdot L-A)/(g_1\cdot g_2)\) times the generator \((g_2,-g_1)\) of \(N_{C/D}\simeq\mathcal O_C(\deg f_1+\deg f_2-d)\). Multiplication by \(\sigma\) gives the Čech class of

\[
\frac{(k\cdot L-A)\cdot \sigma}{g_1\cdot g_2}\quad\text{in}\quad H^1(C,K_C),\qquad K_C=\mathcal O_C(\deg f_1+\deg f_2+e-d).
\]

The trace of such a class is a nonzero multiple of \(\tau\) of its numerator. Indeed \(g_1,g_2\) is a regular sequence on the coordinate ring of \(C\), so the class determines its numerator in \(\mathcal A\), and both spaces are one-dimensional. ∎

::: lemma hodge-derivative Derivative of the Abel–Jacobi map

Let \(\lambda\) be a divisor class on \(D\), and let \(h_s\) be a family of sections of the fixed \(T\) along which \(\lambda\) stays algebraic, with tangent \(L\) at \(h\). Let \(\Gamma_s\) be a curve of class \(\lambda+m\cdot H\) on \(D_s\), for \(m\) large, and let \(\nu(s)\) be the Abel–Jacobi image of \(\Gamma_s-\Gamma_{s_0}\), for a fixed \(s_0\). This cycle is homologous to zero on \(T\), and \(\nu(s)\) does not depend on the choice of \(\Gamma_s\), because the curves of one class on \(D_s\) are linearly equivalent. For \(A\in S_d\), with class \(\eta_A\in H^{2,1}(T)\), the number

\[
\langle d\nu(L),\eta_A\rangle
\]

is a fixed nonzero multiple of the obstruction of \(\lambda\) on \(V(F+\varepsilon\cdot A,\ h)\), paired with the two-form of numerator \(L\). For \(\lambda=[C]\) it is a nonzero multiple of \(\tau(A\cdot L)\).

:::

*Proof.* Let \(\Gamma\) be a smooth curve of the class moving with \(D_s\), with normal field \(v\in H^0(N_{\Gamma/T})\) over \(L|_\Gamma\). By Griffiths's formula for the differential of the Abel–Jacobi map (compare [Voisin, §2, Lemma 7](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf), which computes the derivative of this normal function),

\[
\langle d\nu(L),\eta\rangle=\int_\Gamma(v\mathbin{\lrcorner}\eta)|_\Gamma .
\]

Since \(H^1(K_D)=0\), the restriction of \(\eta\) to \(D\) lifts to a class \(\widetilde\eta\) in \(H^1(N_{D/T}^*\otimes\Omega^1_D)\), through

\[
0\longrightarrow N_{D/T}^*\otimes\Omega_D^1\longrightarrow\Omega_T^2|_D\longrightarrow K_D\longrightarrow0 .
\]

The lift is unique up to the image of \(H^0(K_D)\) under the connecting map. That map is contraction with the extension class of the conormal sequence, so the image of a two-form \(\omega\) changes \(L\cdot \widetilde\eta\) by \(\pm\rho_L\mathbin{\lrcorner}\omega\), where \(\rho_L\) is the Kodaira–Spencer class of the motion \(L\). The integral below then changes by \(\pm\langle\overline\nabla_L[\Gamma],\omega\rangle\), which is zero because the class of \(\Gamma\) stays of type \((1,1)\) along \(h_s\). So the integral does not depend on the lift.

For a local section \(dh\wedge\beta\) of the subbundle, \((v\mathbin{\lrcorner}(dh\wedge\beta))|_\Gamma=L\cdot \beta|_\Gamma\), because \(dh\) vanishes on the tangent directions of \(\Gamma\). Hence

\[
\langle d\nu(L),\eta\rangle=\int_D L\cdot \widetilde\eta\cup[\Gamma],
\]

and the part \(m\cdot H\) of \([\Gamma]\) contributes nothing, because complete-intersection curves of \(T\) move in a rational family. Contraction with the holomorphic three-form identifies the sequence above with \(0\to T_D\to T_T|_D\to N_{D/T}\to0\), and \(\eta_A\) with the Kodaira–Spencer class of \(F+\varepsilon\cdot A\). A lift of its restriction to \(H^1(T_D)\) is the Kodaira–Spencer class \(\rho\) of \(V(F+\varepsilon\cdot A,h)\), and \(L\cdot \widetilde\eta\) becomes a constant multiple of \(\rho\mathbin{\lrcorner}\omega_L\), where \(\omega_L\) is the two-form of numerator \(L\). The pairing is thus \(\int_D(\rho\mathbin{\lrcorner}\omega_L)\cup\lambda\), which [@hodge-obstruction] computes. ∎

::: corollary orbit-traces Orbit sums

Suppose the translates \(\gamma C\), \(\gamma\in G\), are pairwise disjoint, and put \(E=\sum_\gamma\gamma C\). For invariant \(L\), and for \(\sigma\) and \(A\) of character \(\delta^{-1}\), every translate contributes equally to the two pairings. The formulas \(\tau(k\cdot L\cdot \sigma)\) and \(\tau(A\cdot L)\) therefore hold for \(E\), up to the factor \(|G|\).

:::

## 7.3 One moving class and the Higgs field

::: lemma weight-three-higgs Scalar commutant in weight three

Let \(\mathbb V\) be a polarized rational variation of Hodge structure of weight three over a smooth connected base \(B\), with Hodge types contained in \(\{(2,1),(1,2)\}\). For a tangent vector \(v\) at \(b\), the map \(\overline\nabla_v:V^{2,1}_b\to V^{1,2}_b\simeq(V^{2,1}_b)^\vee\) is a symmetric bilinear form \(H_v\) on \(V^{2,1}_b\). Suppose that at one point the only endomorphisms \(P\) of \(V^{2,1}_b\) with

\[
P^{\mathsf T}\cdot H_v=H_v\cdot P\quad\text{for all }v
\]

are the scalars. Then on every connected finite étale cover of a dense open subset of \(B\), the pullback of \(\mathbb V\) has no rational sub-variation other than zero and itself.

:::

*Proof.* The condition fails only on a proper closed analytic subset, so it holds at some point of the given open subset. A rational sub-variation has an orthogonal complement for the polarization, and the projector onto it is flat, self-adjoint and of type \((0,0)\). Flatness makes it commute with every \(\overline\nabla_v\). Self-adjointness makes its action on \(V^{1,2}\) the transpose of its action \(P\) on \(V^{2,1}\). Hence \(P^{\mathsf T}\cdot H_v=H_v\cdot P\), so \(P\) is a scalar idempotent: zero or the identity. By conjugation the same holds on \(V^{1,2}\). ∎

::: remark higgs-comparison Two other criteria

The scalar-commutant condition in [@weight-three-higgs] controls every rational sub-variation of the polarized target. For a sector at a Fermat member, [@sector-alternative] gives the same conclusion from a matching condition on monomials, with Hodge symmetry in place of the polarization. [@weight-one-moving-class] uses strict growth to control images of curve cohomology, with positivity required only on the source curves.

:::

### The moving-class criterion

::: theorem hodge-moving-class

Let \(\mathcal B\) be an irreducible family of invariant polynomials \(F\) as in §7.1, with \(\delta\ne1\), all defining smooth threefolds. Suppose that

1. at one member there are an invariant section \(h\) and an invariant divisor class \(\lambda\) on \(D\) with \(\operatorname{NL}_\lambda\) surjective, together with \(L\in\ker\operatorname{NL}_\lambda\) and \(A\in S_d^{[\delta^{-1}]}\) for which the pairing of [@hodge-derivative] is nonzero;
2. at one member the hypothesis of [@weight-three-higgs] holds for \(\mathbb V=(R^3p_*\mathbb Q)^G\) over \(\mathcal B\).

Then for \(T\) in a nonempty Zariski-open subset of \(\mathcal B\) there are a smooth projective curve \(\Lambda\) and a correspondence \(\Gamma\) with

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^G .
\]

In particular \(H^3(T,\mathbb Q)^G\subset N^1_{\text{a}}H^3(T,\mathbb Q)\).

In Jacobian rings the forms of the second hypothesis are \(H_A(B,B')=\operatorname{soc}(A\cdot B\cdot B')\) on \(R(F)_d^{[\delta^{-1}]}\), for the \(A\in R(F)_d^G\) tangent to \(\mathcal B\).

:::

*Proof.* By [@integrating-hodge-class], the pairs carrying the class form a smooth family that is submersive over \(\mathcal B\) near the first member, with a projective bundle of curves of class \(\lambda+m\cdot H\), and this bundle is open in the relative Hilbert scheme of curves in the surfaces. Let \(\mathcal H\) be the irreducible component of that scheme containing it. It is an algebraic family of curves on the threefolds, and its image in \(\mathcal B\) contains a nonempty Zariski-open subset. The pairing is nonzero, so \(L\) is not a multiple of \(h\) and the fibers of the smooth family over \(\mathcal B\) have positive dimension.

Cut \(\mathcal H\) by hypersurfaces through a point of the bundle over the first member, chosen so that the result has relative dimension one over \(\mathcal B\) near that point and its fiber there is tangent to a lift of \(L\). After a finite étale cover of an open subset of \(\mathcal B\), complete and normalize the parameter curves. The result is a family of smooth projective curves \(\Lambda\) with a relative correspondence \(\Gamma\) to the threefolds.

By [@hodge-derivative], its Abel–Jacobi map is not constant near the first member, and its derivative pairs nontrivially with \(H^{2,1}(T)^G\). The image of \(\pi_G\circ\Gamma_*\), with \(\pi_G\) the averaging projector, is therefore a nonzero rational sub-variation of the pullback of \(\mathbb V\). Since \(\delta\ne1\), \(\mathbb V\) has no \((3,0)\)-part, and [@weight-three-higgs] makes the sub-variation the entire invariant variation. Replacing \(\Gamma\) by \(\pi_G\circ\Gamma\) now gives the asserted inclusion. ∎

## 7.4 Character sectors

The count of §7.1 concerns invariant classes on invariant sections. Neither restriction is needed. Without them, a symmetry that fixes the holomorphic three-form can also give a positive count, for the part of the cohomology on which it has no invariants.

### Rational sector projectors

Let \(G\) act as in §7.1, by pullback on cohomology. Let \(\Psi\) be a set of characters of \(G\) that contains \(\psi^a\) whenever it contains \(\psi\) and \(a\) is prime to \(|G|\). Then

\[
\pi_\Psi=\frac1{|G|}\cdot \sum_{\psi\in\Psi}\sum_{\gamma\in G}\psi(\gamma)^{-1}\cdot \gamma
\]

is an idempotent of \(\mathbb Q[G]\). For a rational Hodge structure \(H\) with an action of \(G\), write \(H_\Psi=\pi_\Psi H\). Over \(\mathbb C\) it is the sum of the eigenspaces with characters in \(\Psi\). By §7.1,

\[
H^{3,0}(T)_\Psi=0\iff\delta\notin\Psi,
\qquad
H^{2,1}(T)_\Psi\simeq\bigoplus_{\psi\in\Psi}R(F)_d^{[\psi\cdot \delta^{-1}]} .
\]

Let \(h\in S_e\), with \(0<e<d\), have character \(\kappa\) and cut a smooth surface \(D\). Then \(D\) is \(G\)-stable, and so are the surfaces cut by \(h+\varepsilon\cdot L\) for \(L\in S_e^{[\kappa]}\). The residue of \(\sigma\cdot \Omega/(F\cdot h)\) has character \(\chi(\sigma)\cdot \delta\cdot \kappa^{-1}\), so

\[
H^{2,0}(D)_\Psi\simeq\bigoplus_{\psi\in\Psi}(S_e/\mathbb Ch)^{[\psi\cdot \kappa\cdot \delta^{-1}]} .
\]

Let \(\lambda\) be a divisor class on \(D\) with \(\pi_\Psi\lambda=\lambda\). Its flat transport along these sections stays in the image of \(\pi_\Psi\). Eigenspaces pair to zero unless their characters are inverse to each other, and \(\Psi\) is stable under inversion, so the \((0,2)\)-part of the transport pairs to zero with every two-form outside \(H^{2,0}(D)_\Psi\). The first-order condition is thus the kernel of

\[
\operatorname{NL}_\lambda:S_e^{[\kappa]}\longrightarrow\bigl(H^{2,0}(D)_\Psi\bigr)^\vee,
\]

and the expected dimension, modulo rescaling of \(h\), is

\[
n-c=\dim S_e^{[\kappa]}-1-\sum_{\psi\in\Psi}\dim(S_e/\mathbb Ch)^{[\psi\cdot \kappa\cdot \delta^{-1}]} .
\]

For \(\Psi=\{1\}\) and \(\kappa=1\) this is the count of §7.1.

### The criterion for a sector

::: theorem hodge-sector Moving classes in a character sector

Suppose \(\delta\notin\Psi\). [@integrating-hodge-class] holds for the pairs \((F',h')\) with \(F'\) invariant and \(h'\) of character \(\kappa\), for a class with \(\pi_\Psi\lambda=\lambda\), and with \(H^{0,2}(D')_\Psi\) in place of \(H^{0,2}(D')^G\). Its line bundle need not be invariant, and no later step uses that. [@hodge-moving-class] holds with \(h\) of character \(\kappa\), with \(\pi_\Psi\lambda=\lambda\), with \(A\in S_d\) of a character in \(\Psi\cdot \delta^{-1}\), and with \(\mathbb V=(R^3p_*\mathbb Q)_\Psi\) and \(\pi_\Psi\) in place of the invariant variation and \(\pi_G\). Its conclusion is

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)_\Psi .
\]

The forms of its second hypothesis are \(H_A(B,B')=\operatorname{soc}(A\cdot B\cdot B')\) on \(\bigoplus_{\psi\in\Psi}R(F)_d^{[\psi\cdot \delta^{-1}]}\), for the \(A\in R(F)_d^G\) tangent to \(\mathcal B\).

:::

*Proof.* Repeat the arguments of [@integrating-hodge-class] and [@hodge-moving-class]. They used \(\delta\ne1\) only to exclude a \((3,0)\)-part, and \(\delta\notin\Psi\) does the same. ∎

### Character-weighted translates

::: corollary character-traces

In the setting of §7.2, let \(a=\sum_\gamma a_\gamma\cdot \gamma\in\mathbb Q[G]\) and \(\lambda=\sum_\gamma a_\gamma\cdot [\gamma C]\). For a character \(\psi\) put \(\psi(a)=\sum_\gamma a_\gamma\cdot \psi(\gamma)\). Let \(L\) have character \(\kappa\).

- If the two-form of numerator \(\sigma\) has character \(\psi\), then \(\operatorname{NL}_\lambda(L)(\sigma)\) is a nonzero multiple of \(\psi(a)\cdot \tau(k\cdot L\cdot \sigma)\).
- If \(\eta_A\) has character \(\psi\), then the pairing of [@hodge-derivative] is a nonzero multiple of \(\psi(a)\cdot \tau(A\cdot L)\).

:::

*Proof.* \(\gamma^{-1}\) carries \(\gamma C\) to \(C\). It preserves the surfaces \(V(F,h+\varepsilon\cdot L)\), and it carries \(V(F+\varepsilon\cdot A,h)\) to \(V(F+\varepsilon\cdot \chi(A)(\gamma)\cdot A,h)\). The obstruction of \([\gamma C]\) is therefore the pullback by \(\gamma^{-1}\) of the obstruction of \([C]\), multiplied by \(\chi(A)(\gamma)\) in the second case. Its pairing with a two-form \(\omega\) is the pairing of the obstruction of \([C]\) with \(\gamma^*\omega\). In the first case \(\gamma^*\omega=\psi(\gamma)\cdot \omega\). In the second \(\omega\) has numerator \(L\) and \(\gamma^*\omega=\delta(\gamma)\cdot \omega\), while \(\chi(A)\cdot \delta\) is the character of \(\eta_A\). For \(a=\sum_\gamma\gamma\) these are the orbit sums of [@orbit-traces]. ∎

## 7.5 The criterion from weight one

[@weight-three-higgs] uses the polarization of the third cohomology of the target threefold. A second criterion assumes [strict growth](05-variation.md#54-strict-growth-and-sectors) of the Higgs maps and uses positivity only on the first cohomology of the source curves. Its transcendental input is the complex conjugation supplied by comparison with singular cohomology and its positivity in weight one; the remaining argument uses deformation theory and algebraic de Rham cohomology. It also proves the invertibility of the composition of a surjective curve correspondence with its transpose.

### Conjugation on algebraic de Rham cohomology

For a smooth projective complex variety \(X\), let \(H^k(X)\) be the algebraic de Rham cohomology, with its cup product, its Hodge filtration \(F\), whose graded pieces are the groups \(H^q(X,\Omega^p_X)\), and the trace \(\operatorname{tr}_X\) on the top degree. The comparison isomorphism \(H^k(X)\simeq H^k(X^{\mathrm{an}},\mathbb Q)\otimes\mathbb C\) carries complex conjugation of the coefficients to an antilinear involution \(x\mapsto\bar x\) of \(H^k(X)\). Two of its properties are used.

1. Conjugation commutes with pullbacks and cup products, and \(\overline{c_1(\mathcal L)}=-c_1(\mathcal L)\) for every line bundle \(\mathcal L\), because the de Rham Chern class is \(2\pi i\) times a rational class.
2. On a smooth projective curve \(\Lambda\), the number \(\operatorname{tr}_\Lambda(\omega\cup\bar\omega)=(2\pi i)^{-1}\cdot \int_\Lambda\omega\wedge\bar\omega\) is real and nonzero for every nonzero \(\omega\in F^1H^1(\Lambda)=H^0(\Lambda,\Omega^1_\Lambda)\), and its sign depends neither on \(\omega\) nor on \(\Lambda\).

The first property extends to pushforwards. On a connected \(X\) of dimension \(r\), the top cohomology is spanned by the \(r\)-th power of an ample class, whose trace is rational, so \(\operatorname{tr}_X(\bar z)=(-1)^r\cdot \overline{\operatorname{tr}_X(z)}\). Proper pushforwards are the adjoints of pullbacks for the trace pairings, and the class of a subvariety is the pushforward of the unit class of a resolution. Hence pushforwards, classes of algebraic cycles and actions of correspondences commute with conjugation up to signs that depend only on the dimensions.

On a curve \(\Lambda\), the subspace \(F^1H^1(\Lambda)\) is isotropic for the cup product, because \(F^2H^2(\Lambda)=0\). If \(\omega\) and \(\bar\omega\) both lie in it, then \(\operatorname{tr}_\Lambda(\omega\cup\bar\omega)=0\), and \(\omega=0\) by the second property. Therefore

\[
H^1(\Lambda)=F^1H^1(\Lambda)\oplus\overline{F^1H^1(\Lambda)} .
\]

### Strict growth for the target

Let \(G\), \(\delta\ne1\) and \(\mathcal B\) be as in [@hodge-moving-class], with \(\mathcal B\) smooth. For a member \(T\) put \(V=H^3(T)^G\). Since \(\delta\ne1\), we have \(F^3V=0\) and \(F^1V=V\). Write \(V^{2,1}=F^2V\) and \(V^{1,2}=V/F^2V\). These spaces are dual to each other by Serre duality, of dimension \(N=\dim R(F)_d^{[\delta^{-1}]}\), and they form algebraic vector bundles over \(\mathcal B\). The Gauss–Manin connection induces the Higgs maps \(\overline\nabla_v:V^{2,1}\to V^{1,2}\), for \(v\) tangent to \(\mathcal B\). In Jacobian rings they are the multiplications \(R(F)_d^{[\delta^{-1}]}\to R(F)_{2\cdot d}^{[\delta^{-1}]}\) by the \(A\in R(F)_d^G\) tangent to \(\mathcal B\).

Apply [@strict-growth-definition] to the Higgs maps \(\overline\nabla_v:V^{2,1}\to V^{1,2}\). Here both spaces have dimension \(N\), so their images must span \(V^{1,2}\), and on any nonzero proper \(W\subset V^{2,1}\) the images must span a space of dimension greater than \(\dim W\). The members at which this fails form a closed subset of \(\mathcal B\), as in the proof of the sector alternative. For the family of all smooth \(G\)-invariant sextics in \(\mathbb P(1,1,1,1,2)\), [@strict-growth-lemma] gives the condition at the Fermat member when the graph of the sector alternative has a perfect matching and satisfies the hypothesis of the lemma.

### The weight-one alternative

::: proposition weight-one-alternative

Suppose that the Higgs maps of \(\mathcal B\) grow strictly at one member. Let \(\phi:B'\to\mathcal B\) be a dominant morphism from a smooth connected variety, and let \(\Lambda\to B'\) be a smooth projective family of curves. Let \(\Gamma\) be a relative correspondence from \(\Lambda\) to the pulled-back family of threefolds: a cycle on their fiber product over \(B'\) whose components are flat over \(B'\), with fibers of dimension two. For \(b\in B'\) put

\[
\Theta_b=\pi_G\circ\Gamma_{b*}:H^1(\Lambda_b)\longrightarrow V_b=H^3(T_b)^G .
\]

Then either \(\Theta_b=0\) for every \(b\), or the following hold for every \(b\).

1. The map \(\Theta_b\) is surjective.
2. It maps \(F^1H^1(\Lambda_b)\) onto \(F^2V_b\), and \(V_b=F^2V_b\oplus\overline{F^2V_b}\).
3. The cup product of \(H^1(\Lambda_b)\) is nondegenerate on \(\ker\Theta_b\), and \(\Theta_b\circ{}^t\Theta_b\) is invertible on \(V_b\), where \({}^t\Theta_b=\Gamma_b^*\circ\pi_G\).

:::

*Proof.* The class of \(\Gamma\) in the relative de Rham cohomology of the fiber product is horizontal for the Gauss–Manin connection, and pullbacks, cup products and proper pushforwards are horizontal. So \(\Theta\) is a horizontal map between bundles with integrable connections. Its rank is constant, and its image \(\mathcal U\) is a subbundle of the pullback of \(V\) that is stable under the connection. A correspondence of this dimension raises the Hodge filtration by one, so \(\Theta_b\) maps \(F^1=F^1H^1(\Lambda_b)\) into \(F^2V_b\). By the first property of conjugation, \(\Theta_b(\bar x)=\pm\overline{\Theta_b(x)}\), with a sign that does not depend on \(x\).

Fix \(b\), and put \(U=\mathcal U_b\), \(a=\dim(U\cap F^2V_b)\) and \(a'=\dim U-a\). Since \(H^1(\Lambda_b)=F^1\oplus\overline{F^1}\),

\[
U=\Theta_b(F^1)+\overline{\Theta_b(F^1)},
\qquad
\dim U\le2\cdot \dim\Theta_b(F^1)\le2\cdot a .
\]

Hence \(a'\le a\).

Now let \(b\) be a point at which \(\phi\) is submersive, the Higgs maps grow strictly at \(\phi(b)\), and \(\mathcal U\cap F^2\) has locally constant rank. Such points exist, because \(\phi\) is dominant and strict growth is an open condition. Let \(W=U\cap F^2V_b\), a subspace of \(V^{2,1}\), and let \(W'\) be the image of \(U\) in \(V^{1,2}\). Their dimensions are \(a\) and \(a'\). A vector of \(W\) extends to a local section of \(\mathcal U\cap F^2\), and the derivatives of that section are sections of \(\mathcal U\). Hence \(\overline\nabla_vW\subset W'\) for every \(v\) tangent to \(B'\) at \(b\), and these \(v\) map onto the tangent space of \(\mathcal B\). If \(0<a<N\), strict growth gives \(a'>a\), a contradiction. If \(a=0\), then \(a'=0\) and \(U=0\). If \(a=N\), then \(W'\) contains every \(\overline\nabla_vV^{2,1}\), so \(W'=V^{1,2}\) and \(U=V_b\). Since the rank of \(\Theta\) is constant, \(\Theta_b\) is zero for every \(b\) or surjective for every \(b\).

Suppose that \(\Theta_b\) is surjective. Then \(V_b=\Theta_b(F^1)+\overline{\Theta_b(F^1)}\), where \(\Theta_b(F^1)\) lies in \(F^2V_b\), of dimension \(N\), and \(\dim V_b=2\cdot N\). So \(\Theta_b(F^1)=F^2V_b\) and the sum is direct. This is the second statement.

Let \(K=\ker\Theta_b\). It is stable under conjugation. Let \(x=x'+\bar y'\in K\) with \(x',y'\in F^1\). Then \(\Theta_b(x')=\mp\overline{\Theta_b(y')}\) lies in \(F^2V_b\cap\overline{F^2V_b}=0\), so \(x'\) and \(y'\) lie in \(K\). Suppose in addition that \(x\) is orthogonal to \(K\). Then

\[
0=\operatorname{tr}(x\cup\bar x')=\operatorname{tr}(x'\cup\bar x')+\operatorname{tr}(\bar y'\cup\bar x'),
\]

and the last term is \(\pm\overline{\operatorname{tr}(y'\cup x')}=0\), because \(F^1\) is isotropic. By the second property of conjugation, \(x'=0\). Pairing with \(y'\) gives \(y'=0\) in the same way. So the cup product is nondegenerate on \(K\). The trace pairing of \(H^3(T_b)\) is \(G\)-invariant, hence nondegenerate on \(V_b\), and for these pairings \({}^t\Theta_b\) is the adjoint of \(\Theta_b\) up to a sign. So \({}^t\Theta_b\) is injective, and its image is the orthogonal complement of \(K\), which meets \(K\) in zero. Hence \(\Theta_b\circ{}^t\Theta_b\) is injective on \(V_b\). ∎

::: remark weight-one-comparison The role of Hodge decomposition

[@sector-alternative] applies to every real sub-variation and takes the Hodge decomposition of the sector as known. Here the sub-variation is the image of the first cohomology of curves, and the decomposition of \(V_b\) is a conclusion.

:::

### Extending line bundles and curves

::: lemma coherent-integration Extending the line bundle and the curve

In the setting of §7.1, let \(\rho_L\in H^1(D,T_D)\) be the Kodaira–Spencer class of \(V(F,\ h+\varepsilon\cdot L)\). Up to a fixed factor,

\[
\operatorname{NL}_\lambda(L)(\sigma)=\operatorname{tr}_D\bigl(\rho_L\cup c_1(\lambda)\cup\sigma\bigr),
\qquad c_1(\lambda)\in H^1(D,\Omega^1_D),
\]

and \(\rho_L\cup c_1(\lambda)\in H^2(D,\mathcal O_D)\) is the obstruction to extending a line bundle of class \(\lambda\) to \(V(F,\ h+\varepsilon\cdot L)\). It vanishes for the class \(H\) of \(\mathcal O_D(1)\), which extends.

Let \(\Sigma\subset D\) be a curve of class \(\lambda+m\cdot H\), with \(\lambda\) invariant under \(G\) and \(H^1(D,\mathcal O_D(\Sigma))=0\). Let \(\mathcal P\) be the space of pairs \((F',h')\) of invariant polynomials, with \(F'\in\mathcal B\), that define smooth surfaces \(D'\), and let \(\mathcal H\to\mathcal P\) be the relative Hilbert scheme of curves in these surfaces. Suppose that \(\operatorname{NL}_\lambda\) is surjective. Then \(\mathcal H\) is smooth at \([\Sigma]\), and so is the morphism \(\mathcal H\to\mathcal B\). The tangent vectors to its fiber at \([\Sigma]\) lie over \(\ker\operatorname{NL}_\lambda\), and every element of this kernel lies under one.

:::

*Proof.* Let \(\mathcal M=\mathcal O_D(\Sigma)\), and let \(R\) be the complete local ring of \(\mathcal P\) at \((F,h)\), with maximal ideal \(\mathfrak m\). For a local Artinian quotient \(A\) of \(R\), let \(D_A\) be the corresponding surface over \(A\). Since \(H^1(D,\mathcal O_D)=0\), a line bundle on \(D_A\) that restricts to \(\mathcal M\) is unique up to isomorphism, and the relative Picard scheme is unramified over \(\mathcal P\) at \(\mathcal M\). Its completion there is \(R/J\) for an ideal \(J\): the line bundle \(\mathcal M\) extends to \(D_A\) exactly when \(J\) maps to zero in \(A\).

A curve \(\Sigma_A\subset D_A\) extending \(\Sigma\) gives the extension \(\mathcal O(\Sigma_A)\) of \(\mathcal M\). Conversely, let \(A'\to A\) be a small extension and suppose that \(\mathcal O(\Sigma_A)\) extends to \(D_{A'}\). Since \(H^1(D,\mathcal M)=0\), the section that cuts \(\Sigma_A\) lifts, and a lift cuts a curve in \(D_{A'}\) extending \(\Sigma_A\). So the completion of \(\mathcal H\) at \([\Sigma]\) is formally smooth over \(R/J\), of relative dimension \(h^0(\mathcal M)-1\).

For a small extension \(A'\to A\) with kernel \(I\), the obstruction to extending a line bundle from \(D_A\) to \(D_{A'}\) lies in \(H^2(D,\mathcal O_D)\otimes I\). The group \(G\) acts on \(D_A\) and on \(D_{A'}\), because the equations are invariant. An extension of \(\mathcal M\) to \(D_A\) is isomorphic to its pullbacks under \(G\), by uniqueness and the invariance of the class. The obstruction is functorial, so it is \(G\)-invariant. The space \(H^2(D,\mathcal O_D)^G\) is dual to \(H^0(D,K_D)^G\) and has dimension \(c\).

It follows that \(J\) is generated by at most \(c\) elements. Indeed, by the Artin–Rees lemma the extension \(R/(\mathfrak mJ+\mathfrak m^k)\to R/(J+\mathfrak m^k)\) has kernel \(J/\mathfrak mJ\) for large \(k\), and its obstruction is a linear map from the dual of \(H^2(D,\mathcal O_D)^G\) to \(J/\mathfrak mJ\). Let \(J'\supset\mathfrak mJ\) be an ideal with \(J'/\mathfrak mJ\) the image. The obstruction for \(R/(J'+\mathfrak m^k)\to R/(J+\mathfrak m^k)\) is then zero, so \(\mathcal M\) extends over \(R/(J'+\mathfrak m^k)\) and \(J\subset J'+\mathfrak m^k\). This holds for all large \(k\), so \(J=J'\).

On first-order deformations the obstruction is \(\rho\cup c_1(\mathcal M)\), with \(\rho\) the Kodaira–Spencer class, and on the directions \(L\in S_e^G\) it is \(\operatorname{NL}_\lambda\). By hypothesis these directions already map onto \(H^2(D,\mathcal O_D)^G\). So the tangent space of \(R/J\) has codimension \(c\) in that of \(\mathcal P\), and it maps onto the tangent space of \(\mathcal B\). Hence \(R/J\) is regular, of codimension \(c\), and smooth over \(\mathcal B\). Its tangent vectors over a fixed \(F\) are the elements of \(\ker\operatorname{NL}_\lambda\). ∎

No class of type \((1,1)\) is transported here: the line bundle is extended, and the count \(n-c\) of §7.1 is the dimension of \(R/J\) over \(\mathcal B\), modulo rescaling of \(h\).

### Fiber integration

::: lemma fiber-integration-formula

Let \(T\) be a smooth projective threefold and \(S\) a smooth variety. Let \(\mathcal Z\subset S\times T\) be a family of curves, smooth and proper over \(S\), with projections \(p\) and \(q\). Let \(\bar S\) be a smooth projective completion of \(S\), and let \(\Gamma\) be the closure of \(\mathcal Z\) in \(\bar S\times T\). For \(\eta\in F^2H^3(T)\), the class \(\Gamma^*\eta\in F^1H^1(\bar S)\) is a one-form on \(\bar S\). Up to a fixed sign, its value on a tangent vector \(\xi\) at \(s\in S\) is

\[
\operatorname{tr}_{Z_s}\bigl((v_\xi\mathbin{\lrcorner}\eta)|_{Z_s}\bigr),
\]

where \(Z_s\) is the fiber and \(v_\xi\in H^0(N_{Z_s/T})\) is the normal field of \(\xi\).

:::

*Proof.* Resolve \(\Gamma\) by a morphism that is an isomorphism over \(\mathcal Z\), and extend \(p\) and \(q\) to the resolution. Then \(\Gamma^*=p_*q^*\). Proper pushforward commutes with restriction to \(S\). Along the smooth morphism \(p\), of relative dimension one, it is induced on Hodge cohomology by the quotient map \(\Omega^2_{\mathcal Z}\to p^*\Omega^1_S\otimes\Omega^1_{\mathcal Z/S}\) and the relative trace \(R^1p_*\Omega^1_{\mathcal Z/S}\to\mathcal O_S\). Evaluating at \(\xi\) contracts with a lift \(\widetilde\xi\) of \(\xi\) along \(Z_s\) and restricts to \(Z_s\). Finally \(\widetilde\xi\mathbin{\lrcorner}q^*\eta=q^*(dq(\widetilde\xi)\mathbin{\lrcorner}\eta)\), and \(dq(\widetilde\xi)\) lifts \(v_\xi\). ∎

### Trace formulas in coherent cohomology

With \(\operatorname{NL}\) read as above, the first display in the proof of [@hodge-obstruction] is, up to signs, the identity

\[
\operatorname{tr}_D\bigl(\rho\cup c_1(\mathcal O_D(C))\cup\omega\bigr)
=\operatorname{tr}_D\bigl((\rho\mathbin{\lrcorner}\omega)\cup c_1(\mathcal O_D(C))\bigr)
=\operatorname{tr}_C\bigl((\rho\mathbin{\lrcorner}\omega)|_C\bigr).
\]

The first equality holds because \((\xi\mathbin{\lrcorner}\omega)\wedge\alpha=-\alpha(\xi)\cdot \omega\) for a vector \(\xi\), a one-form \(\alpha\) and a two-form \(\omega\) on a surface. The second is the Gysin property of the class of \(C\). The rest of that proof is a Čech computation.

In [@hodge-derivative], read \(\langle d\nu(L),\eta\rangle\) as the number

\[
\operatorname{tr}_\Sigma\bigl((v\mathbin{\lrcorner}\eta)|_\Sigma\bigr),
\]

for a smooth curve \(\Sigma\subset D\) of class \(\lambda+m\cdot H\) and a normal field \(v\in H^0(N_{\Sigma/T})\) over \(L|_\Sigma\). Here \(\eta\) acts through its image in \(H^1(T,\Omega^2_T)\). By [@coherent-integration], such a field exists when \(L\in\ker\operatorname{NL}_\lambda\) and \(H^1(D,\mathcal O_D(\Sigma))=0\). The proof of [@hodge-derivative] computes this number in coherent cohomology. It shows that the number is \(\operatorname{tr}_D(L\cdot \widetilde\eta\cup c_1(\mathcal O_D(\Sigma)))\), for any lift \(\widetilde\eta\), and so depends only on the class of \(\Sigma\).

To dispense with the Abel–Jacobi map, it remains to discard the part \(m\cdot H\). That part is the same number for a complete-intersection curve \(D\cap\{\ell=0\}\), with \(\ell\) of degree \(m\). By [@fiber-integration-formula], it is a value of a one-form on a smooth projective completion of the space of pairs \((h',\ell')\). That space is rational, so the form is zero.

### The moving-class criterion from weight one

::: theorem weight-one-moving-class

Let \(\mathcal B\) be as in [@hodge-moving-class], and assume it is smooth. Suppose that its first hypothesis holds and that the Higgs maps of \(\mathcal B\) grow strictly at one member. Then for \(T\) in a nonempty Zariski-open subset of \(\mathcal B\) there are a smooth projective curve \(\Lambda\) and a correspondence \(\Gamma\) such that \(\Theta=\pi_G\circ\Gamma_*\) has the three properties in [@weight-one-alternative]. In particular

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^G ,
\]

and \(\Theta\circ{}^t\Theta\) is invertible on \(H^3(T)^G\).

:::

*Proof.* Let \(m\) be large and let \(\Sigma\subset D\) be a smooth curve of class \(\lambda+m\cdot H\). Then \(H^1(D,\mathcal O_D(\Sigma))=0\). By [@coherent-integration], \(\mathcal H\) is smooth over \(\mathcal B\) at \([\Sigma]\), and \(L\) lies under a tangent vector \(\xi\) to its fiber. Choose a locally closed subvariety \(\mathcal C\subset\mathcal H\) through \([\Sigma]\) that is smooth over \(\mathcal B\) of relative dimension one there, with fiber tangent to \(\xi\). As in the proof of [@hodge-moving-class], pass to a finite étale cover \(B'\) of an open subset of \(\mathcal B\), and complete and normalize the parameter curves. The result is a smooth projective family of curves \(\Lambda\to B'\), with the closure \(\Gamma\) of the universal curve as a relative correspondence.

Let \(\mathcal C^\circ\subset\mathcal C\) be the open subset on which \(\mathcal C\) is smooth over \(\mathcal B\) and the universal curve is smooth over \(\mathcal C\). It contains \([\Sigma]\), and its fibers are open subsets of the curves \(\Lambda_b\). By [@fiber-integration-formula], the forms \(\Gamma_b^*\eta_A\) restrict on \(\mathcal C^\circ\) to an algebraic relative one-form over \(\mathcal B\). Its value on \(\xi\) at \([\Sigma]\) is the pairing of [@hodge-derivative], which is nonzero. The component of \(\mathcal C^\circ\) through \([\Sigma]\) dominates \(\mathcal B\), so the relative form is nonzero at its general point. For general \(b\) the form \(\Gamma_b^*\eta_A\) is therefore nonzero. Hence \({}^t\Theta_b\ne0\) and \(\Theta_b\ne0\), and [@weight-one-alternative] applies. As in [@hodge-moving-class], replace \(\Gamma\) by \(\pi_G\circ\Gamma\). This leaves \(\Theta\) unchanged and gives the inclusion of rational spaces by surjectivity over \(\mathbb C\). ∎

### Real characters and higher weights

With the changes in [@hodge-sector], the same proofs apply to the part of \(H^3(T)\) on which \(G\) acts through a character \(\chi\ne\delta\) with values \(\pm1\), with the projector of \(\chi\) in place of \(\pi_G\). On a fourfold, the classes supported on a divisor are images of the second cohomology of threefolds, and the argument would need the decomposition of that cohomology in place of the one for curves.

## 7.6 Weight-four Higgs criteria

::: lemma weight-four-higgs Higgs maps in weight four

Let \(\mathbb V\) be a polarized rational variation of Hodge structure of weight four over a smooth connected base \(B\), with Hodge types contained in \(\{(3,1),(2,2),(1,3)\}\). For tangent vectors \(u,v\) at \(b\in B\), the composite \(\overline\nabla_v\circ\overline\nabla_u:V^{3,1}_b\to V^{1,3}_b\simeq(V^{3,1}_b)^\vee\) is a symmetric bilinear form \(\theta_{u,v}\) on \(V^{3,1}_b\). Suppose that at one point \(b\in B\):

1. the images \(\overline\nabla_uV^{3,1}_b\) span \(V^{2,2}_b\), and the maps \(\overline\nabla_u:V^{2,2}_b\to V^{1,3}_b\) have zero common kernel;
2. the only endomorphisms \(\Xi\) of \(V^{3,1}_b\) with \(\Xi^{\mathsf T}\cdot \theta_{u,v}=\theta_{u,v}\cdot \Xi\) for all \(u,v\) are the scalars.

Then over every smooth connected variety with a dominant morphism to \(B\), the pullback of \(\mathbb V\) has no rational sub-variation other than zero and itself.

:::

*Proof.* Each condition fails only on a proper closed analytic subset of \(B\). Let \(\phi:B'\to B\) be dominant, from a smooth connected variety, and choose \(b'\in B'\) at which \(\phi\) is submersive and both conditions hold at \(\phi(b')\). Let \(\mathbb U\subset\phi^*\mathbb V\) be a rational sub-variation. As in [@weight-three-higgs], the projector \(\Pi\) onto \(\mathbb U\) along its orthogonal complement for the polarization is flat, self-adjoint and of type \((0,0)\). Flatness makes \(\Pi\) commute with every \(\overline\nabla_u\), hence with every composite \(\overline\nabla_v\circ\overline\nabla_u\). Self-adjointness makes its action on \(V^{1,3}\) the transpose of its action \(\Xi\) on \(V^{3,1}\). Thus \(\Xi^{\mathsf T}\cdot \theta_{u,v}=\theta_{u,v}\cdot \Xi\) at \(\phi(b')\), in all directions, and \(\Xi\) is a scalar idempotent: zero or the identity. The rest is as in [@sector-alternative]. If \(\Xi\) is the identity, then \(U^{3,1}=V^{3,1}\), by conjugation \(U^{1,3}=V^{1,3}\), and \(U^{2,2}\) contains every \(\overline\nabla_uV^{3,1}\), so it is \(V^{2,2}\). If \(\Xi=0\), then \(U^{3,1}=0\) and \(U^{1,3}=0\), so every \(\overline\nabla_u\) kills \(U^{2,2}\), which is therefore zero. The ranks of the Hodge pieces of \(\mathbb U\) are constant on \(B'\). ∎

### Cyclotomic automorphisms

::: lemma cyclotomic-higgs The cyclotomic case

In [@weight-four-higgs], suppose further that \(\mathbb V\) carries a flat automorphism \(\sigma\) of Hodge structures of odd prime order \(\ell\), preserving the polarization, and that \(V^\sigma=0\). Then condition 2 may be replaced by the requirement that, at the point \(b\) of condition 1, the complex vector space

\[
\left\{\Xi\in\operatorname{End}(V^{3,1}_b):\ \Xi^{\mathsf T}\cdot \theta_{u,v}=\theta_{u,v}\cdot \Xi\ \text{for all }u,v\right\}
\]

has dimension \((\ell-1)/2\).

:::

*Proof.* The subalgebra \(K=\mathbb Q[\sigma]\) generated by \(\sigma\) is isomorphic to \(\mathbb Q(\zeta_\ell)\), since the cyclotomic polynomial \(\Phi_\ell\) is irreducible and \(V^\sigma=0\). The adjoint involution sends \(\sigma\) to \(\sigma^{-1}\), so every element of the totally real field

\[
K^+=\mathbb Q[\sigma+\sigma^{-1}],\qquad [K^+:\mathbb Q]=(\ell-1)/2,
\]

is self-adjoint, flat and of Hodge type \((0,0)\). Its restriction to \(V^{3,1}\) therefore satisfies the displayed equations. At least one character from each nontrivial inverse pair occurs in \(V^{3,1}\). Indeed, if both were absent there, complex conjugation would exclude both from \(V^{1,3}\), and the spanning condition would exclude both from \(V^{2,2}\), contradicting the rational \(K\)-module structure of \(V\). Thus the restriction of \(K^+\otimes_{\mathbb Q}\mathbb C\) to \(V^{3,1}\) is injective. The dimension hypothesis says that it is the whole solution space. By semicontinuity, the same equality and the spanning condition hold on a nonempty open subset of \(B\).

Let \(B'\to B\) be dominant, and let \(\Pi\) be the rational orthogonal projector onto a sub-variation over \(B'\). At a submersive point over this open subset, \(\Pi|_{V^{3,1}}\) is scalar on each pair of inverse characters. Since \(\Pi^2=\Pi\), each scalar is zero or one. Complex conjugation gives the same scalar on the corresponding part of \(V^{1,3}\), and commutation with the Higgs maps and the spanning condition give it on \(V^{2,2}\). Hence \(\Pi\) itself lies in \(K^+\otimes_{\mathbb Q}\mathbb C\). Both \(\Pi\) and \(K^+\) act on the rational local system, so

\[
\Pi\in(K^+\otimes_{\mathbb Q}\mathbb C)\cap\operatorname{End}_{\mathbb Q}(V)=K^+.
\]

A field has no idempotents other than zero and one. The rank of the sub-variation is constant, proving the assertion. ∎

::: remark higgs-applications Symmetry families

The [symmetry families of Chapter 13](13-hodge-families.md) illustrate both weights. The weighted threefolds use moving curves, and the proof for [@paired-exchange] applies [@weight-four-higgs] to moving surfaces.

:::
