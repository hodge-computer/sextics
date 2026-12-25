# 3D. Hodge loci of surface sections

[Previous: quadratic nets and pair correspondences](03c-quadratic-nets.md) · [Contents](README.md) · [Next: families, representations and deformation](04-known-locus-and-frontier.md)

A divisor class on a surface section of a Calabi–Yau threefold stays algebraic along a locus of sections. When a symmetry moves the holomorphic three-form, the invariant part of this locus has positive expected dimension. Curves in the class then move on the threefold, and the derivative of their Abel–Jacobi images is a trace on an Artinian algebra. If the invariant variation of Hodge structure has no proper sub-variation, one nonzero derivative supports the whole invariant sector of the third cohomology on a divisor.

Moving cycles along Hodge loci is the strategy of [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), and the loci of surface sections of a Calabi–Yau threefold are studied in [Voisin, §2](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf). Chapter 3B follows the same strategy with explicitly constructed curves. This chapter applies it to weighted sextic threefolds with an order-three symmetry that moves the holomorphic three-form, and then to sextic fourfolds with a paired sign and such a symmetry. §3D.6 counts sections and classes of other characters, and applies the method to an order-three symmetry that fixes the three-form. §3D.7 proves the criterion and the theorem of §3D.4 again, using Hodge theory only for the first cohomology of curves. §3D.8 applies the method directly to a family of fourfolds invariant under the paired signs and two coordinate exchanges: Hodge classes on a second smooth sextic are cut by a quadric section with six nodes, common to the two fourfolds, that moves in a pencil.

## 3D.1 Invariant sections and the dimension count

Let \(S=\mathbb C[z_0,\ldots,z_4]\) have weights \((w_0,\ldots,w_4)\) and put \(d=w_0+\cdots+w_4\). Let a finite abelian group \(G\) act diagonally, and let \(\delta\) be the product of the characters of the variables. For a character \(\chi\), the superscript \([\chi]\) denotes the \(\chi\)-isotypic part, and the superscript \(G\) the invariants.

Let \(F\in S_d^G\) define a quasismooth threefold \(T\subset\mathbb P(w_0,\ldots,w_4)\) that avoids the singular locus. It is a smooth Calabi–Yau threefold. With \(R(F)=S/J(F)\), the weighted residue theorems of [Dolgachev, §4.2–4.3](https://sites.lsa.umich.edu/idolga/wp-content/uploads/sites/1334/2024/08/weighted82.pdf) give

\[
H^{3-j,j}(T)\simeq R(F)_{jd},
\]

and the residue of \(B\,\Omega/F^{j+1}\) has character \(\chi(B)\delta\). Thus \(G\) acts on \(H^{3,0}(T)\) through \(\delta\), and \(H^{2,1}(T)^G\simeq R(F)_d^{[\delta^{-1}]}\).

Let \(h\in S_e^G\), with \(0<e<d\), cut a smooth surface \(D=T\cap\{h=0\}\). Then \(K_D=N_{D/T}=\mathcal O_D(e)\) and \(H^1(D,\mathcal O_D)=0\). The invariant first-order motions of \(D\) in \(T\) and the invariant holomorphic two-forms are

\[
H^0(N_{D/T})^G=S_e^G/\mathbb Ch,
\qquad
H^{2,0}(D)^G\simeq(S_e/\mathbb Ch)^{[\delta^{-1}]},
\]

the second through the residues of \(\sigma\,\Omega/(Fh)\).

Let \(\lambda\) be a \(G\)-invariant divisor class on \(D\). Its flat transport to \(T\cap\{h+\varepsilon L=0\}\) stays of type \((1,1)\) to first order exactly when \(L\) lies in the kernel of

\[
\operatorname{NL}_\lambda:S_e^G\longrightarrow\bigl(H^{2,0}(D)^G\bigr)^\vee,
\qquad
\operatorname{NL}_\lambda(L)(\sigma)=\langle\overline\nabla_L\lambda,\sigma\rangle .
\]

Modulo rescaling of \(h\), the expected dimension of the locus of invariant sections on which \(\lambda\) stays algebraic is therefore

\[
n-c=\dim S_e^G-1-\dim(S_e/\mathbb Ch)^{[\delta^{-1}]} .
\]

For \(\delta=1\) the two spaces coincide and the count is zero. This is necessary: the invariant part of \(H^3(T)\) then contains \(H^{3,0}(T)\), and for a general member of a family with irreducible invariant variation no nonzero part of it is supported on a divisor. For \(\delta\ne1\) the count is \(\dim S_e^G-1-\dim S_e^{[\delta^{-1}]}\). For invariant classes on invariant sections, a positive count therefore requires a symmetry that moves the holomorphic three-form. §3D.6 counts sections and classes of other characters, where it does not.

**Integration lemma.** Suppose \(\operatorname{NL}_\lambda\) is surjective. Near \((F,h)\), the pairs \((F',h')\) of invariant polynomials for which \(\lambda\) remains of type \((1,1)\) form a smooth family. It is submersive over the invariant \(F'\), with fibers of dimension \(n-c\) modulo rescaling. On it \(\lambda\) is the class of a unique line bundle \(\mathcal L'\), which is \(G\)-invariant, and for large \(m\) the curves of \(|\mathcal L'(m)|\) form a projective bundle over it. This bundle is an open subset, in the classical topology, of the relative Hilbert scheme of curves in the surfaces \(D'\), and that scheme is smooth along it.

**Proof.** The locus is the zero set of a holomorphic section of the bundle with fibers \(H^{0,2}(D')^G\): the \((0,2)\)-part of the flat transport of \(\lambda\). Its derivative is \(\overline\nabla\lambda\), as in [Voisin, §2, Lemma 2](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf). By hypothesis this derivative is already surjective on the directions in which only \(h\) moves. That gives smoothness and both dimension statements. A class of type \((1,1)\) is the class of a line bundle. It is unique because \(H^1(\mathcal O_{D'})=0\), hence invariant. Serre vanishing and base change give the projective bundle.

The bundle maps injectively and holomorphically to the relative Hilbert scheme of curves in the surfaces \(D'\), over the space of invariant pairs. Let \(\Gamma'\subset D'\) be one of its curves. A tangent vector to that scheme at \(\Gamma'\) lies over a tangent vector to the space of pairs along which the class of \(\Gamma'\) stays of type \((1,1)\) to first order, that is, over a tangent vector to the smooth family. The tangent vectors lying over zero form \(H^0(N_{\Gamma'/D'})\). Its dimension is \(h^0(\mathcal L'(m))-1\), that of the linear system, again because \(H^1(\mathcal O_{D'})=0\). The tangent space of the Hilbert scheme at \(\Gamma'\) therefore has at most the dimension of the bundle. So the scheme is smooth there, and the bundle is a neighborhood of \(\Gamma'\) in it. ∎

## 3D.2 Two trace formulas

Suppose

\[
F=f_1g_1+f_2g_2+hk
\]

with homogeneous \(f_i\), \(g_i\) and \(k\), not assumed to be eigenvectors of \(G\), and suppose that \(C=V(f_1,f_2,h)\) is a smooth curve. It lies on \(D\). Along \(C\) we have \(dF=g_1\,df_1+g_2\,df_2+k\,dh\), and \(D\) is smooth, so \(g_1\) and \(g_2\) have no common zero on \(C\). Hence

\[
\mathcal A=S/(f_1,f_2,g_1,g_2,h)
\]

is an Artinian complete intersection, with one-dimensional socle in degree \(d+e\). Let \(\tau:\mathcal A_{d+e}\to\mathbb C\) be a nonzero linear form.

**Obstruction lemma.** Let \(A\in S_d\) and \(L,\sigma\in S_e\). On \(V(F+\varepsilon A,\ h+\varepsilon L)\), the first-order obstruction to the class of \(C\) remaining of type \((1,1)\), paired with the two-form of numerator \(\sigma\), is a fixed nonzero multiple of

\[
\tau\bigl((A-kL)\,\sigma\bigr).
\]

In particular \(\operatorname{NL}_{[C]}(L)(\sigma)\) is a nonzero multiple of \(\tau(kL\sigma)\).

**Proof.** Let \(\rho\in H^1(T_D)\) be the Kodaira–Spencer class of the deformation and \(\omega\) the two-form. The intersection form is flat and \(F^2\) is orthogonal to \(F^1\), so

\[
\langle\overline\nabla[C],\omega\rangle=-\langle\overline\nabla\omega,[C]\rangle=-\int_C(\rho\mathbin{\lrcorner}\omega)|_C .
\]

The integrand depends only on the image of \(\rho|_C\) in \(H^1(N_{C/D})\). That image is the class of the differences of local first-order deformations of \(C\) inside the moving surface. The normal bundle of \(C\) in the ambient space is \(\mathcal O_C(\deg f_1)\oplus\mathcal O_C(\deg f_2)\oplus\mathcal O_C(e)\), and a normal field \((u_1,u_2,u_3)\) follows the deformation when

\[
u_3=-L,\qquad g_1u_1+g_2u_2+ku_3=-A .
\]

Take \(u_2=0\) where \(g_1\ne0\), and \(u_1=0\) where \(g_2\ne0\). The two solutions differ by \((kL-A)/(g_1g_2)\) times the generator \((g_2,-g_1)\) of \(N_{C/D}\simeq\mathcal O_C(\deg f_1+\deg f_2-d)\). Multiplication by \(\sigma\) gives the Čech class of

\[
\frac{(kL-A)\,\sigma}{g_1g_2}\quad\text{in}\quad H^1(C,K_C),\qquad K_C=\mathcal O_C(\deg f_1+\deg f_2+e-d).
\]

The trace of such a class is a nonzero multiple of \(\tau\) of its numerator. Indeed \(g_1,g_2\) is a regular sequence on the coordinate ring of \(C\), so the class determines its numerator in \(\mathcal A\), and both spaces are one-dimensional. ∎

**Derivative lemma.** Let \(\lambda\) be a divisor class on \(D\), and let \(h_s\) be a family of sections of the fixed \(T\) along which \(\lambda\) stays algebraic, with tangent \(L\) at \(h\). Let \(\Gamma_s\) be a curve of class \(\lambda+mH\) on \(D_s\), for \(m\) large, and let \(\nu(s)\) be the Abel–Jacobi image of \(\Gamma_s-\Gamma_{s_0}\), for a fixed \(s_0\). This cycle is homologous to zero on \(T\), and \(\nu(s)\) does not depend on the choice of \(\Gamma_s\), because the curves of one class on \(D_s\) are linearly equivalent. For \(A\in S_d\), with class \(\eta_A\in H^{2,1}(T)\), the number

\[
\langle d\nu(L),\eta_A\rangle
\]

is a fixed nonzero multiple of the obstruction of \(\lambda\) on \(V(F+\varepsilon A,\ h)\), paired with the two-form of numerator \(L\). For \(\lambda=[C]\) it is a nonzero multiple of \(\tau(AL)\).

**Proof.** Let \(\Gamma\) be a smooth curve of the class moving with \(D_s\), with normal field \(v\in H^0(N_{\Gamma/T})\) over \(L|_\Gamma\). By Griffiths's formula for the differential of the Abel–Jacobi map (compare [Voisin, §2, Lemma 7](https://www.cmls.polytechnique.fr/perso/voisin/Articlesweb/griffithsgroup.pdf), which computes the derivative of this normal function),

\[
\langle d\nu(L),\eta\rangle=\int_\Gamma(v\mathbin{\lrcorner}\eta)|_\Gamma .
\]

Since \(H^1(K_D)=0\), the restriction of \(\eta\) to \(D\) lifts to a class \(\widetilde\eta\) in \(H^1(N_{D/T}^*\otimes\Omega^1_D)\), through

\[
0\longrightarrow N_{D/T}^*\otimes\Omega_D^1\longrightarrow\Omega_T^2|_D\longrightarrow K_D\longrightarrow0 .
\]

The lift is unique up to the image of \(H^0(K_D)\) under the connecting map. That map is contraction with the extension class of the conormal sequence, so the image of a two-form \(\omega\) changes \(L\,\widetilde\eta\) by \(\pm\rho_L\mathbin{\lrcorner}\omega\), where \(\rho_L\) is the Kodaira–Spencer class of the motion \(L\). The integral below then changes by \(\pm\langle\overline\nabla_L[\Gamma],\omega\rangle\), which is zero because the class of \(\Gamma\) stays of type \((1,1)\) along \(h_s\). So the integral does not depend on the lift.

For a local section \(dh\wedge\beta\) of the subbundle, \((v\mathbin{\lrcorner}(dh\wedge\beta))|_\Gamma=L\,\beta|_\Gamma\), because \(dh\) vanishes on the tangent directions of \(\Gamma\). Hence

\[
\langle d\nu(L),\eta\rangle=\int_D L\,\widetilde\eta\cup[\Gamma],
\]

and the part \(mH\) of \([\Gamma]\) contributes nothing, because complete-intersection curves of \(T\) move in a rational family. Contraction with the holomorphic three-form identifies the sequence above with \(0\to T_D\to T_T|_D\to N_{D/T}\to0\), and \(\eta_A\) with the Kodaira–Spencer class of \(F+\varepsilon A\). A lift of its restriction to \(H^1(T_D)\) is the Kodaira–Spencer class \(\rho\) of \(V(F+\varepsilon A,h)\), and \(L\,\widetilde\eta\) becomes a constant multiple of \(\rho\mathbin{\lrcorner}\omega_L\), where \(\omega_L\) is the two-form of numerator \(L\). The pairing is thus \(\int_D(\rho\mathbin{\lrcorner}\omega_L)\cup\lambda\), which the obstruction lemma computes. ∎

**Orbit sums.** Suppose the translates \(\gamma C\), \(\gamma\in G\), are pairwise disjoint, and put \(E=\sum_\gamma\gamma C\). For invariant \(L\), and for \(\sigma\) and \(A\) of character \(\delta^{-1}\), every translate contributes equally to the two pairings. The formulas \(\tau(kL\sigma)\) and \(\tau(AL)\) therefore hold for \(E\), up to the factor \(|G|\).

## 3D.3 One moving class and the Higgs field

**Higgs lemma.** Let \(\mathbb V\) be a polarized rational variation of Hodge structure of weight three over a smooth connected base \(B\), with Hodge types contained in \(\{(2,1),(1,2)\}\). For a tangent vector \(v\) at \(b\), the map \(\overline\nabla_v:V^{2,1}_b\to V^{1,2}_b\simeq(V^{2,1}_b)^\vee\) is a symmetric bilinear form \(H_v\) on \(V^{2,1}_b\). Suppose that at one point the only endomorphisms \(P\) of \(V^{2,1}_b\) with

\[
P^{\mathsf T}H_v=H_vP\quad\text{for all }v
\]

are the scalars. Then on every connected finite étale cover of a dense open subset of \(B\), the pullback of \(\mathbb V\) has no rational sub-variation other than zero and itself.

**Proof.** The condition fails only on a proper closed analytic subset, so it holds at some point of the given open subset. A rational sub-variation has an orthogonal complement for the polarization, and the projector onto it is flat, self-adjoint and of type \((0,0)\). Flatness makes it commute with every \(\overline\nabla_v\). Self-adjointness makes its action on \(V^{1,2}\) the transpose of its action \(P\) on \(V^{2,1}\). Hence \(P^{\mathsf T}H_v=H_vP\), so \(P\) is a scalar idempotent: zero or the identity. By conjugation the same holds on \(V^{1,2}\). ∎

For a sector at a Fermat member, the [sector alternative of Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors) gives the same conclusion from a matching condition on monomials, with Hodge symmetry in place of the polarization. §3D.7 proves the criterion below from that condition and the first cohomology of curves.

**Moving-class criterion.** Let \(\mathcal B\) be an irreducible family of invariant polynomials \(F\) as in §3D.1, with \(\delta\ne1\), all defining smooth threefolds. Suppose that

1. at one member there are an invariant section \(h\) and an invariant divisor class \(\lambda\) on \(D\) with \(\operatorname{NL}_\lambda\) surjective, together with \(L\in\ker\operatorname{NL}_\lambda\) and \(A\in S_d^{[\delta^{-1}]}\) for which the pairing of the derivative lemma is nonzero;
2. at one member the hypothesis of the Higgs lemma holds for \(\mathbb V=(R^3p_*\mathbb Q)^G\) over \(\mathcal B\).

Then for \(T\) in a nonempty Zariski-open subset of \(\mathcal B\) there are a smooth projective curve \(\Lambda\) and a correspondence \(\Gamma\) with

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^G .
\]

In particular \(H^3(T,\mathbb Q)^G\subset N^1_{\text{a}}H^3(T,\mathbb Q)\).

In Jacobian rings the forms of the second hypothesis are \(H_A(B,B')=\operatorname{soc}(ABB')\) on \(R(F)_d^{[\delta^{-1}]}\), for the \(A\in R(F)_d^G\) tangent to \(\mathcal B\).

**Proof.** By the integration lemma, the pairs carrying the class form a smooth family that is submersive over \(\mathcal B\) near the first member, with a projective bundle of curves of class \(\lambda+mH\), and this bundle is open in the relative Hilbert scheme of curves in the surfaces. Let \(\mathcal H\) be the irreducible component of that scheme containing it. It is an algebraic family of curves on the threefolds, and its image in \(\mathcal B\) contains a nonempty Zariski-open subset. The pairing is nonzero, so \(L\) is not a multiple of \(h\) and the fibers of the smooth family over \(\mathcal B\) have positive dimension. Cut \(\mathcal H\) by hypersurfaces through a point of the bundle over the first member, chosen so that the result has relative dimension one over \(\mathcal B\) near that point and its fiber there is tangent to a lift of \(L\). After a finite étale cover of an open subset of \(\mathcal B\), complete and normalize the parameter curves. The result is a family of smooth projective curves \(\Lambda\) with a relative correspondence \(\Gamma\) to the threefolds. By the derivative lemma its Abel–Jacobi map is not constant near the first member, and its derivative pairs nontrivially with \(H^{2,1}(T)^G\). The image of \(\pi_G\circ\Gamma_*\), with \(\pi_G\) the averaging projector, is therefore a nonzero rational sub-variation of the pullback of \(\mathbb V\). Since \(\delta\ne1\), \(\mathbb V\) has no \((3,0)\)-part, and by the Higgs lemma the sub-variation is everything. ∎

## 3D.4 Order-three weighted sextics

Let \(\omega\) be a primitive cube root of unity and let

\[
g=(\omega^2,\omega^2,\omega,1;1)
\]

act on \(\mathbb P(1,1,1,1,2)\) with coordinates \((x_0,x_1,x_2,x_3;w)\).

**Order-three weighted threefold theorem.** Let \(T\subset\mathbb P(1,1,1,1,2)\) be a quasismooth sextic with \(g\)-invariant equation. Then

\[
H^3(T,\mathbb Q)^g\subset N^1_{\text{a}}H^3(T,\mathbb Q).
\]

More precisely, the projector of \(H^*(T,\mathbb Q)\) onto \(H^3(T,\mathbb Q)^g\), zero in the other degrees and on the other eigenspaces, is cohomologous to a rational algebraic cycle supported on \(Z\times Z\) for some divisor \(Z\subset T\).

As in [Chapter 3B, §3B.1](03b-weighted-threefolds.md), \(T\) avoids the weighted vertex and is a smooth Calabi–Yau threefold with \(h^{2,1}=103\). Here \(\delta=\omega^5=\omega^2\). The Jacobian ring gives the Hodge numbers of the three eigenspaces:

| Eigenvalue of \(g\) | \((h^{3,0},h^{2,1},h^{1,2},h^{0,3})\) |
| --- | --- |
| \(1\) | \((0,33,33,0)\) |
| \(\omega\) | \((0,35,35,1)\) |
| \(\omega^2\) | \((1,35,35,0)\) |

The theorem concerns the first row. Its Hodge type predicts divisor support; the proof supplies it.

**The count.** Take cubic sections, \(e=3\). There are nine invariant cubic monomials and seven of character \(\omega=\delta^{-1}\), so

\[
n-c=9-1-7=1 .
\]

A surjective \(\operatorname{NL}_\lambda\) leaves a one-parameter family of sections of each threefold.

**A seed.** Let \(F_0=x_0^6+x_1^6+x_2^6+x_3^6+w^3\) be the Fermat member, let \(b\) be an invariant cubic, and put \(F_b=F_0+b^2\). Choose \(r^3=2\) and \(i^2=-1\), and set

\[
\begin{aligned}
f_1&=x_0^2-r\,x_1x_3,&g_1&=x_0^4+r\,x_0^2x_1x_3+r^2x_1^2x_3^2,\\
f_2&=w+x_2^2,&g_2&=w^2-w\,x_2^2+x_2^4,\\
h&=b-i(x_1^3+x_3^3),&k&=b+i(x_1^3+x_3^3).
\end{aligned}
\]

Then \(F_b=f_1g_1+f_2g_2+hk\). On the del Pezzo fourfold \(F_0+t^2=0\) in \(\mathbb P(1,1,1,1,2,3)\), the equations \(f_1=f_2=t-i(x_1^3+x_3^3)=0\) define a surface of Aoki–Shioda type, as in [Braun–Fortin–Lopez Garcia–Villaflor Loyola, §2.2](https://arxiv.org/abs/2401.00470), and \(T_b\) is its section \(t=b\). Put

\[
D=V(F_b,h),\qquad C=V(f_1,f_2,h),\qquad E=C+gC+g^2C .
\]

The polynomials \(f_1\) and \(f_2\) are not eigenvectors of \(g\), while \(h\) is invariant. Thus \(D\) and the divisor \(E\) are invariant, and \(C\) is not.

For general \(b\) the threefold \(T_b\), the surface \(D\) and the curve \(C\) are smooth, and the three translates of \(C\) are disjoint. Indeed \(T_0\) is the Fermat member. The surface \(D\) is the section \(h=0\) of \(\{x_0^6+x_2^6+w^3=2x_1^3x_3^3\}\), whose only singular points are the two points where \(x_1\) or \(x_3\) is the only nonzero coordinate. The invariant cubics have no common zero on that threefold, so a general \(h\) avoids the two points and cuts a smooth surface. After elimination of \(w\), the curve \(C\) is the intersection of a quadric cone and a cubic in \(\mathbb P^3\), and it is smooth for the same reason. Two translates can meet only at the same two points.

**Finite results.** The verifier [`scripts/verify-hodge-locus-span.py`](../scripts/verify-hodge-locus-span.py) reconstructs the algebra \(\mathcal A\), its trace and the pairings of §3D.2 modulo \(109\), with \(r=57\), \(i=33\) and

\[
b=5x_0^3+10x_0^2x_1+25x_0x_1^2+20x_0x_2x_3+30x_1^3+25x_1x_2x_3-25x_2^3-20x_3^3+10x_3w ,
\]

and the Higgs forms at the Fermat member. It reads no witness data. Run it with Python and NumPy:

```sh
python3 scripts/verify-hodge-locus-span.py
```

| Calculation | Result |
| --- | --- |
| Length and socle degree of \(\mathcal A\) | \(96\) and \(9\) |
| Rank of \(\tau(kL\sigma)\), for the nine \(L\in S_3^g\) and the seven \(\sigma\in S_3^{[\omega]}\) | \(7\) |
| Rank after adjoining the row \(L\mapsto\tau(x_2x_3^3w\,L)\) | \(8\) |
| Matrices \(P\) with \(P^{\mathsf T}H_m=H_mP\) for the \(35\) invariant monomials \(m\) at \(F_0\) | the scalars |

The first three lines are computed at a prime of \(\mathbb Q(r,i)\) above \(109\). Length \(96\) there is the length in characteristic zero, so \(\mathcal A\) and \(\tau\) reduce well, and a rank modulo the prime is a lower bound for the rank in characteristic zero. Rank eight says that \(\operatorname{NL}_E\) is surjective and that \(\tau(x_2x_3^3w\,L)\ne0\) for some \(L\) in its kernel. Both are open conditions on \(b\), so they hold together with the smoothness conditions for general \(b\).

For the last line, the Jacobian ring of \(F_0\) is \(\mathbb C[x,w]/(x_0^5,\ldots,x_3^5,w^2)\) with its monomial basis: 33 monomials of degree six and character \(\omega\), and 35 invariant ones. For an invariant monomial \(m\), the form \(H_m(a,b)\) is one if \(abm=x_0^4x_1^4x_2^4x_3^4w\) and zero otherwise. Each entry of \(P^{\mathsf T}H_m=H_mP\) therefore identifies two entries of \(P\) or annihilates one. Over the 35 monomials these relations leave a single free class of entries, the diagonal.

For the seed, the sequence

\[
0\longrightarrow\mathcal O_D(4)\longrightarrow\mathcal O_D(E+4H)\longrightarrow\bigoplus_{j}\mathcal O_{g^jC}(2)\longrightarrow0
\]

shows that \(m=4\) suffices in the integration lemma: the higher cohomology of \(\mathcal O_D(E+4H)\) vanishes, it has \(69\) sections, and its curves have degree \(54\) and arithmetic genus \(208\).

**Proof of the theorem.** The seed and the finite results verify the hypotheses of the moving-class criterion for the family of all smooth invariant sextics, with \(\lambda=[E]\), the orbit-sum formulas of §3D.2 and \(A=x_2x_3^3w\). The criterion gives a nonempty Zariski-open set \(\mathcal U\) of invariant sextics and, for \(T\in\mathcal U\), a smooth projective curve \(\Lambda\), possibly disconnected, and a correspondence \(\Gamma\) with \(\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^g\). Put \(\pi_g=(1+g+g^2)/3\). To apply [§3.6](03-geometric-support.md#projectors-from-curve-correspondences) we must remove the action of \(\pi_g\) on even cohomology.

Weighted weak Lefschetz gives \(H^{2k}(T)=\mathbb QH^k\) and \(H^1(T)=0\), and \(\int_T H^3=3\). The projector onto \(H^3(T)^g\) is the class of the relative algebraic cycle

\[
\pi_g-\sum_{k=0}^3\pi_{2k},\qquad
\pi_{2k}=\tfrac13\,\mathrm{pr}_1^*H^{3-k}\cdot\mathrm{pr}_2^*H^k,
\]

over the connected family of all smooth invariant sextics. It is self-adjoint, and all of \(H^3(T)\) is primitive. The curve correspondence therefore gives a representative supported on the square of a divisor on each member of \(\mathcal U\). Supported-projector specialization in §3.6 extends the conclusion to every member. ∎

**Remark: the same theorem through a Fano fourfold.** The moving curves can also be obtained from Hodge classes on a fourfold containing \(T\), as in [Voisin, Proposition 2.1](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). The proof above does not use this route. It is sketched here.

*The extension.* Give \(t\) weight three and trivial character. For an invariant cubic \(a\), the sextic \(\widetilde F=F+ta+t^2\) defines a fourfold \(Y\subset\mathbb P(1,1,1,1,2,3)\) with \(T=Y\cap\{t=0\}\). It is the double cover of \(\mathbb P(1,1,1,1,2)\) branched along \(a^2=4F\). Neither singular point of the ambient space lies on \(Y\), so a quasismooth \(Y\) is a smooth del Pezzo fourfold of degree one. Its rational Hodge classes of degree four are algebraic by the [corollary of Chapter 3, §3.2](03-geometric-support.md), and \(H^3(Y)=0\). With \(R=R(\widetilde F)\), residues give \(H^{4-p,p}(Y)_{\mathrm{prim}}\simeq R_{6p-3}\), and the invariant classes have numerators of character \(\omega\). The invariant Hodge numbers are \((h^{3,1},h^{2,2}_{\mathrm{prim}},h^{1,3})=(7,52,7)\).

*Hodge loci.* The fourfolds through \(T\) are deformed by \(\widetilde F+\varepsilon tK\), with \(K\) an invariant cubic in \((x,w,t)\). A class whose \((2,2)\)-part is represented by \(Q\in R_9^{[\omega]}\) stays of type \((2,2)\) to first order when \(K\) lies in the kernel of

\[
\mu_Q:K\longmapsto[tKQ]\in R_{15}^{[\omega]} .
\]

Modulo the Jacobian ideal the source has dimension nine and the target seven. When \(\mu_Q\) is surjective, the Hodge locus of a rational Hodge class is therefore smooth of dimension two. Relative Hilbert schemes have countably many components, so by Baire's theorem the algebraic representatives of the class form algebraic families over a dense open subset of that locus. They restrict to a moving family of one-cycles on \(T\).

*The derivative.* If \(tKQ=\sum_zc_z\,\partial_z\widetilde F\), the derivative of the Abel–Jacobi images of the restricted cycles is a nonzero multiple of

\[
\beta_Q(K)=\bigl[c_t|_{t=0}\bigr]\in R(F)_{12}^{[\omega]}\simeq H^{1,2}(T)^g .
\]

This is the weighted form of [Voisin, §§2.12–2.15](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf). The Abel–Jacobi image is read from the extension \(0\to H^3(T)\to H^4(Y,T)\to H^4(Y)\): it is the difference of a lift of the class to \(F^2H^4(Y,T)\) and a rational lift. The threefold does not move, so the rational lift is flat, and the derivative is the class in \(H^3(T)/F^2H^3(T)\) of the derivative of the first lift. The Hodge filtration is the filtration by order of pole. Take the lift given by the pair \((Q\,\Omega/\widetilde F^3,0)\) of rational forms on the ambient space and on \(\{t=0\}\). Griffiths's reduction with the vector field \(\sum_zc_z\partial_z\) lowers the pole order of the term \(tKQ\,\Omega/\widetilde F^4\) of its derivative. The exact term restricts to \(\{t=0\}\) as the form of numerator \(c_t|_{t=0}\) and pole order three, since \(t\) and \(dt\) vanish there. The class does not depend on the choice of the \(c_z\), because the partial derivatives form a regular sequence, and it vanishes on the rescaling direction \(K=\partial_t\widetilde F\).

*Density.* For surjective \(\mu_Q\), Green's density criterion, as in [Voisin, §2.17](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf), makes the rational Hodge classes dense among the real classes of type \((2,2)\) on the nearby fourfolds through \(T\). The inclusion of \(\beta_Q(\ker\mu_Q)\) in the divisor-supported part of \(H^{1,2}(T)^g\) is a Zariski-closed condition on \(Q\) in the bundle of the spaces \(R_9^{[\omega]}\), over the pairs \((a,Q)\) with \(\mu_Q\) surjective. It therefore extends from rational Hodge classes to every such pair. Surjectivity of \(\mu_Q\) and \(\beta_Q\ne0\) are open conditions on \((F,a,Q)\). One such triple therefore gives a nonzero divisor-supported part of \(H^3(T)^g\) on a nonempty open set of threefolds, and the Higgs lemma applies to it as in the moving-class criterion.

*Two witnesses.* The verifier of this section reconstructs \(\mu_Q\), its kernel and the classes \(\beta_Q(K)\) modulo \(109\) in two cases. At the Fermat member, take

\[
a=5\bigl(x_0^3+x_1^3+x_2^3+x_3^3+x_0x_2x_3+x_1x_2x_3+x_3w\bigr),\qquad Q=x_2w^4 .
\]

Modulo five the fourfold is \(F_0+t^2=0\), so it is smooth. The map \(\mu_Q\) has rank seven, and \(\beta_Q(\ker\mu_Q)\) has dimension two and a nonzero coefficient on each of the 33 standard monomials of \(R(F_0)_{12}^{[\omega]}\). These three statements persist in characteristic zero. The diagonal automorphisms \(\mu_6^4\times\mu_3\) of the Fermat sextic preserve the divisor-supported part and act on those monomials through pairwise distinct characters, so the divisor-supported part of \(H^{1,2}(T)^g\) is everything at the Fermat member. Moreover the translates of \(\beta_Q(\ker\mu_Q)\) are the spaces \(\beta_{Q'}(\ker\mu_{Q'})\) of the translated pairs \((a',Q')\). That finitely many such spaces span is an open condition on \(F\), so the same holds for general \(F\). This argument needs no Higgs lemma.

For the seed of this section, write \(F_b+2bt+t^2=(t+h)(t+k)+f_1g_1+f_2g_2\), and let \(Q\) be the part of character \(\omega\) of the Jacobian determinant of \((f_1,g_1,f_2,g_2,t+h,t+k)\). As in [Villaflor Loyola, Theorem 1](https://arxiv.org/abs/1812.03964), it represents the invariant part of the class of the surface \(f_1=f_2=t+h=0\). The substitution \(t\mapsto t-b\) carries this fourfold and this surface to the fourfold \(F_0+t^2=0\) and the surface of the seed. Modulo \(109\), \(\mu_Q\) has rank seven, and its kernel is spanned by \(\partial_t\widetilde F\), by \(h-k\), and by one further direction. On \(h-k\) the class \(\beta_Q\) vanishes: the move \((h,k)\mapsto(ch,k/c)\) changes the fourfold and keeps the curve. On the further direction, the pairing of \(\beta_Q\) with \(A\in R(F_b)_6^{[\omega]}\) through the socle of \(R(F_b)\) is proportional to \(A\mapsto\tau(AL)\), for \(L\) in the kernel of \(\operatorname{NL}_E\). At that prime the two routes compute the same Abel–Jacobi derivative on this seed.

The count \(9-7\) is the fourfold counterpart of the count of §3D.1, and it also vanishes when the symmetry fixes the holomorphic three-form. This route needs the Hodge conjecture on the fourfold and the density argument, which the proof above avoids.

## 3D.5 Sextic fourfolds with a paired sign and an order-three symmetry

The [paired-sign pencil](03b-weighted-threefolds.md#the-paired-sign-pencil) takes the support statement of §3D.4 to fourfolds.

**Corollary (invariant sector).** Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic with coordinates \((x_0,x_1,x_2,x_3,u,v)\). Suppose \(F\) is invariant under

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

*Proof.* Take \(\lambda=v/u\). On the weighted quotient \(T_\lambda\), the action of \(\gamma\) is the action \(g\) of §3D.4. The order-three weighted threefold theorem gives \(H^3_\eta(T_\lambda)^g=0\). Apply the pencil corollary with \(e=(1+\gamma+\gamma^2)/3\). ∎

In the coordinates of this book, take \((u,v)=(X_2,Y_2)\) and \((x_0,x_1,x_2,x_3)=(X_0,X_1,Y_0,Y_1)\). Then \(\beta\) is the paired sign \(s_2\) and

\[
\gamma=\operatorname{diag}(\omega^2,\omega^2,1,\omega,1,1)
\quad\text{on}\quad(X_0,X_1,X_2,Y_0,Y_1,Y_2).
\]

Of the 85 invariant monomials, 45 are \(Y\)-even. A \(Y\)-odd numerator \(A\) is served when its residue is invariant, that is, when \(A\) is even in \((X_2,Y_2)\) and \(\gamma^*A=\omega A\). The support-to-certificate equivalence of [Chapter 1B](01-certificates.md) then gives a certificate for \(1\le q\le4\). The reduction of [Chapter 3, §3.5](03-geometric-support.md) extends this to larger pole orders once its auxiliary field is averaged over \(\langle\beta,\gamma\rangle\), which keeps the reduced target in the invariant sector.

**Example (three cyclic links).** Let \(\rho\) carry the coordinate plane of \((X_i,Y_i)\) to the next one cyclically, and take \(\omega=e^{2\pi i/3}\). The conjugates \(\gamma_i=\rho^i\gamma\rho^{-i}\) and the paired signs \(s_i\) generate, with \(\tau\), a diagonal group of projective order 72. Let \(P=\langle s_0,s_1,s_2\rangle\) and let \(h\) be the order-six element of [§4.2](04-known-locus-and-frontier.md#paired-signs-and-a-surface-quotient). Direct comparison of the diagonal entries gives, projectively,
\[
\gamma_{i+1}\gamma_i^{-1}=h^2,\qquad h^3=s_1\tau.
\]
Thus the group contains \(h\). Its invariant sextics are

\[
F=\sum_i\bigl(a_iX_i^6+b_iY_i^6\bigr)
+\sum_ic_i\,X_i^3X_{i+1}Y_iY_{i+1}
+\sum_ie_i\,X_i^2Y_{i-1}^2Y_i^2,
\]

with indices modulo three. On a character nontrivial on \(h^2\), the three values on the \(\gamma_i\) run through the three cube roots of unity. Hence precisely one \(\gamma_{i+1}\) acts trivially. If the character is trivial on \(P\), the invariant-sector corollary applies to this \(\gamma_{i+1}\) and the sign \(s_i\) of the pair it fixes pointwise.

For a smooth member the primitive \(\tau\)-invariants split as follows.

| Characters | Hodge numbers | Support |
| --- | --- | --- |
| Nontrivial on the paired signs | \((150,636,150)\) | [Paired signs, §3B.9](03b-weighted-threefolds.md#3b9-paired-signs) |
| Trivial on the paired signs and on \(h^2\) | \((22,74,22)\) | [Paired-sign sector theorem, §4.2](04-known-locus-and-frontier.md#paired-signs-and-a-surface-quotient) |
| Trivial on \(P\), nontrivial on \(h^2\) | \((36,156,36)\) | The invariant-sector corollary for \((s_i,\gamma_{i+1})\) |

The first two rows leave \((36,156,36)\) out of \((208,866,208)\). To see the individual multiplicities in the last row, count Fermat monomials with exponents \(0\le e_j\le4\) of sum \(6q\), odd total \(Y\)-degree and all three pair degrees even. The residue weights of \(\gamma_i\) modulo three are
\[
2(e_i+e_{(i+1)\bmod 3})+e_{i+3}+5,
\]
where \(5\) is the weight of the volume form. Each permutation of \((0,1,2)\) occurs \(6,26,6\) times for \(q=1,2,3\), respectively. Thus the last row consists of six characters of type \((6,26,6)\), two for each cyclic conjugate. These multiplicities are constant on the smooth locus by equivariant deformation. Taking the union of the supports in the three rows gives a divisor supporting all of \(H^4(X,\mathbb Q)^\tau\).

The member \(a_i=b_i=1\), \(c_i=\tfrac12\), \(e_i=0\) is smooth. Indeed, at a nonzero point where the gradient vanishes, let \(M>0\) be the largest modulus of a coordinate. If \(X_i\) attains it, then

\[
6X_i^5=-\tfrac12\bigl(3X_i^2X_{i+1}Y_iY_{i+1}+X_{i-1}^3Y_{i-1}Y_i\bigr)
\]

has modulus \(6M^5\) on the left and at most \(2M^5\) on the right. If \(Y_i\) attains it, then

\[
6Y_i^5=-\tfrac12\bigl(X_i^3X_{i+1}Y_{i+1}+X_{i-1}^3X_iY_{i-1}\bigr)
\]

has modulus \(6M^5\) on the left and at most \(M^5\) on the right. Both are impossible.

For this member take \(q=2\) and \(A=X_0^2X_1^2X_2^3Y_0^2Y_1^2Y_2\). The residue of \(A\Omega/F^3\) belongs to the last row. It is invariant under \(s_2\) and \(\gamma\).

## 3D.6 Other sectors and a symmetry that fixes the three-form

The count of §3D.1 concerns invariant classes on invariant sections. Neither restriction is needed. Without them, a symmetry that fixes the holomorphic three-form can also give a positive count, for the part of the cohomology on which it has no invariants.

**Sectors.** Let \(G\) act as in §3D.1, by pullback on cohomology. Let \(\Psi\) be a set of characters of \(G\) that contains \(\psi^a\) whenever it contains \(\psi\) and \(a\) is prime to \(|G|\). Then

\[
\pi_\Psi=\frac1{|G|}\sum_{\psi\in\Psi}\sum_{\gamma\in G}\psi(\gamma)^{-1}\gamma
\]

is an idempotent of \(\mathbb Q[G]\). For a rational Hodge structure \(H\) with an action of \(G\), write \(H_\Psi=\pi_\Psi H\). Over \(\mathbb C\) it is the sum of the eigenspaces with characters in \(\Psi\). By §3D.1,

\[
H^{3,0}(T)_\Psi=0\iff\delta\notin\Psi,
\qquad
H^{2,1}(T)_\Psi\simeq\bigoplus_{\psi\in\Psi}R(F)_d^{[\psi\delta^{-1}]} .
\]

Let \(h\in S_e\), with \(0<e<d\), have character \(\kappa\) and cut a smooth surface \(D\). Then \(D\) is \(G\)-stable, and so are the surfaces cut by \(h+\varepsilon L\) for \(L\in S_e^{[\kappa]}\). The residue of \(\sigma\,\Omega/(Fh)\) has character \(\chi(\sigma)\delta\kappa^{-1}\), so

\[
H^{2,0}(D)_\Psi\simeq\bigoplus_{\psi\in\Psi}(S_e/\mathbb Ch)^{[\psi\kappa\delta^{-1}]} .
\]

Let \(\lambda\) be a divisor class on \(D\) with \(\pi_\Psi\lambda=\lambda\). Its flat transport along these sections stays in the image of \(\pi_\Psi\). Eigenspaces pair to zero unless their characters are inverse to each other, and \(\Psi\) is stable under inversion, so the \((0,2)\)-part of the transport pairs to zero with every two-form outside \(H^{2,0}(D)_\Psi\). The first-order condition is thus the kernel of

\[
\operatorname{NL}_\lambda:S_e^{[\kappa]}\longrightarrow\bigl(H^{2,0}(D)_\Psi\bigr)^\vee,
\]

and the expected dimension, modulo rescaling of \(h\), is

\[
n-c=\dim S_e^{[\kappa]}-1-\sum_{\psi\in\Psi}\dim(S_e/\mathbb Ch)^{[\psi\kappa\delta^{-1}]} .
\]

For \(\Psi=\{1\}\) and \(\kappa=1\) this is the count of §3D.1.

**The criterion for a sector.** Suppose \(\delta\notin\Psi\). The integration lemma holds for the pairs \((F',h')\) with \(F'\) invariant and \(h'\) of character \(\kappa\), for a class with \(\pi_\Psi\lambda=\lambda\), and with \(H^{0,2}(D')_\Psi\) in place of \(H^{0,2}(D')^G\). Its line bundle need not be invariant, and no later step uses that. The moving-class criterion holds with \(h\) of character \(\kappa\), with \(\pi_\Psi\lambda=\lambda\), with \(A\in S_d\) of a character in \(\Psi\delta^{-1}\), and with \(\mathbb V=(R^3p_*\mathbb Q)_\Psi\) and \(\pi_\Psi\) in place of the invariant variation and \(\pi_G\). Its conclusion is

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)_\Psi .
\]

The forms of its second hypothesis are \(H_A(B,B')=\operatorname{soc}(ABB')\) on \(\bigoplus_{\psi\in\Psi}R(F)_d^{[\psi\delta^{-1}]}\), for the \(A\in R(F)_d^G\) tangent to \(\mathcal B\). The proofs are those of §3D.1 and §3D.3. They used \(\delta\ne1\) only to exclude a \((3,0)\)-part, and \(\delta\notin\Psi\) does the same.

**Translates.** In the setting of §3D.2, let \(a=\sum_\gamma a_\gamma\gamma\in\mathbb Q[G]\) and \(\lambda=\sum_\gamma a_\gamma[\gamma C]\). For a character \(\psi\) put \(\psi(a)=\sum_\gamma a_\gamma\psi(\gamma)\). Let \(L\) have character \(\kappa\).

- If the two-form of numerator \(\sigma\) has character \(\psi\), then \(\operatorname{NL}_\lambda(L)(\sigma)\) is a nonzero multiple of \(\psi(a)\,\tau(kL\sigma)\).
- If \(\eta_A\) has character \(\psi\), then the pairing of the derivative lemma is a nonzero multiple of \(\psi(a)\,\tau(AL)\).

Indeed, \(\gamma^{-1}\) carries \(\gamma C\) to \(C\). It preserves the surfaces \(V(F,h+\varepsilon L)\), and it carries \(V(F+\varepsilon A,h)\) to \(V(F+\varepsilon\chi(A)(\gamma)A,h)\). The obstruction of \([\gamma C]\) is therefore the pullback by \(\gamma^{-1}\) of the obstruction of \([C]\), multiplied by \(\chi(A)(\gamma)\) in the second case. Its pairing with a two-form \(\omega\) is the pairing of the obstruction of \([C]\) with \(\gamma^*\omega\). In the first case \(\gamma^*\omega=\psi(\gamma)\omega\). In the second \(\omega\) has numerator \(L\) and \(\gamma^*\omega=\delta(\gamma)\omega\), while \(\chi(A)\delta\) is the character of \(\eta_A\). For \(a=\sum_\gamma\gamma\) these are the orbit sums of §3D.2.

**An order-three symmetry that fixes the three-form.** Let

\[
g=(1,\omega,\omega,\omega;1)
\]

act on \(\mathbb P(1,1,1,1,2)\), and let \(\Psi\) consist of the two nontrivial characters of \(\langle g\rangle\). Then \(\delta=1\notin\Psi\) and \(\pi_\Psi=1-\pi_g\), with \(\pi_g=(1+g+g^2)/3\).

**Order-three sector theorem.** Let \(T\subset\mathbb P(1,1,1,1,2)\) be a quasismooth sextic with \(g\)-invariant equation. Then

\[
(1-\pi_g)\,H^3(T,\mathbb Q)\subset N^1_{\text{a}}H^3(T,\mathbb Q).
\]

More precisely, the correspondence \(1-\pi_g\), which acts on \(H^*(T,\mathbb Q)\) as the projector onto \((1-\pi_g)H^3(T,\mathbb Q)\), is cohomologous to a rational algebraic cycle supported on \(Z\times Z\) for some divisor \(Z\subset T\).

The invariant sextics are the polynomials in \(x_0\), \(w\) and the forms of degree divisible by three in \((x_1,x_2,x_3)\). They have 52 coefficients. As in §3D.4, \(T\) is a smooth Calabi–Yau threefold with \(h^{2,1}=103\), and the Jacobian ring gives the Hodge numbers of the three eigenspaces:

| Eigenvalue of \(g\) | \((h^{3,0},h^{2,1},h^{1,2},h^{0,3})\) |
| --- | --- |
| \(1\) | \((1,40,40,1)\) |
| \(\omega\) | \((0,33,30,0)\) |
| \(\omega^2\) | \((0,30,33,0)\) |

The theorem concerns the last two rows together, a rational Hodge structure of type \((0,63,63,0)\). The first row contains \(H^{3,0}(T)\), and its count in §3D.1 is zero.

**The count.** Take linear sections of character \(\omega\), so \(e=1\), \(\kappa=\omega\) and \(S_1^{[\omega]}=\langle x_1,x_2,x_3\rangle\). For \(\psi\in\Psi\) the characters \(\psi\kappa\) are \(\omega^2\) and \(1\). No linear form has character \(\omega^2\), and only \(x_0\) has character \(1\). Hence

\[
n-c=3-1-1=1 .
\]

**A seed.** Let \(i^2=-1\) and \(\ell=x_1+x_2\), and set

\[
\begin{aligned}
f_1&=x_0-i\,x_1,&g_1&=\sum_{j=0}^5i^j\,x_0^{5-j}x_1^j,\\
f_2&=w+x_2^2,&g_2&=w^2-w\,x_2^2+x_2^4,\\
h&=x_3-\ell,&k&=\sum_{j=0}^5x_3^{5-j}\ell^j .
\end{aligned}
\]

Then

\[
F=f_1g_1+f_2g_2+hk=x_0^6+x_1^6+x_2^6+x_3^6+w^3-\ell^6
\]

is invariant, \(h\) has character \(\omega\), and \(f_1\) is not an eigenvector of \(g\). Put

\[
D=V(F,h),\qquad C=V(f_1,f_2,h),\qquad\lambda=[C]-[gC] .
\]

Then \(\pi_g\lambda=0\). The threefold is quasismooth. Indeed \(F=x_0^6+w^3+x_3^6+b(x_1,x_2)\) with \(b=x_1^6+x_2^6-(x_1+x_2)^6=-x_1x_2\,q\) and

\[
q=6x_1^4+15x_1^3x_2+20x_1^2x_2^2+15x_1x_2^3+6x_2^4=x_1^2x_2^2\,(6u^2+15u+8),
\qquad u=\frac{x_1}{x_2}+\frac{x_2}{x_1}.
\]

The two roots of \(6u^2+15u+8\) are distinct and different from \(\pm2\), so \(b\) has six distinct roots and the partial derivatives of \(F\) have no common zero. Eliminating \(x_3\) identifies \(D\) with the Fermat surface \(x_0^6+x_1^6+x_2^6+w^3=0\) in \(\mathbb P(1,1,1,2)\), which is smooth, and \(C\) with the line \(x_0=i\,x_1\), \(w=-x_2^2\) on it.

Eliminating \(x_0\), \(x_3\) and \(w\) through \(f_1\), \(h\) and \(f_2\) sends \(g_1\) to \(6i\,x_1^5\) and \(g_2\) to \(3x_2^4\). Thus

\[
\mathcal A\simeq\mathbb C[x_1,x_2]/(x_1^5,x_2^4),
\]

of length \(20\), with socle spanned by \(x_1^4x_2^3\) in degree seven. Let \(\tau\) be the coefficient of \(x_1^4x_2^3\). In \(\mathcal A\) we have \(k=6\ell^5\) and \(x_0=i\,x_1\), so

\[
\tau(k\,x_1x_0)=\tau(k\,x_2x_0)=6i\binom52=60\,i .
\]

The only two-form of \(H^{2,0}(D)_\Psi\) has numerator \(x_0\) and character \(\omega^2\). By the formulas for translates with \(a=1-g\), the map \(\operatorname{NL}_\lambda\) is a nonzero multiple of \(L\mapsto\tau(kLx_0)\). It is surjective, and its kernel modulo \(h\) is spanned by \(L_0=x_1-x_2\). For \(A=x_0^2x_1^2x_2^2\), of character \(\omega\),

\[
\tau(AL_0)=\tau\bigl(-x_1^4x_2^2(x_1-x_2)\bigr)=1 ,
\]

so the pairing of the derivative lemma is nonzero.

**Finite results.** The verifier of §3D.4 also recomputes this seed from its generators modulo \(109\), with \(i=33\), and the Higgs forms at the Fermat member \(F_0\).

| Calculation | Result |
| --- | --- |
| Standard monomials of degrees \(0,6,12,18\), by character | the table above |
| Length and socle degree of \(\mathcal A\) | \(20\) and \(7\) |
| \(\tau(kx_1x_0)\), \(\tau(kx_2x_0)\) and \(60\,i\,\tau(AL_0)\) | equal and nonzero |
| Matrices \(P\) with \(P^{\mathsf T}H_m=H_mP\) for the \(40\) invariant monomials \(m\) at \(F_0\) | the scalars |

For the last line, \(P\) acts on the span of the 63 standard monomials of degree six and nonzero character, and the relations are found by merging entries as in §3D.4.

**Proof of the theorem.** The seed and the finite results verify the hypotheses of the criterion for a sector, for the family of all smooth invariant sextics, with \(\lambda=[C]-[gC]\), \(L=L_0\) and \(A=x_0^2x_1^2x_2^2\). The criterion gives a nonempty Zariski-open set \(\mathcal U\) of invariant sextics and, for \(T\in\mathcal U\), a smooth projective curve \(\Lambda\), possibly disconnected, and a correspondence \(\Gamma\) with \(\Gamma_*H^1(\Lambda,\mathbb Q)\supset(1-\pi_g)H^3(T,\mathbb Q)\). Here \(1-\pi_g\) already kills the even cohomology, which is generated by powers of \(H\). Its image is primitive and the projector is self-adjoint. As in §3D.4, [§3.6](03-geometric-support.md#projectors-from-curve-correspondences) gives a representative supported on the square of a divisor on \(\mathcal U\) and then on every member, since \(1-\pi_g\) is defined on the whole family. ∎

**Corollary (nontrivial sector on fourfolds).** Let \(X=(F=0)\subset\mathbb P^5\) be a smooth sextic with coordinates \((x_0,x_1,x_2,x_3,u,v)\). Suppose \(F\) is invariant under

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

*Proof.* Use the [paired-sign pencil](03b-weighted-threefolds.md#the-paired-sign-pencil) with \(\lambda=v/u\) and \(e=1-\pi_\gamma\). Its hypothesis is \((1-\pi_g)H^3_\eta(T_\lambda)=0\), precisely the conclusion of the order-three sector theorem. ∎

In the coordinates of this book, take \((u,v)=(X_2,Y_2)\) and \((x_0,x_1,x_2,x_3)=(X_0,X_1,Y_0,Y_1)\). Then \(\beta\) is the paired sign \(s_2\) and

\[
\gamma=\operatorname{diag}(1,\omega,1,\omega,\omega,1)
\quad\text{on}\quad(X_0,X_1,X_2,Y_0,Y_1,Y_2).
\]

Of the 84 invariant monomials, 44 are \(Y\)-even. On a smooth \(Y\)-even member, the \(Y\)-even primitive cohomology, of type \((208,866,208)\), splits into three parts:

| Part | Hodge numbers | Support |
| --- | --- | --- |
| \(s_2\)-invariant, without \(\gamma\)-invariants | \((74,298,74)\) | The nontrivial-sector corollary |
| \(s_2\)-invariant and \(\gamma\)-invariant | \((34,144,34)\) | Outside this corollary |
| \(s_2\)-anti-invariant | \((100,424,100)\) | Outside this corollary |

A \(Y\)-odd numerator \(A\) has its residue in the first part when it is even in \((X_2,Y_2)\) and none of its monomials has degree divisible by three in \((X_1,Y_0,Y_1)\). The support-to-certificate equivalence of [Chapter 1B](01-certificates.md) then gives a certificate for \(1\le q\le4\).

## 3D.7 The criterion from weight one

The proofs above use the Hodge decomposition of the second cohomology of the surface sections, Griffiths's formula for the Abel–Jacobi map, and the polarization of the third cohomology of the threefold. This section proves the moving-class criterion and the order-three weighted threefold theorem of §3D.4 from one transcendental input: the complex conjugation that the comparison with singular cohomology puts on de Rham cohomology, and its positivity on the first cohomology of a curve. Everything else is deformation theory and the algebraic theory of de Rham cohomology. The hypothesis on the Higgs field changes. Strict growth, as in [Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors), replaces the commutant condition of the Higgs lemma.

**Conjugation.** For a smooth projective complex variety \(X\), let \(H^k(X)\) be the algebraic de Rham cohomology, with its cup product, its Hodge filtration \(F\), whose graded pieces are the groups \(H^q(X,\Omega^p_X)\), and the trace \(\operatorname{tr}_X\) on the top degree. The comparison isomorphism \(H^k(X)\simeq H^k(X^{\mathrm{an}},\mathbb Q)\otimes\mathbb C\) carries complex conjugation of the coefficients to an antilinear involution \(x\mapsto\bar x\) of \(H^k(X)\). Two of its properties are used.

1. Conjugation commutes with pullbacks and cup products, and \(\overline{c_1(\mathcal L)}=-c_1(\mathcal L)\) for every line bundle \(\mathcal L\), because the de Rham Chern class is \(2\pi i\) times a rational class.
2. On a smooth projective curve \(\Lambda\), the number \(\operatorname{tr}_\Lambda(\omega\cup\bar\omega)=(2\pi i)^{-1}\int_\Lambda\omega\wedge\bar\omega\) is real and nonzero for every nonzero \(\omega\in F^1H^1(\Lambda)=H^0(\Lambda,\Omega^1_\Lambda)\), and its sign depends neither on \(\omega\) nor on \(\Lambda\).

The first property extends to pushforwards. On a connected \(X\) of dimension \(r\), the top cohomology is spanned by the \(r\)-th power of an ample class, whose trace is rational, so \(\operatorname{tr}_X(\bar z)=(-1)^r\,\overline{\operatorname{tr}_X(z)}\). Proper pushforwards are the adjoints of pullbacks for the trace pairings, and the class of a subvariety is the pushforward of the unit class of a resolution. Hence pushforwards, classes of algebraic cycles and actions of correspondences commute with conjugation up to signs that depend only on the dimensions.

On a curve \(\Lambda\), the subspace \(F^1H^1(\Lambda)\) is isotropic for the cup product, because \(F^2H^2(\Lambda)=0\). If \(\omega\) and \(\bar\omega\) both lie in it, then \(\operatorname{tr}_\Lambda(\omega\cup\bar\omega)=0\), and \(\omega=0\) by the second property. Therefore

\[
H^1(\Lambda)=F^1H^1(\Lambda)\oplus\overline{F^1H^1(\Lambda)} .
\]

**Strict growth.** Let \(G\), \(\delta\ne1\) and \(\mathcal B\) be as in the moving-class criterion, with \(\mathcal B\) smooth. For a member \(T\) put \(V=H^3(T)^G\). Since \(\delta\ne1\), we have \(F^3V=0\) and \(F^1V=V\). Write \(V^{2,1}=F^2V\) and \(V^{1,2}=V/F^2V\). These spaces are dual to each other by Serre duality, of dimension \(N=\dim R(F)_d^{[\delta^{-1}]}\), and they form algebraic vector bundles over \(\mathcal B\). The Gauss–Manin connection induces the Higgs maps \(\overline\nabla_v:V^{2,1}\to V^{1,2}\), for \(v\) tangent to \(\mathcal B\). In Jacobian rings they are the multiplications \(R(F)_d^{[\delta^{-1}]}\to R(F)_{2d}^{[\delta^{-1}]}\) by the \(A\in R(F)_d^G\) tangent to \(\mathcal B\).

Apply the [strict-growth condition of §3B.12](03b-weighted-threefolds.md#strict-growth) to the Higgs maps \(\overline\nabla_v:V^{2,1}\to V^{1,2}\). Here both spaces have dimension \(N\), so their images must span \(V^{1,2}\), and on any nonzero proper \(W\subset V^{2,1}\) the images must span a space of dimension greater than \(\dim W\). The members at which this fails form a closed subset of \(\mathcal B\), as in the proof of the sector alternative. For the family of all smooth \(G\)-invariant sextics in \(\mathbb P(1,1,1,1,2)\), the strict-growth lemma gives the condition at the Fermat member when the graph of the sector alternative has a perfect matching and satisfies the hypothesis of the lemma. The second row of the table of §4.4 is the case of §3D.4.

**Weight-one alternative.** Suppose that the Higgs maps of \(\mathcal B\) grow strictly at one member. Let \(\phi:B'\to\mathcal B\) be a dominant morphism from a smooth connected variety, and let \(\Lambda\to B'\) be a smooth projective family of curves. Let \(\Gamma\) be a relative correspondence from \(\Lambda\) to the pulled-back family of threefolds: a cycle on their fiber product over \(B'\) whose components are flat over \(B'\), with fibers of dimension two. For \(b\in B'\) put

\[
\Theta_b=\pi_G\circ\Gamma_{b*}:H^1(\Lambda_b)\longrightarrow V_b=H^3(T_b)^G .
\]

Then either \(\Theta_b=0\) for every \(b\), or the following hold for every \(b\).

1. The map \(\Theta_b\) is surjective.
2. It maps \(F^1H^1(\Lambda_b)\) onto \(F^2V_b\), and \(V_b=F^2V_b\oplus\overline{F^2V_b}\).
3. The cup product of \(H^1(\Lambda_b)\) is nondegenerate on \(\ker\Theta_b\), and \(\Theta_b\circ{}^t\Theta_b\) is invertible on \(V_b\), where \({}^t\Theta_b=\Gamma_b^*\circ\pi_G\).

**Proof.** The class of \(\Gamma\) in the relative de Rham cohomology of the fiber product is horizontal for the Gauss–Manin connection, and pullbacks, cup products and proper pushforwards are horizontal. So \(\Theta\) is a horizontal map between bundles with integrable connections. Its rank is constant, and its image \(\mathcal U\) is a subbundle of the pullback of \(V\) that is stable under the connection. A correspondence of this dimension raises the Hodge filtration by one, so \(\Theta_b\) maps \(F^1=F^1H^1(\Lambda_b)\) into \(F^2V_b\). By the first property of conjugation, \(\Theta_b(\bar x)=\pm\overline{\Theta_b(x)}\), with a sign that does not depend on \(x\).

Fix \(b\), and put \(U=\mathcal U_b\), \(a=\dim(U\cap F^2V_b)\) and \(a'=\dim U-a\). Since \(H^1(\Lambda_b)=F^1\oplus\overline{F^1}\),

\[
U=\Theta_b(F^1)+\overline{\Theta_b(F^1)},
\qquad
\dim U\le2\dim\Theta_b(F^1)\le2a .
\]

Hence \(a'\le a\).

Now let \(b\) be a point at which \(\phi\) is submersive, the Higgs maps grow strictly at \(\phi(b)\), and \(\mathcal U\cap F^2\) has locally constant rank. Such points exist, because \(\phi\) is dominant and strict growth is an open condition. Let \(W=U\cap F^2V_b\), a subspace of \(V^{2,1}\), and let \(W'\) be the image of \(U\) in \(V^{1,2}\). Their dimensions are \(a\) and \(a'\). A vector of \(W\) extends to a local section of \(\mathcal U\cap F^2\), and the derivatives of that section are sections of \(\mathcal U\). Hence \(\overline\nabla_vW\subset W'\) for every \(v\) tangent to \(B'\) at \(b\), and these \(v\) map onto the tangent space of \(\mathcal B\). If \(0<a<N\), strict growth gives \(a'>a\), a contradiction. If \(a=0\), then \(a'=0\) and \(U=0\). If \(a=N\), then \(W'\) contains every \(\overline\nabla_vV^{2,1}\), so \(W'=V^{1,2}\) and \(U=V_b\). Since the rank of \(\Theta\) is constant, \(\Theta_b\) is zero for every \(b\) or surjective for every \(b\).

Suppose that \(\Theta_b\) is surjective. Then \(V_b=\Theta_b(F^1)+\overline{\Theta_b(F^1)}\), where \(\Theta_b(F^1)\) lies in \(F^2V_b\), of dimension \(N\), and \(\dim V_b=2N\). So \(\Theta_b(F^1)=F^2V_b\) and the sum is direct. This is the second statement.

Let \(K=\ker\Theta_b\). It is stable under conjugation. Let \(x=x'+\bar y'\in K\) with \(x',y'\in F^1\). Then \(\Theta_b(x')=\mp\overline{\Theta_b(y')}\) lies in \(F^2V_b\cap\overline{F^2V_b}=0\), so \(x'\) and \(y'\) lie in \(K\). Suppose in addition that \(x\) is orthogonal to \(K\). Then

\[
0=\operatorname{tr}(x\cup\bar x')=\operatorname{tr}(x'\cup\bar x')+\operatorname{tr}(\bar y'\cup\bar x'),
\]

and the last term is \(\pm\overline{\operatorname{tr}(y'\cup x')}=0\), because \(F^1\) is isotropic. By the second property of conjugation, \(x'=0\). Pairing with \(y'\) gives \(y'=0\) in the same way. So the cup product is nondegenerate on \(K\). The trace pairing of \(H^3(T_b)\) is \(G\)-invariant, hence nondegenerate on \(V_b\), and for these pairings \({}^t\Theta_b\) is the adjoint of \(\Theta_b\) up to a sign. So \({}^t\Theta_b\) is injective, and its image is the orthogonal complement of \(K\), which meets \(K\) in zero. Hence \(\Theta_b\circ{}^t\Theta_b\) is injective on \(V_b\). ∎

The sector alternative of Chapter 4 applies to every real sub-variation and takes the Hodge decomposition of the sector as known. Here the sub-variation is the image of the first cohomology of curves, and the decomposition of \(V_b\) is a conclusion.

**The integration lemma in coherent cohomology.** In the setting of §3D.1, let \(\rho_L\in H^1(D,T_D)\) be the Kodaira–Spencer class of \(V(F,\ h+\varepsilon L)\). Up to a fixed factor,

\[
\operatorname{NL}_\lambda(L)(\sigma)=\operatorname{tr}_D\bigl(\rho_L\cup c_1(\lambda)\cup\sigma\bigr),
\qquad c_1(\lambda)\in H^1(D,\Omega^1_D),
\]

and \(\rho_L\cup c_1(\lambda)\in H^2(D,\mathcal O_D)\) is the obstruction to extending a line bundle of class \(\lambda\) to \(V(F,\ h+\varepsilon L)\). It vanishes for the class \(H\) of \(\mathcal O_D(1)\), which extends.

Let \(\Sigma\subset D\) be a curve of class \(\lambda+mH\), with \(\lambda\) invariant under \(G\) and \(H^1(D,\mathcal O_D(\Sigma))=0\). Let \(\mathcal P\) be the space of pairs \((F',h')\) of invariant polynomials, with \(F'\in\mathcal B\), that define smooth surfaces \(D'\), and let \(\mathcal H\to\mathcal P\) be the relative Hilbert scheme of curves in these surfaces. Suppose that \(\operatorname{NL}_\lambda\) is surjective. Then \(\mathcal H\) is smooth at \([\Sigma]\), and so is the morphism \(\mathcal H\to\mathcal B\). The tangent vectors to its fiber at \([\Sigma]\) lie over \(\ker\operatorname{NL}_\lambda\), and every element of this kernel lies under one.

**Proof.** Let \(\mathcal M=\mathcal O_D(\Sigma)\), and let \(R\) be the complete local ring of \(\mathcal P\) at \((F,h)\), with maximal ideal \(\mathfrak m\). For a local Artinian quotient \(A\) of \(R\), let \(D_A\) be the corresponding surface over \(A\). Since \(H^1(D,\mathcal O_D)=0\), a line bundle on \(D_A\) that restricts to \(\mathcal M\) is unique up to isomorphism, and the relative Picard scheme is unramified over \(\mathcal P\) at \(\mathcal M\). Its completion there is \(R/J\) for an ideal \(J\): the line bundle \(\mathcal M\) extends to \(D_A\) exactly when \(J\) maps to zero in \(A\).

A curve \(\Sigma_A\subset D_A\) extending \(\Sigma\) gives the extension \(\mathcal O(\Sigma_A)\) of \(\mathcal M\). Conversely, let \(A'\to A\) be a small extension and suppose that \(\mathcal O(\Sigma_A)\) extends to \(D_{A'}\). Since \(H^1(D,\mathcal M)=0\), the section that cuts \(\Sigma_A\) lifts, and a lift cuts a curve in \(D_{A'}\) extending \(\Sigma_A\). So the completion of \(\mathcal H\) at \([\Sigma]\) is formally smooth over \(R/J\), of relative dimension \(h^0(\mathcal M)-1\).

For a small extension \(A'\to A\) with kernel \(I\), the obstruction to extending a line bundle from \(D_A\) to \(D_{A'}\) lies in \(H^2(D,\mathcal O_D)\otimes I\). The group \(G\) acts on \(D_A\) and on \(D_{A'}\), because the equations are invariant. An extension of \(\mathcal M\) to \(D_A\) is isomorphic to its pullbacks under \(G\), by uniqueness and the invariance of the class. The obstruction is functorial, so it is \(G\)-invariant. The space \(H^2(D,\mathcal O_D)^G\) is dual to \(H^0(D,K_D)^G\) and has dimension \(c\).

It follows that \(J\) is generated by at most \(c\) elements. Indeed, by the Artin–Rees lemma the extension \(R/(\mathfrak mJ+\mathfrak m^k)\to R/(J+\mathfrak m^k)\) has kernel \(J/\mathfrak mJ\) for large \(k\), and its obstruction is a linear map from the dual of \(H^2(D,\mathcal O_D)^G\) to \(J/\mathfrak mJ\). Let \(J'\supset\mathfrak mJ\) be an ideal with \(J'/\mathfrak mJ\) the image. The obstruction for \(R/(J'+\mathfrak m^k)\to R/(J+\mathfrak m^k)\) is then zero, so \(\mathcal M\) extends over \(R/(J'+\mathfrak m^k)\) and \(J\subset J'+\mathfrak m^k\). This holds for all large \(k\), so \(J=J'\).

On first-order deformations the obstruction is \(\rho\cup c_1(\mathcal M)\), with \(\rho\) the Kodaira–Spencer class, and on the directions \(L\in S_e^G\) it is \(\operatorname{NL}_\lambda\). By hypothesis these directions already map onto \(H^2(D,\mathcal O_D)^G\). So the tangent space of \(R/J\) has codimension \(c\) in that of \(\mathcal P\), and it maps onto the tangent space of \(\mathcal B\). Hence \(R/J\) is regular, of codimension \(c\), and smooth over \(\mathcal B\). Its tangent vectors over a fixed \(F\) are the elements of \(\ker\operatorname{NL}_\lambda\). ∎

No class of type \((1,1)\) is transported here: the line bundle is extended, and the count \(n-c\) of §3D.1 is the dimension of \(R/J\) over \(\mathcal B\), modulo rescaling of \(h\).

**The trace formulas in coherent cohomology.** With \(\operatorname{NL}\) read as above, the first display in the proof of the obstruction lemma is, up to signs, the identity

\[
\operatorname{tr}_D\bigl(\rho\cup c_1(\mathcal O_D(C))\cup\omega\bigr)
=\operatorname{tr}_D\bigl((\rho\mathbin{\lrcorner}\omega)\cup c_1(\mathcal O_D(C))\bigr)
=\operatorname{tr}_C\bigl((\rho\mathbin{\lrcorner}\omega)|_C\bigr).
\]

The first equality holds because \((\xi\mathbin{\lrcorner}\omega)\wedge\alpha=-\alpha(\xi)\,\omega\) for a vector \(\xi\), a one-form \(\alpha\) and a two-form \(\omega\) on a surface. The second is the Gysin property of the class of \(C\). The rest of that proof is a Čech computation.

In the derivative lemma, read \(\langle d\nu(L),\eta\rangle\) as the number

\[
\operatorname{tr}_\Sigma\bigl((v\mathbin{\lrcorner}\eta)|_\Sigma\bigr),
\]

for a smooth curve \(\Sigma\subset D\) of class \(\lambda+mH\) and a normal field \(v\in H^0(N_{\Sigma/T})\) over \(L|_\Sigma\). Here \(\eta\) acts through its image in \(H^1(T,\Omega^2_T)\). By the lemma above, such a field exists when \(L\in\ker\operatorname{NL}_\lambda\) and \(H^1(D,\mathcal O_D(\Sigma))=0\). The proof of the derivative lemma computes this number in coherent cohomology. It shows that the number is \(\operatorname{tr}_D(L\,\widetilde\eta\cup c_1(\mathcal O_D(\Sigma)))\), for any lift \(\widetilde\eta\), and so depends only on the class of \(\Sigma\). It uses the Abel–Jacobi map at one further place, to discard the part \(mH\). That part is the same number for a complete-intersection curve \(D\cap\{\ell=0\}\), with \(\ell\) of degree \(m\). By the next lemma, it is a value of a one-form on a smooth projective completion of the space of pairs \((h',\ell')\). That space is rational, so the form is zero.

**Fiber integration.** Let \(T\) be a smooth projective threefold and \(S\) a smooth variety. Let \(\mathcal Z\subset S\times T\) be a family of curves, smooth and proper over \(S\), with projections \(p\) and \(q\). Let \(\bar S\) be a smooth projective completion of \(S\), and let \(\Gamma\) be the closure of \(\mathcal Z\) in \(\bar S\times T\). For \(\eta\in F^2H^3(T)\), the class \(\Gamma^*\eta\in F^1H^1(\bar S)\) is a one-form on \(\bar S\). Up to a fixed sign, its value on a tangent vector \(\xi\) at \(s\in S\) is

\[
\operatorname{tr}_{Z_s}\bigl((v_\xi\mathbin{\lrcorner}\eta)|_{Z_s}\bigr),
\]

where \(Z_s\) is the fiber and \(v_\xi\in H^0(N_{Z_s/T})\) is the normal field of \(\xi\).

**Proof.** Resolve \(\Gamma\) by a morphism that is an isomorphism over \(\mathcal Z\), and extend \(p\) and \(q\) to the resolution. Then \(\Gamma^*=p_*q^*\). Proper pushforward commutes with restriction to \(S\). Along the smooth morphism \(p\), of relative dimension one, it is induced on Hodge cohomology by the quotient map \(\Omega^2_{\mathcal Z}\to p^*\Omega^1_S\otimes\Omega^1_{\mathcal Z/S}\) and the relative trace \(R^1p_*\Omega^1_{\mathcal Z/S}\to\mathcal O_S\). Evaluating at \(\xi\) contracts with a lift \(\widetilde\xi\) of \(\xi\) along \(Z_s\) and restricts to \(Z_s\). Finally \(\widetilde\xi\mathbin{\lrcorner}q^*\eta=q^*(dq(\widetilde\xi)\mathbin{\lrcorner}\eta)\), and \(dq(\widetilde\xi)\) lifts \(v_\xi\). ∎

**The moving-class criterion from weight one.** Let \(\mathcal B\) be as in the moving-class criterion, and smooth. Suppose that its first hypothesis holds and that the Higgs maps of \(\mathcal B\) grow strictly at one member. Then for \(T\) in a nonempty Zariski-open subset of \(\mathcal B\) there are a smooth projective curve \(\Lambda\) and a correspondence \(\Gamma\) such that \(\Theta=\pi_G\circ\Gamma_*\) has the three properties of the weight-one alternative. In particular

\[
\Gamma_*H^1(\Lambda,\mathbb Q)\supset H^3(T,\mathbb Q)^G ,
\]

and \(\Theta\circ{}^t\Theta\) is invertible on \(H^3(T)^G\).

**Proof.** Let \(m\) be large and let \(\Sigma\subset D\) be a smooth curve of class \(\lambda+mH\). Then \(H^1(D,\mathcal O_D(\Sigma))=0\). By the integration lemma in coherent cohomology, \(\mathcal H\) is smooth over \(\mathcal B\) at \([\Sigma]\), and \(L\) lies under a tangent vector \(\xi\) to its fiber. Choose a locally closed subvariety \(\mathcal C\subset\mathcal H\) through \([\Sigma]\) that is smooth over \(\mathcal B\) of relative dimension one there, with fiber tangent to \(\xi\). As in the proof of the moving-class criterion, pass to a finite étale cover \(B'\) of an open subset of \(\mathcal B\), and complete and normalize the parameter curves. The result is a smooth projective family of curves \(\Lambda\to B'\), with the closure \(\Gamma\) of the universal curve as a relative correspondence.

Let \(\mathcal C^\circ\subset\mathcal C\) be the open subset on which \(\mathcal C\) is smooth over \(\mathcal B\) and the universal curve is smooth over \(\mathcal C\). It contains \([\Sigma]\), and its fibers are open subsets of the curves \(\Lambda_b\). By the fiber integration lemma, the forms \(\Gamma_b^*\eta_A\) restrict on \(\mathcal C^\circ\) to an algebraic relative one-form over \(\mathcal B\). Its value on \(\xi\) at \([\Sigma]\) is the pairing of the derivative lemma, which is nonzero. The component of \(\mathcal C^\circ\) through \([\Sigma]\) dominates \(\mathcal B\), so the relative form is nonzero at its general point. For general \(b\) the form \(\Gamma_b^*\eta_A\) is therefore nonzero. Hence \({}^t\Theta_b\ne0\) and \(\Theta_b\ne0\), and the weight-one alternative applies. The inclusion of rational spaces follows from the surjectivity over \(\mathbb C\). ∎

**The order-three theorem.** In the proof of §3D.4, the first three finite results verify the first hypothesis, in the coherent reading of the two trace formulas. The second row of the table of §4.4 gives strict growth at \(F_0\), in place of the fourth finite result. The criterion above then supplies \(\mathcal U\), \(\Lambda\) and \(\Gamma\). After \(\Gamma\) is replaced by \(\pi_g\circ\Gamma\circ\pi_1^\Lambda\), the operator \(\Gamma\circ{}^t\Gamma\) is \(\Theta\circ{}^t\Theta\) on \(H^3(T)^g\), and it is invertible there by the third property. No polarization of \(H^3(T)\) enters. The remaining steps are algebraic. The Hodge numbers of the eigenspaces come from the residue theorems of §3D.1, and the even cohomology of \(T\) from weak Lefschetz, which has an algebraic proof. The specialization lemma uses relative Hilbert schemes and the horizontality of the classes of flat families of cycles.

**Scope.** With the changes of §3D.6, the same proofs apply to the part of \(H^3(T)\) on which \(G\) acts through a character \(\chi\ne\delta\) with values \(\pm1\), with the projector of \(\chi\) in place of \(\pi_G\). They do not cover the sector of §3D.6. That sector is the sum of two eigenspaces exchanged by conjugation, and in each of them the pieces \(V^{2,1}\) and \(V^{1,2}\) have different dimensions, so the strict-growth lemma does not apply. On a fourfold, the classes supported on a divisor are images of the second cohomology of threefolds, and the argument would need the decomposition of that cohomology in place of the one for curves.

## 3D.8 Split quadric sections and a paired-exchange fourfold family

The Hodge-locus method also acts directly on a family of sextic fourfolds in \(\mathbb P^5\), without passing through a pencil of threefolds. The role of the ambient Fano fourfold in the remark of §3D.4 is played by a second smooth sextic fourfold in the same symmetry family, whose reflection quotient makes its invariant Hodge classes algebraic. The role of the threefold is played by a common quadric section of the two fourfolds, which has six nodes and moves in a pencil.

Let \(H\subset\operatorname{GL}_6(\mathbb Z)\) be the finite group of order \(64\) generated by \(\tau:(X,Y)\mapsto(X,-Y)\), the three paired signs \(s_i:(X_i,Y_i)\mapsto(-X_i,-Y_i)\) for \(i=0,1,2\), and the two coordinate exchanges \(\sigma_0:X_0\leftrightarrow Y_0\) and \(\sigma_1:X_1\leftrightarrow Y_1\). The subgroup \(P=\langle s_0,s_1,s_2\rangle\) is central in \(H\) and contains \(-I_6=s_0s_1s_2\), while \(\sigma_i\tau\sigma_i\tau=s_i\) for \(i=0,1\). Thus \(H/P\simeq(\mathbb Z/2)^3\) is abelian. The invariant sextics \(S_6^H\) form a \(40\)-coefficient linear system. Let \(\mathcal B_H\subset\mathbb P(S_6^H)\) be its smooth locus and \(\widetilde{\mathcal B}_H\subset S_6^H\) the affine cone over \(\mathcal B_H\). For a character \(\psi:H\to\{\pm1\}\), the superscript \([\psi]\) denotes the part on which \(H\) acts through \(\psi\).

Let \(\chi:H\to\{\pm1\}\) be the character that is \(+1\) on \(\tau,s_0,s_1,s_2\) and \(-1\) on \(\sigma_0,\sigma_1\), and let

\[
e_\chi=\frac1{|H|}\sum_{g\in H}\chi(g)\,g\in\mathbb Q[H]
\]

be its projector.

**Paired-exchange support theorem.** Let \(X=(F=0)\subset\mathbb P^5\) be a smooth \(H\)-invariant sextic fourfold. Then

\[
H^4(X,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X,\mathbb Q).
\]

More precisely, \(e_\chi\) acts on \(H^*(X,\mathbb Q)\) as the projector onto \(H^4(X,\mathbb Q)[\chi]\), zero in the other degrees and on the complementary sectors, and its class is that of a rational algebraic cycle supported on \(D\times D\) for some \(H\)-stable divisor \(D\subset X\).

**Decomposition of the invariant cohomology.** Since \(P\) is normal in \(H\) and commutes with \(\tau\), the primitive invariant cohomology \(H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\), of Hodge type \((208,866,208)\), splits into \((1-\pi_P)H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) and the \(P\)-invariant part, of type \((58,230,58)\). On the latter, \(\sigma_0\) and \(\sigma_1\) commute with each other and with \(\tau\), giving four joint eigenspaces. In the coordinates \(X_i+Y_i\) and \(X_i-Y_i\), the exchange \(\sigma_i\) is the reflection of \(X_i-Y_i\), so the [reflection theorem of §3.3](03-geometric-support.md#33-reflection-quotients) supports both \(H^4(X,\mathbb Q)^{\sigma_0}\) and \(H^4(X,\mathbb Q)^{\sigma_1}\). The Hodge numbers are computed at the Fermat member \(F_0=\sum_{i=0}^2(X_i^6+Y_i^6)\). Its Jacobian ring has the basis of reduced monomials, which \(H\) permutes up to sign, and the numbers are the multiplicities of the characters:

| Sector in \(H^4(X,\mathbb Q)^\tau_{\mathrm{prim}}\) | Hodge numbers | Support |
| --- | --- | --- |
| Nontrivial on \(P=\langle s_0,s_1,s_2\rangle\) | \((150,636,150)\) | [Paired signs, §3B.9](03b-weighted-threefolds.md#3b9-paired-signs) |
| Trivial on \(P\), fixed by \(\sigma_0\) or \(\sigma_1\) | \((25,128,25)\) | [Reflection theorem, §3.3](03-geometric-support.md#33-reflection-quotients) |
| Trivial on \(P\), anti-invariant under \(\sigma_0\) and \(\sigma_1\): \(H^4(X)[\chi]\) | \((33,102,33)\) | Proved below |

The middle row consists of the \(H\)-invariant part \(H^4(X)_{\mathrm{prim}}^H\), of type \((3,26,3)\), and the two mixed sectors, each of type \((11,51,11)\). Because \(\chi(\sigma_0)=-1\) and \(\sigma_0\) fixes the hyperplane class \(h\), the projector \(e_\chi\) annihilates \(h^2\) and every \(H^{2k}(X)\) with \(k\ne2\).

Let \(\det\) be the determinant character of \(H\): it is \(-1\) on \(\tau,\sigma_0,\sigma_1\) and \(+1\) on the \(s_i\). An element \(g\in H\) multiplies the form \(\Omega\) by \(\det(g)\), so the residue of a form with numerator in \(S^{[\psi]}\) lies in the sector of character \(\psi\det\). Residues in \(H^4(X)^H_{\mathrm{prim}}\) therefore have numerators in \(R(F)^{[\det]}\): odd in \(Y\), even in each pair, and odd under both exchanges. Residues in \(H^4(X)[\chi]\) have numerators in \(R(F)^{[\chi\det]}\): odd in \(Y\), even in each pair, and even under both exchanges. The Hessian determinant of \(F\) spans the socle \(R(F)_{24}\), and \(g\in H\) multiplies it by \(\det(g)^{-2}=1\). So \(H\) acts trivially on \(R(F)_{24}\), and the functional \(\operatorname{soc}_{R(F)}\) vanishes on \(R(F)_{24-k}^{[\psi]}\cdot R(F)_k^{[\psi']}\) unless \(\psi=\psi'\).

**Weight-four Higgs lemma.** Let \(\mathbb V\) be a polarized rational variation of Hodge structure of weight four over a smooth connected base \(B\), with Hodge types contained in \(\{(3,1),(2,2),(1,3)\}\). For tangent vectors \(u,v\) at \(b\in B\), the composite \(\overline\nabla_v\circ\overline\nabla_u:V^{3,1}_b\to V^{1,3}_b\simeq(V^{3,1}_b)^\vee\) is a symmetric bilinear form \(\theta_{u,v}\) on \(V^{3,1}_b\). Suppose that at one point \(b\in B\):

1. the images \(\overline\nabla_uV^{3,1}_b\) span \(V^{2,2}_b\), and the maps \(\overline\nabla_u:V^{2,2}_b\to V^{1,3}_b\) have zero common kernel;
2. the only endomorphisms \(\Xi\) of \(V^{3,1}_b\) with \(\Xi^{\mathsf T}\theta_{u,v}=\theta_{u,v}\,\Xi\) for all \(u,v\) are the scalars.

Then over every smooth connected variety with a dominant morphism to \(B\), the pullback of \(\mathbb V\) has no rational sub-variation other than zero and itself.

**Proof.** Each condition fails only on a proper closed analytic subset of \(B\). Let \(\phi:B'\to B\) be dominant, from a smooth connected variety, and choose \(b'\in B'\) at which \(\phi\) is submersive and both conditions hold at \(\phi(b')\). Let \(\mathbb U\subset\phi^*\mathbb V\) be a rational sub-variation. As in the Higgs lemma of §3D.3, the projector \(\Pi\) onto \(\mathbb U\) along its orthogonal complement for the polarization is flat, self-adjoint and of type \((0,0)\). Flatness makes \(\Pi\) commute with every \(\overline\nabla_u\), hence with every composite \(\overline\nabla_v\circ\overline\nabla_u\). Self-adjointness makes its action on \(V^{1,3}\) the transpose of its action \(\Xi\) on \(V^{3,1}\). Thus \(\Xi^{\mathsf T}\theta_{u,v}=\theta_{u,v}\,\Xi\) at \(\phi(b')\), in all directions, and \(\Xi\) is a scalar idempotent: zero or the identity. The rest is as in the [sector alternative of Chapter 4, §4.4](04-known-locus-and-frontier.md#strict-growth-and-sectors). If \(\Xi\) is the identity, then \(U^{3,1}=V^{3,1}\), by conjugation \(U^{1,3}=V^{1,3}\), and \(U^{2,2}\) contains every \(\overline\nabla_uV^{3,1}\), so it is \(V^{2,2}\). If \(\Xi=0\), then \(U^{3,1}=0\) and \(U^{1,3}=0\), so every \(\overline\nabla_u\) kills \(U^{2,2}\), which is therefore zero. The ranks of the Hodge pieces of \(\mathbb U\) are constant on \(B'\). ∎

**Cyclotomic Higgs lemma.** In the weight-four Higgs lemma, suppose further that \(\mathbb V\) carries a flat automorphism \(\sigma\) of Hodge structures of odd prime order \(\ell\), preserving the polarization, and that \(V^\sigma=0\). Then condition 2 may be replaced by the requirement that, at the point \(b\) of condition 1, the complex vector space

\[
\left\{\Xi\in\operatorname{End}(V^{3,1}_b):\ \Xi^{\mathsf T}\theta_{u,v}=\theta_{u,v}\,\Xi\ \text{for all }u,v\right\}
\]

has dimension \((\ell-1)/2\).

**Proof.** The subalgebra \(K=\mathbb Q[\sigma]\) generated by \(\sigma\) is isomorphic to \(\mathbb Q(\zeta_\ell)\), since the cyclotomic polynomial \(\Phi_\ell\) is irreducible and \(V^\sigma=0\). The adjoint involution sends \(\sigma\) to \(\sigma^{-1}\), so every element of the totally real field

\[
K^+=\mathbb Q[\sigma+\sigma^{-1}],\qquad [K^+:\mathbb Q]=(\ell-1)/2,
\]

is self-adjoint, flat and of Hodge type \((0,0)\). Its restriction to \(V^{3,1}\) therefore satisfies the displayed equations. At least one character from each nontrivial inverse pair occurs in \(V^{3,1}\). Indeed, if both were absent there, complex conjugation would exclude both from \(V^{1,3}\), and the spanning condition would exclude both from \(V^{2,2}\), contradicting the rational \(K\)-module structure of \(V\). Thus the restriction of \(K^+\otimes_{\mathbb Q}\mathbb C\) to \(V^{3,1}\) is injective. The dimension hypothesis says that it is the whole solution space. By semicontinuity, the same equality and the spanning condition hold on a nonempty open subset of \(B\).

Let \(B'\to B\) be dominant, and let \(\Pi\) be the rational orthogonal projector onto a sub-variation over \(B'\). At a submersive point over this open subset, \(\Pi|_{V^{3,1}}\) is scalar on each pair of inverse characters. Since \(\Pi^2=\Pi\), each scalar is zero or one. Complex conjugation gives the same scalar on the corresponding part of \(V^{1,3}\), and commutation with the Higgs maps and the spanning condition give it on \(V^{2,2}\). Hence \(\Pi\) itself lies in \(K^+\otimes_{\mathbb Q}\mathbb C\). Both \(\Pi\) and \(K^+\) act on the rational local system, so

\[
\Pi\in(K^+\otimes_{\mathbb Q}\mathbb C)\cap\operatorname{End}_{\mathbb Q}(V)=K^+.
\]

A field has no idempotents other than zero and one. The rank of the sub-variation is constant, proving the assertion. ∎

For \(\mathbb V=H^4(\mathcal X/\mathcal B_H,\mathbb Q)[\chi]\) the Higgs maps at \(F\) are the multiplications by the \(g\in R(F)_6^H\), and \(\theta_{g,h}(a,b)\) is a fixed nonzero multiple of \(\operatorname{soc}_{R(F)}(ghab)\) on \(R(F)_6^{[\chi\det]}\). By Macaulay duality, an element of \(R(F)_{12}^{[\chi\det]}\) killed by every \(g\) is orthogonal to \(R(F)_6^H\cdot R(F)_6^{[\chi\det]}\). Both parts of the first condition therefore hold when the multiplication \(R(F)_6^H\otimes R(F)_6^{[\chi\det]}\to R(F)_{12}^{[\chi\det]}\) is surjective.

**Split quadrics and the second fourfold.** Put

\[
\delta_0=X_0^2-Y_0^2,\qquad \delta_1=X_1^2-Y_1^2,\qquad q_s=\delta_0+s\,\delta_1\quad(s\in\mathbb G_m).
\]

The exchange \(\sigma_i\) negates \(\delta_i\) and fixes the other one, and \(\tau\) and the paired signs fix both. So \(\sigma_0\) carries \(q_s\) to \(-q_{-s}\) and \(\sigma_1\) carries it to \(q_{-s}\), and the quartic \(q_sq_{-s}=\delta_0^2-s^2\delta_1^2\) is \(H\)-invariant. The invariant quadrics are \(S_2^H=\langle X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2\rangle\). Let \(\mathcal K=S_2^H\times\mathbb G_m\), of dimension five, and for \(F\in\widetilde{\mathcal B}_H\) and \((R,s)\in\mathcal K\) put

\[
F'=F-R\,q_sq_{-s}.
\]

Let \(\mathcal I\) be the set of triples \((F,R,s)\) with \(F'\in\widetilde{\mathcal B}_H\). The two maps \(\pi_1:(F,R,s)\mapsto F\) and \(\pi_2:(F,R,s)\mapsto F'\) each identify \(\mathcal I\) with an open subset of \(\widetilde{\mathcal B}_H\times\mathcal K\), because \(F=F'+R\,q_sq_{-s}\). Both are smooth, with fibers open in \(\mathcal K\).

Write \(X=V(F)\), \(X'=V(F')\), \(Q_s=V(q_s)\) and \(Y_s=X\cap Q_s\). Since \(F'\equiv F\) modulo \(q_s\), also \(Y_s=X'\cap Q_s\). Let \(\operatorname{Sing}(Y_s)\) be the set of points of \(Y_s\) at which \(dF\) and \(dq_s\) are proportional.

For every smooth \(X'\) with \(H\)-invariant equation, the quotient \(X'/\langle\sigma_0\rangle\) is a smooth Fano fourfold, by the proof of the [reflection theorem of §3.3](03-geometric-support.md#33-reflection-quotients). By the [corollary of §3.2](03-geometric-support.md#degree-four-hodge-classes) its rational Hodge classes of degree four are algebraic. Pulling back, every class in \(H^{2,2}(X',\mathbb Q)^{\sigma_0}\) is algebraic, and in particular every class in \(H^{2,2}(X',\mathbb Q)^H\).

**The six nodes and their resolution.** Let \(L=\{X_0=Y_0=X_1=Y_1=0\}\). Every monomial of \(F\in S_6^H\) has even degree in each pair, so the four partial derivatives of \(F\) in the directions normal to \(L\) vanish on \(L\). If \(X\) is smooth, the binary sextic \(F|_L\) is therefore nonzero and squarefree. It cuts six points \(\Sigma=\{p_1,\ldots,p_6\}=X\cap L\), at which \(X\) is transverse to \(L\). The quartic \(q_sq_{-s}\) vanishes to order four along \(L\), so \(F'|_L=F|_L\), and \(X'\) passes through \(\Sigma\) with the same tangent hyperplanes as \(X\).

The quadric \(Q_s\) has rank four. It is the cone with vertex \(L\) over the smooth quadric surface \(\overline Q_s=\{\delta_0+s\,\delta_1=0\}\subset\mathbb P^3\). Near \(p_j\) it is the product of \(L\) and a three-dimensional quadratic cone, and \(X\) is the graph of a function on the second factor. So each \(p_j\) is an ordinary double point of \(Y_s\), and \(\Sigma\subset\operatorname{Sing}(Y_s)\).

Let \(\rho:\widehat P\to\mathbb P^5\) be the blow-up of \(L\), with exceptional divisor \(E\simeq L\times\mathbb P^3\). Projection from \(L\) is a morphism \(\widehat P\to\mathbb P^3\), a \(\mathbb P^2\)-bundle. Let \(\widehat Q_s\) be the preimage of \(\overline Q_s\). It is a smooth \(\mathbb P^2\)-bundle over \(\overline Q_s\) and the strict transform of \(Q_s\), and \(\rho^*q_s\) vanishes to order two along \(E\). The strict transforms \(\widetilde X\) and \(\widetilde X'\) are the blow-ups of \(X\) and \(X'\) at \(\Sigma\). They are the full preimages \(\rho^{-1}(X)\) and \(\rho^{-1}(X')\) as divisors, because neither fourfold contains \(L\). Put

\[
\widetilde Y_s=\widetilde X\cap\widehat Q_s=\widetilde X'\cap\widehat Q_s .
\]

It contains the six quadric surfaces \(D_j=\{p_j\}\times\overline Q_s\), and \(\widetilde Y_s\setminus\bigcup_jD_j\simeq Y_s\setminus\Sigma\).

**Nodal resolution lemma.** Let \(X\) and \(X'\) be smooth, and suppose \(\operatorname{Sing}(Y_s)=\Sigma\). Then \(\widetilde X\) and \(\widehat Q_s\) are transverse, and \(\widetilde Y_s\) is a smooth projective threefold, the blow-up of \(Y_s\) at its six nodes. Every class in \(H^4(X',\mathbb C)_{\mathrm{prim}}\) pulls back to zero on \(\widetilde Y_s\).

**Proof.** Away from \(E\), transversality is the hypothesis. Near \(D_j\), take coordinates \((x_0,\ldots,x_3,t)\) with \(L=\{x=0\}\) and \(X=\{t=0\}\), in which \(q_s\) is a nondegenerate quadratic form in \(x\). In a chart \(x=e\,u\) of the blow-up, \(\widetilde X=\{t=0\}\) and \(\widehat Q_s=\{q_s(u)=0\}\). They are transverse, and their intersection is smooth, with exceptional divisor \(\overline Q_s\).

By the [residue theorem of Chapter 1B](01-certificates.md#residues-of-forms-with-higher-poles), a primitive class on \(X'\) is the residue of a five-form on \(\mathbb P^5\) with poles along \(X'\). The preimage of \(X'\) in \(\widehat Q_s\) is the smooth divisor \(\widetilde Y_s\), with multiplicity one, so the pullback of the class is the residue of the pullback of the form. That pullback is a five-form on a fourfold. ∎

In particular the class of an algebraic cycle of primitive class on \(X'\) pulls back to zero on \(\widetilde Y_s\): the one-cycles that it cuts there are homologous to zero.

**Fermat nodality.** At the Fermat member \(F_0\) and \(s=2\), one has \(\operatorname{Sing}(Y_2)=\Sigma\). Indeed, consider a point outside \(L\) at which \(dF_0=c\,dq_2\). There \(c\ne0\), so \(X_2=Y_2=0\), and after rescaling the coordinates \(c=3\) and

\[
X_0^5=X_0,\qquad Y_0^5=-Y_0,\qquad X_1^5=2X_1,\qquad Y_1^5=-2Y_1 .
\]

Hence \(X_0^2=a_0\), \(Y_0^2=i\,a_1\), \(X_1^2=\sqrt2\,b_0\) and \(Y_1^2=i\sqrt2\,b_1\) with \(a_0,a_1,b_0,b_1\in\{0,\pm1\}\), and the equation \(q_2=0\) reads \((a_0-i\,a_1)+2\sqrt2\,(b_0-i\,b_1)=0\). Taking squared absolute values gives \(a_0^2+a_1^2=8(b_0^2+b_1^2)\). The left side is at most two, so both sides vanish and the point lies on \(L\), a contradiction.

**Residues in a family.** The two-form formula below rests on one general statement. Let \(\pi:N\to\Delta\) be a smooth morphism of complex manifolds onto a polydisc of dimension two, with fibers \(N_z\) of dimension four, and let \(\mathcal Y\subset N\) be a smooth divisor, proper and smooth over \(\Delta\), with fibers \(Y_z\). On \(\mathcal Y\), let \(\mathcal L^i\Omega^k_{\mathcal Y}\) be the Koszul filtration: the image of \(\pi^*\Omega^i_\Delta\otimes\Omega^{k-i}_{\mathcal Y}\), so that \(\mathcal L^1\Omega^k_{\mathcal Y}/\mathcal L^2\Omega^k_{\mathcal Y}=\pi^*\Omega^1_\Delta\otimes\Omega^{k-1}_{\mathcal Y/\Delta}\).

Let \(\varpi\) be a closed meromorphic five-form on \(N\), regular outside \(\mathcal Y\), with a pole of order at most \(m+1\) along \(\mathcal Y\), where \(m\) is \(1\) or \(2\). The [pole-order lemma of Chapter 1B](01-certificates.md#residues-of-forms-with-higher-poles) and its proof are local, and hold for a smooth divisor in any complex manifold. By that lemma \(\varpi\), a cocycle of degree five of the pole-order complex \(P^{5-m}\Omega^\bullet_N(*\mathcal Y)\), has a residue in \(\mathbb H^4(\mathcal Y,\sigma_{\ge4-m}\Omega^\bullet_{\mathcal Y})\), with a leading component \([\varpi]_{\mathcal Y}\in H^m(\mathcal Y,\Omega^{4-m}_{\mathcal Y})\). For a vector field \(v\) on \(\Delta\) and a lift \(\widetilde v\) of \(v\) to \(N\), the form \((\widetilde v\mathbin{\lrcorner}\varpi)|_{N_z}\) is a meromorphic four-form on \(N_z\) with a pole of order at most \(m+1\) along \(Y_z\). It does not depend on the lift, because a five-form vanishes on the four-dimensional \(N_z\).

**Lemma.** The class \([\varpi]_{\mathcal Y}\) is the image of a class in \(H^m(\mathcal Y,\mathcal L^1\Omega^{4-m}_{\mathcal Y})\) whose image in

\[
H^m\bigl(\mathcal Y,\pi^*\Omega^1_\Delta\otimes\Omega^{3-m}_{\mathcal Y/\Delta}\bigr)
=H^0\bigl(\Delta,\Omega^1_\Delta\otimes R^m\pi_*\Omega^{3-m}_{\mathcal Y/\Delta}\bigr)
\]

has the following value on \(v\) at \(z\), up to a sign that depends on nothing: the component in \(H^m(Y_z,\Omega^{3-m}_{Y_z})\) of the residue of \((\widetilde v\mathbin{\lrcorner}\varpi)|_{N_z}\) along \(Y_z\).

**Proof.** The Koszul filtration is also defined on \(\Omega^\bullet_N(\log\mathcal Y)\) and on the pole-order complexes of Chapter 1B. Its graded pieces are the corresponding complexes of relative forms, tensored with \(\pi^*\Omega^i_\Delta\) and shifted by \(i\). The proof of the pole-order lemma applies to the relative complexes, so the inclusion of the logarithmic complexes into the pole-order complexes is a quasi-isomorphism on each graded piece, and the residue \(\Omega^\bullet_N(\log\mathcal Y)\to\Omega^{\bullet-1}_{\mathcal Y}\) preserves the filtration. The form \(\varpi\) lies in \(\mathcal L^1\), because \(N_z\) has dimension four. Its image in the first graded piece is \(\sum_adt_a\otimes(\widetilde\partial_a\mathbin{\lrcorner}\varpi)\), read as a relative four-form. Taking residues gives the statement. ∎

**Two-form formula.** Fix \(F\in\widetilde{\mathcal B}_H\) and \(X=V(F)\). Let \(\mathcal K^\circ\subset\mathcal K\) be the open set of the \((R,s)\) for which \(X'\) is smooth and \(\operatorname{Sing}(Y_s)=\Sigma\). Let \(Z\) be a smooth algebraic surface with an unramified morphism \(z\mapsto(R_z,s_z)\) to \(\mathcal K^\circ\), and let \(\mathcal W\) be a cycle with rational coefficients on the family \(\mathcal X'_Z\) of the fourfolds \(X'_z\), whose components are flat over \(Z\) with fibers of dimension two. Suppose that the classes \(\gamma_z\in H^4(X'_z,\mathbb Q)\) of its fibers are primitive. The threefolds \(Y_{s_z}\) form a Cartier divisor \(\mathcal Y^\flat\) of \(\mathcal X'_Z\) that lies in \(Z\times X\). Let \(\Gamma\) be the intersection of \(\mathcal W\) with this divisor, a cycle class of dimension three on \(\mathcal Y^\flat\) ([Fulton, Intersection Theory, §2.3](https://doi.org/10.1007/978-1-4612-1700-8)), regarded on \(Z\times X\). Its fibers are classes of one-cycles on \(X\), and for \(\alpha\in H^{3,1}(X)=H^1(X,\Omega^3_X)\) the class \(\Gamma^*\alpha\) is a holomorphic two-form on \(Z\).

Fix \(z_0\in Z\), and write \(X'\), \(q\), \(q^-\) and \(\widetilde Y\) for \(X'_{z_0}\), \(q_s\), \(q_{-s}\) and \(\widetilde Y_s\) at \(s=s_{z_0}\). Let \(\gamma_{z_0}\) be the residue of \(G\,\Omega/(F')^3\) with \(G\in S_{12}\), and let \(\lambda\) be the class of \(G\) in \(R(F')_{12}\). Let \(\alpha\) be the \((3,1)\)-component of the residue of \(A\,\Omega/F^2\), with \(A\in S_6\). For tangent vectors \(v_1,v_2\) to \(Z\) at \(z_0\), with components \((\dot R_a,\dot s_a)\), put \(\kappa=\dot R_1\dot s_2-\dot R_2\dot s_1\in S_2^H\). Then

\[
(\Gamma^*\alpha)(v_1,v_2)=c_0\,\operatorname{soc}_{R(F')}\bigl(\lambda\,A\,\kappa\,\delta_1\,q^-\bigr),
\]

where \(c_0\ne0\) depends on none of the data. If \(\gamma_{z_0}\) is \(H\)-invariant and \(\alpha\) lies in \(H^{3,1}(X)[\chi]\), the right side is

\[
c_0\,\operatorname{soc}_{R(F')}\bigl(\lambda\,A\,\kappa\,\delta_0\delta_1\bigr).
\]

**Proof.** Let \(\pi:\mathcal Y\to Z\) be the family of the threefolds \(\widetilde Y_{s_z}\). It is proper and smooth, by the nodal resolution lemma, it resolves \(\mathcal Y^\flat\), and it maps to \(\mathcal X'_Z\) and to \(X\). Let \(\Phi\in H^2(\mathcal Y,\Omega^2_{\mathcal Y})\) be the pullback of the class of \(\mathcal W\), and \(\Psi\in H^1(\mathcal Y,\Omega^3_{\mathcal Y})\) the pullback of \(\alpha\).

*Fiber integration.* On \(\mathcal Y^\flat\), the class \(\Gamma\) is the cap product of its fundamental class with the restriction of the class of \(\mathcal W\). The resolution \(\mathcal Y\to\mathcal Y^\flat\) is birational, so by the projection formula \(\Gamma\) is the pushforward of the cap product of the fundamental class of \(\mathcal Y\) with the pullback of the class of \(\mathcal W\). The cycle class in Hodge cohomology is compatible with proper pushforward to \(Z\times X\). Hence \(\Gamma^*\alpha=\pi_*(\Phi\cup\Psi)\). As in the fiber integration lemma of §3D.7, the map \(\pi_*\) from \(H^3(\mathcal Y,\Omega^5_{\mathcal Y})\) to the two-forms on \(Z\) is induced by \(\Omega^5_{\mathcal Y}=\pi^*\Omega^2_Z\otimes\Omega^3_{\mathcal Y/Z}\) and the relative trace.

The rest of the proof is local on \(Z\). Let \(\Delta\subset Z\) be a polydisc around \(z_0\), with coordinates \((t_1,t_2)\) and \(\partial_a=v_a\) at \(z_0\), and restrict the families to it.

*The two classes as residues.* Let \(N\to\Delta\) be the family of the fourfolds \(\widehat Q_{s_z}\). It is smooth over \(\Delta\), it maps to \(\Delta\times\mathbb P^5\) through \(\rho\), and the preimages of \(\Delta\times X\) and of \(\mathcal X'_\Delta\) in it are both the smooth divisor \(\mathcal Y\), with multiplicity one. Residues commute with pullback along such a map.

The form \(A\,\Omega/F^2\) is closed on \(\mathbb P^5\setminus X\). So \(\Psi=[\varpi_\Psi]_{\mathcal Y}\), in the notation of the lemma on residues in a family, where \(\varpi_\Psi\) is the pullback of \(A\,\Omega/F^2\) to \(N\), with a pole of order two.

By the residue theorem of Chapter 1B, \(\gamma_z\) is the residue of \(G_z\,\Omega/(F'_z)^3\) for polynomials \(G_z\in S_{12}\) that depend holomorphically on \(z\), with \(G_{z_0}=G\). The class \(\gamma_z\) is flat, and the residue of \(\partial_a(G_z\,\Omega/(F'_z)^3)\), a form with a pole of order four, is its derivative. So this residue is zero, and the class of the form in \(H^5(\mathbb P^5\setminus X'_z,\mathbb C)\) is zero. By the pole-order lemma and the degeneration of the logarithmic Hodge spectral sequence ([Deligne, Corollaire 3.2.13](https://www.numdam.org/item/PMIHES_1971__40__5_0/)), the class of the form in \(\mathbb H^5(\mathbb P^5,P^2\Omega^\bullet(*X'_z))\) is then zero. By Bott vanishing, as in the proof of the residue theorem, this group is computed by global sections. So the form is the differential of a global section of \(\Omega^4_{\mathbb P^5}(3X'_z)\). Such a section is \((\xi_a\mathbin{\lrcorner}\Omega)/(F'_z)^3\) for a vector field \(\xi_a\) with homogeneous polynomial coefficients of degree thirteen, which can be taken holomorphic in \(z\), and

\[
d\,\frac{\xi\mathbin{\lrcorner}\Omega}{(F')^3}=\frac{\bigl(F'\operatorname{div}\xi-3\,\xi(F')\bigr)\,\Omega}{(F')^4}.
\]

Comparing numerators shows that \(\xi_a(F'_z)-G_z\,\partial_aF'_z\) is a multiple of \(F'_z\). The Euler field \(\epsilon\) satisfies \(\epsilon(F')=6F'\) and \(\epsilon\mathbin{\lrcorner}\Omega=0\), so after adding a multiple of it to \(\xi_a\),

\[
\xi_a(F'_z)=G_z\,\partial_aF'_z,
\qquad
\partial_aF'_z=-\dot R_a\,q_sq_{-s}+2s\,\dot s_a\,R\,\delta_1^2 .
\qquad(1)
\]

Hence there is a closed meromorphic five-form on \(\Delta\times\mathbb P^5\), with a pole of order three along \(\mathcal X'_\Delta\),

\[
\varpi=\frac{G_z\,\Omega}{(F'_z)^3}+\sum_{a=1}^2dt_a\wedge\frac{\xi_a\mathbin{\lrcorner}\Omega}{(F'_z)^3}+dt_1\wedge dt_2\wedge c_z .
\]

Here \(c_z\) is a global section of \(\Omega^3_{\mathbb P^5}(3X'_z)\), holomorphic in \(z\). It exists by the argument just given: the form \(\partial_1(\xi_2\mathbin{\lrcorner}\Omega/(F'_z)^3)-\partial_2(\xi_1\mathbin{\lrcorner}\Omega/(F'_z)^3)\) is closed, with a pole of order four, so it is a cocycle of degree four of \(P^1\Omega^\bullet(*X'_z)\), and \(H^4(\mathbb P^5\setminus X'_z,\mathbb C)=0\). The residue of \(\varpi\) and the class of \(\mathcal W\) are two classes in \(\mathbb H^4(\mathcal X'_\Delta,\sigma_{\ge2}\Omega^\bullet)\) with the same image \(\gamma\) in \(H^4(\mathcal X'_\Delta,\mathbb C)=H^4(X',\mathbb C)\). They are equal, because the kernel of the map to \(H^4(\mathcal X'_\Delta,\mathbb C)\) is a quotient of \(\mathbb H^3(\mathcal X'_\Delta,\mathcal O\to\Omega^1)\), which vanishes: a smooth sextic fourfold has \(h^{0,2}=h^{0,3}=h^{1,2}=0\). Therefore \(\Phi=[\varpi_\Phi]_{\mathcal Y}\), where \(\varpi_\Phi\) is the pullback of \(\varpi\) to \(N\), with a pole of order three.

*The symbols.* By the lemma, \(\Phi\) and \(\Psi\) are the images of classes with coefficients in \(\mathcal L^1\Omega^2_{\mathcal Y}\) and \(\mathcal L^1\Omega^3_{\mathcal Y}\), with images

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

Let \(\Omega_s\) be the Poincaré residue of \(\Omega/q_s\) on the smooth part of \(Q_s\). For a vector field \(\zeta\) on \(\mathbb P^5\), the restriction of \(\zeta\mathbin{\lrcorner}\Omega\) to \(Q_s\) is \(\zeta(q_s)\,\Omega_s\). A lift of \(\partial_a\) to \(N\) is \(\partial_a+\zeta_a\) with \(\zeta_a(q_s)=-\dot s_a\,\delta_1\) on \(Q_s\), since \(\partial q_s/\partial s=\delta_1\). On \(Q_s\) we have \(F=F'\). So the contractions of \(\varpi_\Psi\) and \(\varpi_\Phi\) with this lift restrict to

\[
-\dot s_a\,\frac{A\,\delta_1\,\Omega_s}{(F')^2}
\qquad\text{and}\qquad
\frac{\bigl(\xi_a(q)-\dot s_a\,\delta_1G\bigr)\,\Omega_s}{(F')^3}.
\]

By the lemma, with the same sign for both,

\[
\overline\Psi(v_a)=-\dot s_a\,\beta,
\qquad
\overline\Phi(v_a)=\Bigl[\operatorname{Res}_{\widetilde Y}\frac{(\xi_a(q)-\dot s_a\,\delta_1G)\,\Omega_s}{(F')^3}\Bigr]^{1,2},
\]

where \(\beta\in H^1(\widetilde Y,\Omega^2)\) is the component of the residue of \(A\,\delta_1\,\Omega_s/(F')^2\). In (2) the terms with \(\delta_1G\) cancel. With \(\xi=\dot s_1\xi_2-\dot s_2\xi_1\),

\[
(\Gamma^*\alpha)(v_1,v_2)=\pm\Bigl\langle\operatorname{Res}_{\widetilde Y}\frac{\xi(q)\,\Omega_s}{(F')^3},\ \operatorname{Res}_{\widetilde Y}\frac{A\,\delta_1\,\Omega_s}{(F')^2}\Bigr\rangle,
\qquad(3)
\]

the cup product on \(H^3(\widetilde Y,\mathbb C)\): the first class lies in \(F^1\) and the second in \(F^2\), so their product is that of the two components. By (1),

\[
\xi(F')=q\cdot\nu,\qquad \nu=\kappa\cdot q^-\cdot G\in S_{16}.
\qquad(4)
\]

The vector \(\dot s_1v_2-\dot s_2v_1\) is tangent to the curve \(s=s_{z_0}\) of \(Z\), along which the threefold does not move. The first class in (3) is the derivative along it of the Abel–Jacobi images of the one-cycles, read from the extension of \(H^4(\widetilde X')\) by \(H^3(\widetilde Y)\) as in the remark of §3D.4. Its numerator \(\xi(q)\) is the counterpart, for a quadric section, of the polynomial \(A_5\) of [Voisin, Corollaire 2.14](https://www.numdam.org/item/ASNSP_1992_4_19_4_473_0.pdf).

*Duality on the fourfold.* For a smooth divisor \(D\) in a complex manifold \(M\), write \(\Omega^\bullet_{(M,D)}=\Omega^\bullet_M(\log D)(-D)\) for the kernel of the restriction \(\Omega^\bullet_M\to\Omega^\bullet_D\). It computes \(H^\bullet(M,D;\mathbb C)\), and \(\Omega^\bullet_M(\log D)\) computes \(H^\bullet(M\setminus D,\mathbb C)\). The product \(\Omega^\bullet_{(M,D)}\otimes\Omega^\bullet_M(\log D)\to\Omega^\bullet_M\) induces the Poincaré pairing of these two groups. When \(M\) is compact, for this pairing and the one of \(D\), the connecting map \(H^k(D)\to H^{k+1}(M,D)\) is the transpose of the residue, up to a fixed factor.

Consider the forms

\[
\eta=\frac{\xi\mathbin{\lrcorner}\Omega}{(F')^3},
\qquad
\vartheta=\frac{A\,\delta_1\,\Omega}{q\cdot(F')^2}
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
d\eta=\frac{\operatorname{div}\xi\;\Omega}{(F')^3}-\frac{3\,q\cdot\nu\,\Omega}{(F')^4}.
\]

The residue of the first term lies in the image of \(\mathbb H^4(\sigma_{\ge2}\Omega^\bullet_{(\widetilde X',\widetilde Y)})\), and that of \(\vartheta\) in the image of \(\mathbb H^4(\sigma_{\ge3}\Omega^\bullet_{\widetilde X'}(\log\widetilde Y))\). Their product lies in the image of \(\mathbb H^8(\widetilde X',\sigma_{\ge5}\Omega^\bullet)=0\). For the second term the product factors through the leading components

\[
x\in H^3\bigl(\widetilde X',\Omega^1_{\widetilde X'}(\log\widetilde Y)(-\widetilde Y)\bigr),
\qquad
y\in H^1\bigl(\widetilde X',\Omega^3_{\widetilde X'}(\log\widetilde Y)\bigr)
\]

of the residues of \(q\cdot\nu\,\Omega/(F')^4\) and of \(\vartheta\), and (5) is \(\pm3\langle x,y\rangle\) for the Serre pairing.

*The Jacobian ring.* In the proof of the pole-order lemma the graded quotients have \(\mathcal O\)-linear differentials, and the leading component of a residue is the image of the polar part of the form under their iterated connecting maps, as recalled in Chapter 1B after [Diamond, Lemma 2.2](https://arxiv.org/html/2603.29157#S2.SS1). These components are therefore compatible with multiplication by sections of line bundles. Both \(q\) and \(\delta_1\) vanish to order two along \(L\). Let \(\widehat q\) and \(\widehat\delta_1\) be the sections of \(\mathcal O_{\widehat P}(\widehat Q)\) they define, so that \(\widehat\delta_1/\widehat q=\delta_1/q\).

The form \(q\cdot\nu\,\Omega/(F')^4\) is \(\widehat q\) times a form with values in \(\mathcal O(-\widehat Q)\), and multiplication by \(\widehat q\) carries \(\Omega^\bullet_{\widehat P}\otimes\mathcal O(-\widehat Q)\) into \(\Omega^\bullet_{(\widehat P,\widehat Q)}\). So \(x\) is the image of the leading component \(x_0\in H^3(\widetilde X',\Omega^1_{\widetilde X'}(-\widetilde Y))\) of that form. A logarithmic form has at most a simple pole, and \(\vartheta=(\widehat\delta_1/\widehat q)\cdot A\,\Omega/(F')^2\). So the image of \(y\) in \(H^1(\widetilde X',\Omega^3_{\widetilde X'}(\widetilde Y))\) is \(\widehat\delta_1\,\alpha'\), where \(\alpha'\in H^1(\widetilde X',\Omega^3_{\widetilde X'})\) is the pullback of the \((3,1)\)-component of the residue of \(A\,\Omega/(F')^2\) on \(X'\). Hence

\[
\langle x,y\rangle=\langle x_0,\widehat\delta_1\,\alpha'\rangle=\langle\widehat\delta_1\,x_0,\alpha'\rangle,
\]

and \(\widehat\delta_1\,x_0\) is the pullback of the \((1,3)\)-component of the residue of \(\delta_1\nu\,\Omega/(F')^4\) on \(X'\). The last pairing is the Serre pairing on \(X'\) of the classes with numerators \(\delta_1\nu\in S_{18}\) and \(A\in S_6\). By the theorem of Carlson and Griffiths, in the form of [Voisin, Theorem 0.5](https://arxiv.org/abs/2004.09310), it is a fixed nonzero multiple of \(\operatorname{soc}_{R(F')}(\delta_1\nu A)\). With (4) this is the first formula.

For the second, \(\delta_1q^-=\delta_0\delta_1-s\,\delta_1^2\). If \(\lambda\in R(F')^{[\det]}\) and \(A\in S_6^{[\chi\det]}\), the product \(\lambda A\kappa\,\delta_1^2\) changes sign under \(\sigma_0\), and \(\operatorname{soc}_{R(F')}\) vanishes on it. ∎

**Remark: three checks.** The right side of the formula has the properties that the left side requires.

1. For a linear vector field \(\ell\), the residue of \(\ell(F)\,\Omega/F^2\) has no \((3,1)\)-component, so the right side must vanish for \(A=\ell(F)\). By (1), the polynomials \(\kappa\cdot q\cdot q^-\cdot G\) and \(\kappa R\,\delta_1^2G\) lie in \(J(F')\), and hence so does \(\kappa R\,\delta_0^2G\). Modulo \(J(F')\), the polynomial \(\ell(F)\) is \(\ell(R)\,q\,q^-+R\,\ell(q)\,q^-+R\,q\,\ell(q^-)\). After multiplication by \(G\kappa\,\delta_1q^-\), the first and third terms contain \(\kappa\cdot q\cdot q^-\cdot G\), and the second is \(\kappa R\,G\,\ell(q)\,\delta_1(q^-)^2\), each monomial of which in \(\delta_0,\delta_1\) contains \(\delta_0^2\) or \(\delta_1^2\).
2. The same fourfolds and threefolds are described by \((\delta_1,\delta_0,-s^2R,s^{-1})\) in place of \((\delta_0,\delta_1,R,s)\). This leaves \(\kappa\) unchanged and replaces \(\delta_1q^-\) by \(-s^{-1}\delta_0q^-\). The right side is unchanged, because \(\kappa\,G\,q^-(\delta_0+s\,\delta_1)\) lies in \(J(F')\).
3. The exchange \(\sigma_0\) carries \(Y_s\) to \(Y_{-s}\) and fixes an invariant class on \(X'\), and it multiplies \(\alpha\in H^{3,1}(X)[\chi]\) by \(-1\). Correspondingly, replacing \(s\) by \(-s\) changes the sign of \(\kappa\) and of the second formula.

At the Fermat seed below, where \(R=0\) and \(F=F'=F_0\), this check holds automatically because \(\ell(F_0)\in J(F_0)\); the verifier also confirms it over \(\mathbb Z\) for the nontrivial pair \((F_0+5(X_0^2+Y_0^2)q_2q_{-2},\,5(X_0^2+Y_0^2),\,2)\), which has the same \(F'=F_0\) and kernel.

**Remark: degree of the split section and Jacobian annihilators.** The same residue argument applies to a split-section family \(F'=F-R\,q_sq_{-s}\) with \(q_{\pm s}=\delta_0\pm s\,\delta_1\in S_d\) and \(R\in S_{6-2d}\) for \(d\in\{1,2,3\}\), whenever the base locus \(\{\delta_0=\delta_1=0\}\) is resolved: the pairing is proportional to \(\operatorname{soc}_{R(F')}(\lambda A\kappa\,\delta_0\delta_1)\) with \(\kappa=\dot R_1\dot s_2-\dot R_2\dot s_1\in S_{6-2d}\) (or, when \(d=3\) and \(R\) is constant while \(q_{\pm}=a\pm b\) vary, \(\operatorname{soc}_{R(F')}(\lambda A(\dot a_1\dot b_2-\dot a_2\dot b_1))\)). However, outside \(d=2\), symmetries of \(X'\) create automatic Jacobian annihilators that absorb kernel directions of \(\mu_\lambda\) without producing a nonzero two-form:

- At \(d=1\), if \(X'\) retains separate sign changes on the linear forms \(\delta_0\) and \(\delta_1\) (for instance from a paired sign together with a coordinate exchange \(X_2\leftrightarrow Y_2\)), then \(F'\) is even in both, so \(G_4=\partial_{\delta_0}F'/(2\delta_0)\) and \(H_4=\partial_{\delta_1}F'/(2\delta_1)\) lie in \(S_4\) and satisfy \(\delta_0\delta_1G_4,\delta_0\delta_1H_4\in J(F')\). Two directions of \(\dot R\in S_4\) therefore pair to zero with \(\delta_0\delta_1\) modulo \(J(F')\), lowering the effective moving dimension by two.
- At \(d=3\), if \(F'\) is invariant under \(X_2\leftrightarrow Y_2\) and \((X_2,Y_2)\mapsto(\omega X_2,\omega^2Y_2)\) and \(b=X_2^3-Y_2^3\) is fixed up to scale, every term of \((X_2\partial_{X_2}-Y_2\partial_{Y_2})F'\in J(F')\) is divisible by \(b\), yielding a symmetric cubic \(H_3\in S_3\) with \(bH_3\in J(F')\) that absorbs one kernel direction of \(\dot a\).

At \(d=2\) the partial derivatives of \(F'\) have degree five and create no such annihilators in \(S_2\), allowing the two-dimensional kernel of \(\mu_\lambda\) below to produce a nonzero pairing.

**Finite results.** Let \(\mathcal I^\circ\subset\mathcal I\) be the open set of triples \((F,R,s)\) with \(\operatorname{Sing}(Y_s)=\Sigma\). A class with numerator \(\lambda\in R(F')_{12}^{[\det]}\) stays of type \((2,2)\) to first order along a tangent vector \((\dot R,\dot s)\) of \(\mathcal K\) exactly when that vector lies in the kernel of

\[
\mu_\lambda:(\dot R,\dot s)\longmapsto\bigl[(-\dot R\,q_sq_{-s}+2s\,\dot s\,R\,\delta_1^2)\,\lambda\bigr]\in R(F')_{18}^{[\det]} .
\]

At the Fermat member \(F_0\), the verifier [`scripts/verify-hodge-locus-span.py`](../scripts/verify-hodge-locus-span.py) checks the following finite statements modulo \(109\):

| Calculation | Result |
| --- | --- |
| \(\dim S_6^H\) and the four \(P\)-invariant sectors at \(F_0\) | \(40\), and the table above |
| Rank of the multiplication \(R(F_0)_6^H\otimes R(F_0)_6^{[\chi\det]}\to R(F_0)_{12}^{[\chi\det]}\) | \(102\), the dimension of the target |
| Matrices \(\Xi\) on \(R(F_0)_6^{[\chi\det]}\) with \(\Xi^{\mathsf T}\theta=\theta\,\Xi\) for three combinations \(\theta\) of the forms \(\theta_{g,h}\) | the scalars: rank \(1088\) of \(1089\) |

These three lines verify the hypotheses of the weight-four Higgs lemma at \(F_0\). A rank modulo \(109\) is a lower bound for the rank in characteristic zero, and the scalars always commute with the forms.

For the seed point, take \(p_0=(F_0,0,2)\), where \(R=0\) and \(F=F'=F_0\). By Fermat nodality above, \(p_0\in\mathcal I^\circ\). In the Fermat Jacobian ring \(R(F_0)=\mathbb Q[Z_0,\ldots,Z_5]/(Z_0^5,\ldots,Z_5^5)\), the space \(R(F_0)_{18}^{[\det]}\) is three-dimensional with basis

\[
\begin{aligned}
e_1&=(X_0^3Y_0-X_0Y_0^3)(X_1^4Y_1^2-X_1^2Y_1^4)X_2^4Y_2^4,\\
e_2&=(X_0^4Y_0^2-X_0^2Y_0^4)(X_1^3Y_1-X_1Y_1^3)X_2^4Y_2^4,\\
e_3&=(X_0^4Y_0^2-X_0^2Y_0^4)(X_1^4Y_1^2-X_1^2Y_1^4)X_2^3Y_2^3,
\end{aligned}
\]

and the socle \(R(F_0)_{24}^H\) is spanned by \(X_0^4X_1^4X_2^4Y_0^4Y_1^4Y_2^4\). Take

\[
\begin{aligned}
\lambda_0&=(X_0^2-Y_0^2)(X_1^4-Y_1^4)X_2^3Y_2^3+(X_0^2-Y_0^2)(X_1^3Y_1-X_1Y_1^3)X_2^2Y_2^4+(X_0^3Y_0-X_0Y_0^3)(X_1^2-Y_1^2)X_2^4Y_2^2\in R(F_0)_{12}^{[\det]},\\
A'&=(X_0^2+Y_0^2)X_1Y_1X_2^2\in S_6^{[\chi\det]}.
\end{aligned}
\]

On the basis \((X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2;\,\partial_s)\) of \(T_{(0,2)}\mathcal K\), the derivative \(\partial F'=-\dot R\,q_2q_{-2}\) gives \(\mu_{\lambda_0}(X_0^2+Y_0^2,0)=0\), \(\mu_{\lambda_0}(0,1)=0\), and

\[
\mu_{\lambda_0}(X_1^2+Y_1^2,0)=3e_3,\qquad
\mu_{\lambda_0}(X_2^2,0)=3e_2,\qquad
\mu_{\lambda_0}(Y_2^2,0)=-12e_1
\]

in \(R(F_0)_{18}^{[\det]}\). Thus \(\mu_{\lambda_0}\) is surjective of rank three, with kernel spanned by \(v_1=(X_0^2+Y_0^2,0)\) and \(v_2=(0,1)\). Then \(\kappa=X_0^2+Y_0^2\), and in \(R(F_0)_{24}\)

\[
\lambda_0\,A'\,\kappa\,\delta_0\delta_1=4\,X_0^4X_1^4X_2^4Y_0^4Y_1^4Y_2^4\ne0.
\]

The verifier checks these exact identities over \(\mathbb Z\), together with the first check of the remark above on \((F_0+5(X_0^2+Y_0^2)q_2q_{-2},\,5(X_0^2+Y_0^2),\,2)\) (where \(4R\,\delta_1^2\lambda_0\in J(F_0)\), so \(\mu_{\lambda_0}\) and \(\kappa\) are unchanged) and the explicit cycle calculation below.

**Proof of the paired-exchange support theorem.** By the table of sectors, it remains to prove the assertion for \(e_\chi\) and \(H^4(X,\mathbb Q)[\chi]\). Throughout, \(A'=(X_0^2+Y_0^2)X_1Y_1X_2^2\in S_6^{[\chi\det]}\), with class \(\alpha_{A'}\in H^{3,1}(X)[\chi]\) on each member \(X\), and "the pairing" at a point of \(\mathcal I^\circ\) and a class with numerator \(\lambda\) and surjective \(\mu_\lambda\) is the number \(\operatorname{soc}_{R(F')}(\lambda A'\kappa\,\delta_0\delta_1)\) for a basis of \(\ker\mu_\lambda\).

*A rational class.* Let \(X_0=V(F_0)\). The finite diagonal group \(G_6=\mu_6^6/\Delta(\mu_6)\) acts by automorphisms of \(X_0\) fixing the hyperplane class, hence \(\mathbb Q\)-linearly on \(H^4(X_0,\mathbb Q)_{\mathrm{prim}}\). Under Griffiths's residue isomorphism, each reduced monomial \(Z_0^{a_0}\cdots Z_5^{a_5}\) (\(0\le a_j\le4\)) of degree \(6q\) spans a one-dimensional \(G_6\)-eigenspace \(V_\alpha\subset H^{4-q,q}(X_0,\mathbb C)_{\mathrm{prim}}\) with character \(\chi_\alpha(g)=\prod_{j=0}^5\zeta_j^{\alpha_j}\), where \(\alpha_j=a_j+1\in\{1,\ldots,5\}\) and \(\sum_{j=0}^5\alpha_j=6(q+1)\). These characters are pairwise distinct on \(G_6\), and \(H^{2,2}(X_0,\mathbb C)_{\mathrm{prim}}=\bigoplus_{\alpha\in I_{2,2}}V_\alpha\) for \(I_{2,2}=\{\alpha\in\{1,\ldots,5\}^6:\sum_j\alpha_j=18\}\). Complex conjugation \(\zeta_6\mapsto\zeta_6^{-1}\) generates \(\operatorname{Gal}(\mathbb Q(\zeta_6)/\mathbb Q)\) and sends \(\chi_\alpha\) to \(\chi_{\bar\alpha}\) with \(\bar\alpha_j=6-\alpha_j\), preserving \(I_{2,2}\). The sums \(\sum_{\alpha\in I_{2,2}}\chi_\alpha(g)^{-1}\) therefore lie in \(\mathbb Z\) for all \(g\in G_6\), and the projector

\[
\Pi_{2,2}=\frac1{|G_6|}\sum_{g\in G_6}\biggl(\sum_{\alpha\in I_{2,2}}\chi_\alpha(g)^{-1}\biggr)g^*\in\mathbb Q[G_6]
\]

maps \(H^4(X_0,\mathbb Q)_{\mathrm{prim}}\) onto \(H^{2,2}(X_0,\mathbb Q)_{\mathrm{prim}}\) and induces the projection \(H^4(X_0,\mathbb C)_{\mathrm{prim}}\to H^{2,2}(X_0,\mathbb C)_{\mathrm{prim}}\) after extending scalars. Taking \(H\)-invariants gives \(H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\otimes_{\mathbb Q}\mathbb C=H^{2,2}(X_0,\mathbb C)^H_{\mathrm{prim}}\simeq R(F_0)_{12}^{[\det]}\). Because surjectivity of \(\mu_\lambda\) and nonvanishing of the pairing are Zariski-open conditions on \(R(F_0)_{12}^{[\det]}\) witnessed by \(\lambda_0\), they hold for a rational class \(\gamma\in H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\) at \(p_0=(F_0,0,2)\).

*Algebraic representatives.* Let \(\mathbb B\subset\widetilde{\mathcal B}_H\) be a small ball around \(F_0=\pi_2(p_0)\). Let \(N_\gamma\subset\mathbb B\) be the locus on which the flat transport of \(\gamma\) stays of type \((2,2)\). As in the integration lemma of §3D.1, it is the zero set of a section of the bundle of the spaces \(H^{1,3}(X')^H\), of rank three, with derivative \(\mu_\gamma\). This derivative is surjective already on the tangent space of \(\mathcal K\). So, for \(\mathbb B\) small, \(N_\gamma\) is a connected submanifold of codimension three, and \(\pi_2^{-1}(N_\gamma)\) is a submanifold of \(\mathcal I\) that \(\pi_2\) maps submersively to \(N_\gamma\). The points of \(\pi_2^{-1}(N_\gamma)\cap\mathcal I^\circ\) at which \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\) and the pairing is nonzero form an open subset that contains \(p_0\). Shrink \(\mathbb B\) until every point of \(N_\gamma\) lies under such a point.

At every point of \(N_\gamma\) the class \(\gamma\) is an \(H\)-invariant rational Hodge class on a smooth \(H\)-invariant sextic. It is algebraic, so a positive multiple of it is the difference of the classes of two effective cycles of dimension two. As in the proof of the specialization lemma of §3.6, such pairs of cycles, with their integral multiplicities, are parametrized by countably many products of relative Hilbert schemes, projective over \(\widetilde{\mathcal B}_H\), each with finitely many irreducible components. Over \(\mathbb B\), the difference of the two classes is locally constant on each of them. Consider the connected components of their parts over \(\mathbb B\) on which this difference is a multiple of the transport of \(\gamma\), and intersect them with the irreducible components. This gives countably many analytic spaces, proper over \(\mathbb B\), whose images are closed analytic subsets of \(\mathbb B\) that lie in \(N_\gamma\) and cover it. By Baire's theorem one image contains a nonempty open subset of \(N_\gamma\). It is then all of \(N_\gamma\), a connected manifold.

So there are an integer \(m>0\), an irreducible component \(\mathcal M\) of one of these parameter spaces, and an open subset \(\mathcal M_\gamma\subset\mathcal M\) that maps onto \(N_\gamma\), such that the pairs of \(\mathcal M_\gamma\) have class \(m\gamma\). The image \(M\) of \(\mathcal M\) in \(\widetilde{\mathcal B}_H\) is an irreducible closed subvariety that contains \(N_\gamma\) and has its dimension. Replace \(\mathcal M\) by an irreducible subvariety through a general point of \(\mathcal M_\gamma\) that is generically finite over \(M\). At a general point of \(N_\gamma\) the variety \(M\) is smooth and coincides with \(N_\gamma\), and \(\mathcal M\to M\) is étale over it. So there are a point \(F'_2\in N_\gamma\) and a point \(m_2\in\mathcal M_\gamma\) over it such that, near \(m_2\), the map \(\mathcal M\to\widetilde{\mathcal B}_H\) is an isomorphism onto \(N_\gamma\) near \(F'_2\).

*A family of surfaces.* Let \(p_2\in\mathcal I^\circ\) be a point over \(F'_2\) at which \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\) and the pairing is nonzero. Let \(\mathcal T=\mathcal I^\circ\times_{\widetilde{\mathcal B}_H}\mathcal M\), formed with \(\pi_2\), and let \(\psi:\mathcal T\to\widetilde{\mathcal B}_H\) be induced by \(\pi_1\). Near \(t_2=(p_2,m_2)\) the variety \(\mathcal T\) is \(\pi_2^{-1}(N_\gamma)\), a submanifold of \(\mathcal I^\circ\) of codimension three. The map \(\psi\) is submersive at \(t_2\), because \(\mu_\gamma\) is surjective on the tangent space of \(\mathcal K\). Near \(t_2\) its fiber \(Z\) through \(t_2\) is a smooth algebraic surface, and its map to \(\mathcal K^\circ\) is unramified, with tangent plane \(\ker\mu_\gamma\). The universal pairs of cycles, with the coefficients \(\pm1/m\), give a cycle \(\mathcal W\) over \(\mathcal T\) near \(t_2\) whose fibers have class \(\gamma\). By the two-form formula, for a basis \(v_1,v_2\) of \(\ker\mu_\gamma\) and the correspondence \(\Gamma\) of that formula,

\[
(\Gamma^*\alpha_{A'})(v_1,v_2)=c_0\,\operatorname{soc}_{R(F')}\bigl(\lambda\,A'\,\kappa\,\delta_0\delta_1\bigr)\ne0
\qquad\text{at }t_2 ,
\]

where \(\lambda\) is the numerator of \(\gamma\).

Let \(\mathcal T_0\) be the irreducible component of \(\mathcal T\) through \(t_2\). It dominates \(\widetilde{\mathcal B}_H\) with fibers of dimension two, and it carries the universal cycles and their intersections with the threefolds \(Y_s\). Complete \(\psi:\mathcal T_0\to\widetilde{\mathcal B}_H\) to a projective morphism, resolve its singularities, and restrict to a nonempty Zariski-open \(\mathcal U\subset\widetilde{\mathcal B}_H\) over which the result is smooth. After a finite étale cover \(B'\to\mathcal U\), this gives a smooth projective family of surfaces \(\overline{\mathcal Z}\to B'\), whose fibers may be disconnected, with a section through each component of each fiber and a relatively ample class \(\ell\). It also gives a relative correspondence \(\Gamma\in\operatorname{CH}^3(\overline{\mathcal Z}\times_{B'}\mathcal X_{B'})_{\mathbb Q}\), the closure of the one above. The classes \(\Gamma_{b'}^*\alpha_{A'}\) form a holomorphic section of the bundle of the spaces \(H^{2,0}(\overline Z_{b'})\). At the points \(b'\) over sextics near \(\psi(t_2)\), it restricts to a nonzero two-form on an open subset of \(\overline Z_{b'}\), by the display and the openness of nonvanishing. So \(\Gamma_{b'}^*\alpha_{A'}\ne0\) for general \(b'\).

*The sector.* On each component of \(\overline Z_{b'}\), with its point \(p\), let

\[
\pi_{\mathrm{prim}}=\Delta-[p]\times\overline Z_{b'}-\overline Z_{b'}\times[p]-\frac1{\ell^2}\,\ell\times\ell ,
\]

a symmetric correspondence that kills \(H^0\), \(H^4\) and \(\ell\), and fixes the rest of the cohomology. Put \(\Gamma'=e_\chi\circ\Gamma\circ\pi_{\mathrm{prim}}\). The odd cohomology of \(X_{b'}\) vanishes, and \(e_\chi\) kills \(h^2\) and \(H^{2k}(X_{b'})\) for \(k\ne2\). So \(\Gamma'_*\) vanishes outside \(H^2(\overline Z_{b'})_{\mathrm{prim}}\), the orthogonal complement of \(\ell\), and maps it into \(H^4(X_{b'})[\chi]\). The projector \(e_\chi\) is self-adjoint for the intersection form and fixes \(\alpha_{A'}\), and holomorphic two-forms are primitive. So \(\Gamma'^*\alpha_{A'}=\Gamma^*\alpha_{A'}\ne0\) for general \(b'\), and the spaces \(\Gamma'_*H^2(\overline Z_{b'},\mathbb Q)_{\mathrm{prim}}\) form a nonzero rational sub-variation of the pullback of \(H^4(\mathcal X/\mathcal B_H,\mathbb Q)[\chi]\) to \(B'\). The three finite results at \(F_0\) verify the hypotheses of the weight-four Higgs lemma, and \(B'\) dominates \(\mathcal B_H\). The sub-variation is therefore everything: for every \(b'\),

\[
\Gamma'_*H^2(\overline Z_{b'},\mathbb Q)_{\mathrm{prim}}=H^4(X_{b'},\mathbb Q)[\chi].
\]

*The projector.* Let \(D\subset X_{b'}\) be an \(H\)-stable divisor that contains the image of \(\Gamma_{b'}\). Then \(\Gamma'_{b'}\) is supported on \(\overline Z_{b'}\times D\). On \(H^2(\overline Z_{b'})_{\mathrm{prim}}\) the intersection form has the signs \((+,-,+)\) on the types \((2,0)\), \((1,1)\), \((0,2)\). On \(H^4(X_{b'})_{\mathrm{prim}}\) it has the signs \((-,+,-)\) on the types \((3,1)\), \((2,2)\), \((1,3)\). The map \(\Gamma'_*\) raises both Hodge indices by one, so \(-{}^t\Gamma'_*\) is the adjoint of \(\Gamma'_*\) for the two positive definite Hodge metrics. Consequently \(\Gamma'\circ{}^t\Gamma'\) is invertible on \(H^4(X_{b'},\mathbb Q)[\chi]\), and it is zero on the other degrees and sectors of \(H^*(X_{b'},\mathbb Q)\). A polynomial in it without constant term has the class of \(e_\chi\), and it is a rational cycle supported on \(D\times D\).

This holds for every member in \(\mathcal U\). Since \(e_\chi\) is a relative algebraic correspondence over the connected family \(\mathcal B_H\), the [supported-projector specialization of §3.6](03-geometric-support.md#36-supported-projectors-in-families) extends the supported representative to every smooth member. ∎

Although the rational Hodge class \(\gamma\) is produced directly at \(F_0\) without a density argument, moving it along \(N_\gamma\) still uses the Hodge conjecture on the nearby smooth fourfolds \(X'\) and Baire's theorem on relative Hilbert schemes. The Pfaffian construction below supplies explicit moving curves and a support on the general member.

**Remark: an explicit cycle at the Fermat member.** Let \(r=2^{1/3}\) and let \(w=e^{\pi i/6}\) be a primitive twelfth root of unity (so \(w^6=-1\), \(w^3=i\), and \(w^4-w^2+1=0\)). On \(X_0=V(F_0)\), consider the Aoki–Shioda surface ([Braun–Fortin–Lopez Garcia–Villaflor Loyola, §2.2](https://arxiv.org/abs/2401.00470)) and two Fermat planes

\[
\begin{aligned}
S_{\mathrm{AS}}&=V\bigl(X_2^2-rX_0Y_2,\;Y_0^3-i(X_0^3+Y_2^3),\;X_1-wY_1\bigr),\\
\Pi_1&=V\bigl(X_0-wX_2,\;X_1-wY_1,\;Y_0-wY_2\bigr),\\
\Pi_2&=V\bigl(X_0-wY_0,\;X_1-wY_2,\;X_2-wY_1\bigr),
\end{aligned}
\]

each cut out as a complete intersection \(f_1=f_2=f_3=0\) in a decomposition \(F_0=f_1g_1+f_2g_2+f_3g_3\). Set \(\gamma=[S_{\mathrm{AS}}]^H_{\mathrm{prim}}+[\Pi_1]^H_{\mathrm{prim}}+[\Pi_2]^H_{\mathrm{prim}}\in H^{2,2}(X_0,\mathbb Q)^H_{\mathrm{prim}}\). By [Villaflor Loyola, Theorem 1](https://arxiv.org/abs/1812.03964), the \(H\)-invariant primitive class of each surface is represented in \(R(F_0)_{12}^{[\det]}\) by a nonzero scalar multiple (\(c_{\mathrm{AS}},c_{\Pi_1},c_{\Pi_2}\in\mathbb C^\times\)) of the \(\det\)-projection \(e_{\det}=\frac1{|H|}\sum_{g\in H}\det(g)\,g^*\) applied to \(\det(\partial(f_1,g_1,f_2,g_2,f_3,g_3)/\partial(Z_0,\ldots,Z_5))\). In the basis \((e_1,e_2,e_3)\) of \(R(F_0)_{18}^{[\det]}\) and \((X_0^2+Y_0^2,\,X_1^2+Y_1^2,\,X_2^2,\,Y_2^2;\,\partial_s)\) of \(T_{(0,2)}\mathcal K\), the three surfaces decouple across the three rows of \(\mu_\gamma\)—\(\Pi_2\) in \(e_1\), \(\Pi_1\) in \(e_2\), and \(S_{\mathrm{AS}}\) in \(e_3\)—with matrix

\[
\begin{pmatrix}
0 & 0 & -648\,c_{\Pi_2}w^2 & -648\,c_{\Pi_2}(w^2-1) & 0\\
0 & 0 & -162\,c_{\Pi_1}w^2 & 162\,c_{\Pi_1}w^2 & 0\\
0 & 486\,c_{\mathrm{AS}}\,r(2w^2-1) & 0 & 0 & 0
\end{pmatrix}.
\]

Since \((2w^2-1)^2=-3\), the map \(\mu_\gamma\) has rank three and kernel \(\langle(X_0^2+Y_0^2,0),(0,1)\rangle\) for any nonzero \(c_{\mathrm{AS}},c_{\Pi_1},c_{\Pi_2}\). Taking \(\kappa=X_0^2+Y_0^2\), only \(\Pi_1\) contributes to the pairing on \(A'=(X_0^2+Y_0^2)X_1Y_1X_2^2\), giving \(\operatorname{soc}_{R(F_0)}(\lambda_\gamma A'\kappa\,\delta_0\delta_1)=-216\,c_{\Pi_1}w^2\ne0\) (and \(-216\,c_{\Pi_1}\ne0\) on \(X_1Y_1X_2^4\)), independently of the relative proportionality constants. This realizes the seed class \(\gamma\) explicitly by algebraic cycles at \(F_0\); the Hodge conjecture is still needed to lift its flat transport to algebraic cycles across \(N_\gamma\).

### The divisor swept out by Pfaffian curves

For a general member of the paired-exchange family one can specify a support for the projector by equations. We give a second construction of the correspondence, using the [Pfaffian criterion of §3B.14](03b-weighted-threefolds.md#a-pfaffian-family-of-curves). The parameter surface now consists of presentations of the **same** fourfold.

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

**A fixed-fiber statement.** For fixed \(F\) take the open set of presentations where the differential to the forty coefficients is onto and the locus
\[
 Z_b=\{q_s=0,\ \operatorname{rank}M_{\{1,\ldots,5\}}\le 2\}\subset X
\]
has dimension at most one. Here \(b\) denotes the presentation and the submatrix is the leading principal block. This open set is a smooth surface when nonempty. Denote by \(D_F\) the union of the divisorial components of the closure of the swept locus and their \(H\)-translates.

There is a Zariski open neighborhood of the smooth diagonal members in this family on which
\[
 H^{3,1}(X)[\chi]\ \text{is supported on}\ D_F .
\]
The same conclusion holds for **every** member over a number field reducing to a smooth diagonal member at a place above five. In particular one can form the supporting locus directly over the given fourfold, without taking limits of divisors on other fourfolds.

We prove this by spanning the conjugate \(33\)-space using the values and one vertical derivative of the trace in §3B.14. Each component of the surface contributes by the span assertion there. A component of the incidence projecting to codimension at least two in \(X\) contributes zero in these types by coniveau. Thus the indicated divisorial components suffice.

**The divided trace.** Use \(\Theta/5\), which has integral coefficients in the universal variables. Indeed, writing \(C=dM\cdot P\), the expansion in §3B.14 gives
\[
 f^3\cdot\operatorname{Tr}\big((dM\wedge dP)^3\big)
 =3\operatorname{Tr}(C^5)\wedge df .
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
The [finite calculation](../scripts/verify_pfaffian.py) gives the diagonal coefficients \((1,1,1,1,1,2)\) in the order \(X_0,X_1,X_2,Y_0,Y_1,Y_2\). The forty columns of the differential complementary to \(R_1,s\), where \(R_1=[z_1]R\), are independent. On the three-space
\[
 Y_1=X_0+3X_1+4X_2+3Y_0,\qquad Y_2=4X_0+4X_2
\]
the multiples of the quadric and the five quartic Pfaffians in degree nine have rank \(220=\binom{12}{3}\). Thus \(Z_b\) misses this three-space and has dimension at most one.

**The two rows.** Use \(R_1,s\) in that order as local coordinates on the presentation surface. Form the coefficient of the divided trace and its derivative in \(s\) at fixed \(F,R_1\), projecting both numerators to \(\chi\cdot\det\). In the diagonal Jacobian ring retain exponents \(0\le e_i\le4\). Take one representative per exchange orbit, even in each pair and odd in the \(Y\)-block. Group the resulting \(33\) columns by
\[
 (e_0+e_3,\ e_1+e_4,\ e_2,\ e_5\bmod 6),\qquad (e_3,e_4\bmod 2),
\]
with each modulus applying throughout its tuple. There are \(25\) singleton columns, all nonzero, and four pairs, all independent.

For the computation one solves the two linear systems for the normalized tangent vectors. A step of five times the second vector keeps the output fixed modulo \(25\). Recompute both vectors there. Evaluate the ordinary trace modulo \(125\) at the two points, divide by five, then divide the difference by five to recover the derivative modulo five. This works for any lifts since the divided trace and normalized vectors are regular at the sample. To extract \(x^e\) from either degree-eighteen row, sum its values against \(x^{4\mathbf1-e}\) on \(\mathbb F_5^6\). The total degree is \(24\), so all six exponents must equal four for the sum to survive.

These weights describe the action of independent sixth roots on the first two pairs and the last two individual coordinates, with independent signs on \(Y_0,Y_1\), up to the common volume character. The action preserves the diagonal equation and commutes with the numerator projection. Indeed conjugating either exchange by a sign only adds a paired sign. Character orthogonality now shows that the translates of the two rows span all \(33\) dimensions.

To see these translates inside the same construction, let a diagonal substitution scale \(p\) by a diagonal matrix \(L\) and send \(z\) to \(z'\). Put \(\Delta=\det L\). Replace \(N\) by \(L\cdot N(z')\cdot L\) and \(c\) by \(c/\Delta^2\). The substituted \(q_{\pm s}\) are a common scalar times \(q_{\pm s'}\), so absorb the square of this scalar into \(R(z')\). This gives an invertible transformation of presentations. The normalized alternating matrix differs from the substituted one by a constant diagonal congruence of determinant one. Indeed \(L\cdot J(Lp)\cdot L=\Delta\cdot J(p)\), so before last-coordinate normalization the congruence has blocks \(\Delta^{-3/2}L,\Delta^{-1/2}L\), and normalization multiplies its last entry by \(\Delta^4\). Hence the leading rank condition is preserved and the trace transforms by pullback. The coordinate change on the two motions is a constant rescaling.

Finally the same substitutions over the algebraic closure take the sample equation to any smooth invariant diagonal sextic. The incidence of finitely many presentations over a common sextic is smooth over the coefficient space at this tuple by the forty-column test. The dimension bound on the curves is open by properness. The rank condition on the two rows at all these points together is open as well. The degree-eighteen Jacobian quotient has constant rank by the Koszul resolution, and the character projection is defined over \(\mathbb Z_{(5)}\). The image of the resulting smooth open is open, contains the diagonal locus in characteristic five and contains its characteristic-zero diagonal lifts. Equivalently, at any given lift one may lift the presentations simultaneously by the invertible minors. Nonemptiness of this open fiber persists over \(\mathbb C\). This proves the fixed-fiber statement.

**The universal divisor.** In each presentation impose \(q_s=0\) and rank at most two on the leading five by five block of \(M\). These equations imply \(F=0\). In the product of the presentation space with \(\mathbb P^5\) they have just one component of codimension four, which is rational, and no component of smaller codimension. Indeed work first where \(p_2\cdot\delta_1\ne0\). Using the first two indices as a pivot, the vanishing of the remaining alternating Schur complement gives
\[
 p^{\mathsf T}\cdot N_{\bullet 0}=p^{\mathsf T}\cdot N_{\bullet 1}=0,\qquad
 c\cdot(N_{00}\cdot N_{11}-N_{01}\cdot N_{10})+p_2^2=0 .
\]
Together with the quadric these solve successively for \(s\), the coefficients of \(z_2\) in \(N_{20},N_{21}\), and \(c\).

Here are the boundary checks. The locus \(z=0\) already has codimension four and \(q_s\) cuts it properly. At \(p=0,\ z\ne0\) the quadric cuts each coordinate plane properly and the first two columns of \(N(z)\) must be dependent. Where \(p,z\) are both nonzero, use any nonzero pivot of \(c\cdot J(p)\). The first two columns of \(N(z)\) vary freely. The rank condition puts both in the image of \(J(p)\), then imposes one determinant equation on their four free coordinates. This gives codimension three over every such point. The excluded locus \(p_2\cdot\delta_1=0\) cuts the irreducible quadric family \(q_s=0\) properly.

Take a general \(F\) and a smooth open surface \(B\) in a component of its space of presentations where the trace test holds. After shrinking, the incidence has codimension at least three in \(X\times B\) by the dimension bound. The Pfaffian criterion supplies a contributing component even after shrinking, so one obtains a family of curves. Close the component over a smooth projective completion \(\bar B\). For an appropriate choice of the component its projection to \(X\), together with its \(H\)-translates, supports the whole \(\chi\)-sector.

Indeed one can spread the completions and component cycles over a generically finite dominant base change of the coefficient space and shrink to a smooth family. The components at the geometric generic point and a resolution of the completion are defined over a finite extension. At least one projected correspondence has nonzero image on the primitive second cohomology of the surface. As in the sector and projector steps above, the weight-four Higgs lemma makes its image the whole sector, and composition with the transpose gives the supported projector.

Consequently the rational chart above maps dominantly to an irreducible divisor in the universal fourfold over the forty coefficients. Its image has dimension at most \(43\), and a general fiber of the image over the coefficients has dimension at least three since a subset of codimension two in \(X\) cannot support a nonzero \((3,1)\) class. The image closure is \(H\)-stable. An exchange replaces \(s\) by \(-s\), while negating all \(Y_i\) negates \(p\) and preserves the three displayed equations. The [specialization argument of §3.6](03-geometric-support.md#36-supported-projectors-in-families) again gives the theorem for every smooth member. At a special member one specializes the correspondence. The equations for a general fiber need not retain the same dimensions there.

**Example: a quadric-contact sextic.** Consider

\[
F=\sum_{i=0}^2\bigl(X_i^6+Y_i^6\bigr)
+5(X_0^2+Y_0^2)\bigl(X_0^2Y_0^2+X_1^2Y_1^2+X_1X_2Y_1Y_2+X_2^2Y_2^2\bigr)
+\tfrac57 X_0X_1Y_0Y_1\bigl(X_2^2+2Y_2^2\bigr).
\]

Every term is invariant under \(H\), and modulo \(5\) the equation reduces to the smooth Fermat sextic \(F_0\). Hence \(X=V(F)\) is smooth and \(H^4(X,\mathbb Q)^\tau\subseteq N^1_{\text{a}}H^4(X,\mathbb Q)\). By [Chapter 1B](01-certificates.md) and the [pole-order reduction of §3.5](03-geometric-support.md#35-from-divisor-support-to-every-pole-order), every \(Y\)-odd numerator admits a rational certificate at every positive pole order. In particular, at \(q=1\) the numerator \(A=X_0^3Y_0^3\) is invariant under both exchanges and even in each pair \((X_i,Y_i)\), so its residue lies in \(H^{3,1}(X)[\chi]\). The fixed-fiber statement supports this residue on \(D_F\). Thus a reduced equation cutting out that divisor on \(X\) suffices as denominator by the [prescribed-support theorem](01-certificates.md#prescribed-support-and-pole-multiplicity). Such an equation exists by the Lefschetz theorem on the Picard group and projective normality. The construction specifies the locus by incidence, leaving the elimination to obtain an equation.

## 3D.9 Weierstrass pencils, moving curves, and singular-pencil specialization

The moving-curve and supported-projector mechanism also applies to pencils of Calabi–Yau Weierstrass threefolds over \(\mathbb P^1_a\times\mathbb P^1_s\) carrying an involution \(\beta\) that negates the holomorphic three-form, and extends across pencils whose every member is singular.

**The \(\beta\)-even Weierstrass threefold family.** On \(B=\mathbb P^1_a\times\mathbb P^1_s\) with \(L=-K_B=\mathcal O(2,2)\), consider a smooth Weierstrass threefold \(W\subset\mathbb P(\mathcal O_B\oplus L^{-2}\oplus L^{-3})\),
\[
Y^2Z=X^3+P(a,s)XZ^2+Q(a,s)Z^3,
\qquad
P\in H^0(B,\mathcal O(8,8)),\quad Q\in H^0(B,\mathcal O(12,12)).
\]
Its discriminant \(\Delta=4P^3+27Q^2\) meets the \(192\) cusps \(P=Q=0\), giving \(\chi(W)=-60\,c_1(B)^2=-480\), \(h^{1,1}(W)=3\), \(h^{2,1}(W)=243\), and \(b_3(W)=488\). Let \(\iota(a,s,X,Y)=(a,s,X,-Y)\) be the fiber inversion and restrict to the \(\beta\)-even subfamily where \(P\) and \(Q\) are invariant under \((a,s)\mapsto(-a,-s)\) (\(\dim H^0(\mathcal O(8,8))^{\mathrm{even}}=41\), \(\dim H^0(\mathcal O(12,12))^{\mathrm{even}}=85\)), equipped with the commuting involution
\[
\beta(a,s,X,Y)=(-a,-s,X,-Y).
\]
On \(W\), \(\iota\) acts by \(+1\) on all even cohomology \(H^{2k}(W)\) and by \(-1\) on all of \(H^3(W)\). Meanwhile \(\beta\) negates the holomorphic three-form \(\omega_W=da\wedge ds\wedge dX/(2Y)\) and fixes exactly \(4\times 4=16\) isolated points (the four two-torsion points in each smooth fiber over \((a,s)\in\{0,\infty\}^2\)). By the topological Lefschetz fixed-point formula, \(\operatorname{Tr}(\beta\mid H^3(W))=(1+3+3+1)-16=-8\), so the \((\beta=+1,\iota=-1)\) eigenspace
\[
H^3(W,\mathbb Q)^{\beta=+1}
\]
has dimension \(240\) and pure level-one Hodge type \((0,120,120,0)\) (matching the \(40+84-4=120\) \(\beta\)-odd deformations of \((P,Q)\) modulo odd automorphisms of \(\mathbb P^1\times\mathbb P^1\)).

If the given pencil lies entirely in the discriminant, the support calculation for smooth Weierstrass members cannot be applied to its fibers. The [relative support corollary](01a-generic-fiber.md#fiberwise-support) would require support on smooth models of the actual fibers. Here we instead specialize a correspondence on a smooth open of the total space.

**Weierstrass singular-pencil support theorem.** Let \(\mathcal W_0\to\mathbb P^1_\lambda\) be a pencil of \(\beta\)-even Weierstrass threefolds over \(\mathbb P^1_a\times\mathbb P^1_s\) whose total space \(\mathcal W_0\) is reduced and irreducible with a nonempty smooth locus \(U_0=\mathcal W_0^{\mathrm{sm}}\), even if every individual fiber \(W_\lambda\) is singular. Let \(\widetilde W_0\) be a \(\langle\beta,\iota\rangle\)-equivariant smooth projective resolution of \(\mathcal W_0\) isomorphic to \(\mathcal W_0\) over \(U_0\). Then
\[
H^4(\widetilde W_0,\mathbb Q)^{\beta=+1,\,\iota=-1}\subseteq N^1_{\text{a}}H^4(\widetilde W_0,\mathbb Q).
\]

**Proof.** The argument proceeds in four steps.

1. *Moving curves and Gorenstein socle duality.* On the universal \(\beta\)-even family write
   \[
   Q=c^2+ef-h^3-Ph
   \]
   with \(h\in H^0(\mathcal O(4,4))^{\mathrm{even}}\) (\(\dim 13\)), \(e,f\in H^0(\mathcal O(6,6))^{\mathrm{even}}\) (\(\dim 25\) each), and \(c\in H^0(\mathcal O(6,6))^{\mathrm{odd}}\) (\(\dim 24\)). On \(W\), the curve \(C=\{e=0,\;X=h,\;Y=c\}\) is \(\beta\)-invariant. Removing the one-dimensional scaling \((e,f)\mapsto(\mu e,\mu^{-1}f)\) leaves \(13+25+25+24-1=86\) parameters mapping to the \(85\)-dimensional space \(H^0(\mathcal O(12,12))^{\mathrm{even}}\). In the three-dimensional Gorenstein diagonal section ring \(R=\bigoplus_{d\ge0}H^0(B,\mathcal O(d,d))\) (with canonical module \(R(-2)\)), a generic regular sequence \((e,f,c)\) of bidegrees \((6,6,6)\) and parities \((\mathrm{even},\mathrm{even},\mathrm{odd})\) yields an Artinian Gorenstein quotient \(A=R/(e,f,c)\) whose one-dimensional socle \(A_{16}^{\mathrm{odd}}\) has odd parity. Socle duality identifies \(A_{12}^{\mathrm{even}}\simeq(A_4^{\mathrm{odd}})^\vee\) of dimension \(12\), and the differential \(dQ\bmod(e,f,c)\) is multiplication by \(-(3h^2+P):R_4^{\mathrm{even}}\to A_{12}^{\mathrm{even}}\). Finite-field evaluation on a weighted \(5\times5\) grid certifies rank \(12\), proving dominance over the universal \(\beta\)-even base \(\mathcal B\) and yielding a one-dimensional vertical curve family over generic \((P,Q)\in\mathcal U\) with nonzero first-order motion \(L=\dot h\in R_4^{\mathrm{even}}\setminus\{0\}\). Pairing the normal velocity of \(C\) with an odd perturbation \(B\in H^0(\mathcal O(12,12))^{\mathrm{odd}}\) of \(Q\) (representing a class in \(H^{2,1}(W)^{\beta=+1}\) via \(\iota_{\kappa_B}\omega_W\)) computes the Čech residue along \(\{c\ne0\}\cap\{f\ne0\}\) of \(-\frac{LB}{2cf}\,\sigma_C\), where \(\sigma_C=\operatorname{Res}_{e=0}(da\wedge ds/e)\in H^0(C,\omega_C)\), which equals the socle trace of \(LB\in A_{16}^{\mathrm{odd}}\). By Gorenstein socle nondegeneracy on \(A_4^{\mathrm{even}}\times A_{12}^{\mathrm{odd}}\to A_{16}^{\mathrm{odd}}\), there exists \(B\) making this normal-function pairing nonzero.

2. *Picard–Lefschetz irreducibility and supported projector.* On the universal \(\beta\)-even smooth locus \(\mathcal U\subset\mathcal B\), the discriminant has two types of codimension-one components: four hyperplanes where a node occurs at a corner fixed point \((a,s,X,0)\in\operatorname{Fix}(\beta)\), and the single irreducible locus of free \(\beta\)-conjugate pairs of nodes \(\{x,\beta(x)\}\) (a vector bundle over \(\{Y=0\}\setminus\operatorname{Fix}(\beta)\)). At a corner node, \(\beta\) acts on the local coordinates \((a,s,\tilde X,Y)\) as \(\operatorname{diag}(-1,-1,+1,-1)\) of determinant \(-1\), so \(\beta_*(\delta_{\mathrm{corner}})=-\delta_{\mathrm{corner}}\) is orthogonal to \(H^3(W)^{\beta=+1}\) and its Picard–Lefschetz reflection acts trivially on the signed sector. A free pair of nodes yields a single conjugacy class of symplectic transvections \(\gamma\mapsto\gamma-\frac12\langle\gamma,\delta_+\rangle\delta_+\) along \(\delta_+=\delta_x+\delta_{\beta(x)}\in H^3(W)^{\beta=+1}\). Blowing up \(\{t=Z=0\}\) in the projective total incidence \(t(Y^2Z-X^3)-PXZ^2-QZ^3=0\) resolves it into a smooth projective bundle over rational varieties with \(H^3=0\), so by Deligne's invariant-cycle theorem \((H^3(W,\mathbb Q)^{\beta=+1})^{\pi_1(\mathcal U)}=0\). Hence \(H^3(W,\mathbb Q)^{\beta=+1}\) is irreducible under \(\pi_1(\mathcal U)\). The moving-curve correspondence \(\Phi\) therefore surjects onto all \(240\) dimensions; because \(H^3(W)^{\beta=+1}\) has pure level-one type \((0,120,120,0)\), the polarization is definite there, so \(\Phi\circ{}^t\Phi\) is invertible and its characteristic polynomial furnishes a relative algebraic cycle \(\Gamma_{\mathcal U}\in\operatorname{CH}^3(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U})_{\mathbb Q}\) supported on \(\mathcal D_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\) (for the \(\langle\beta,\iota\rangle\)-stable swept divisor \(\mathcal D_{\mathcal U}\subset\mathcal W_{\mathcal U}\)) representing the projector onto \(H^3(W,\mathbb Q)^{\beta=+1}\).

3. *Leray collapse on the universal fiber square.* Projecting the relative fiber square \(\pi^{(2)}:\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\to\mathcal U\) onto the \((\beta=+1,\iota=-1)^{\otimes2}\) eigenspace kills every Künneth summand \(R^a\pi_*\mathbb Q\otimes R^b\pi_*\mathbb Q\) except \((a,b)=(3,3)\), because \(\iota=+1\) on all even cohomology of \(W\). The doubly projected higher direct images therefore vanish outside degree \(6\), so the Leray spectral sequence collapses to \(H^6(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U},\mathbb Q)^{\mathrm{signed}}\cong H^0(\mathcal U,(R^6\pi^{(2)}_*\mathbb Q)^{\mathrm{signed}})\). Since \([\Delta_{\mathcal W_{\mathcal U}/\mathcal U}-\Gamma_{\mathcal U}]^{\mathrm{signed}}\) vanishes fiberwise, it vanishes globally on \(\mathcal W_{\mathcal U}\times_{\mathcal U}\mathcal W_{\mathcal U}\).

4. *Auxiliary deformation, Gysin pushforward, and trivial-normal specialization.* Deform \(\mathcal W_0\) inside the \(\beta\)-even family in one generic auxiliary direction \(\tau\in\Delta\) to a fivefold \(\mathcal Y\to\mathbb P^1_\lambda\times\Delta\) whose generic fiber \(W_{\lambda,\tau}\) (\(\tau\ne0\)) is smooth. Remove the horizontal discriminant \(\Sigma_{\mathrm{horiz}}=\overline{\Sigma_{\mathrm{disc}}\setminus(\mathbb P^1_\lambda\times\{0\})}\) (which meets \(\tau=0\) in finitely many \(\lambda_j\)) and \(\operatorname{Sing}(\mathcal W_0)\) (which lies inside \(\tau=0\)) to obtain a smooth open \(U_{\mathrm{sm}}\subset\mathcal Y\) whose \(\tau\ne0\) slice is the smooth family \(\mathcal Y_V\to V\subset\mathbb P^1_\lambda\times\Delta^*\) and whose \(\tau=0\) slice is a nonempty smooth open \(U_0^\circ\subset U_0\). On \(\mathcal Y_V\times_{\Delta^*}\mathcal Y_V\), pushing \([\Delta_{\mathcal Y_V/V}-\Gamma_V]^{\mathrm{signed}}=0\) forward along the closed codimension-one diagonal \(\iota_\lambda:\mathcal Y_V\times_V\mathcal Y_V\hookrightarrow\mathcal Y_V\times_{\Delta^*}\mathcal Y_V\) (imposing \(\lambda_1=\lambda_2\)) gives the degree-eight identity \([\Delta_{\mathcal Y_V/\Delta^*}-(\iota_\lambda)_*\Gamma_V]^{\mathrm{signed}}=0\) in \(H^8(\mathcal Y_V\times_{\Delta^*}\mathcal Y_V,\mathbb Q)\). Let \(\overline{\mathcal D}\subset U_{\mathrm{sm}}\) be the Zariski closure of the \(\langle\beta,\iota\rangle\)-stable swept divisor \(\mathcal D_V\); no component of \(\overline{\mathcal D}\) lies in \(\tau=0\), so \(\mathcal D_0=\overline{\mathcal D}\cap U_0^\circ\) is a proper closed subset of \(U_0^\circ\). On the smooth ninefold \(\mathcal M=(U_{\mathrm{sm}}\setminus\overline{\mathcal D})\times_\Delta U_{\mathrm{sm}}\) with smooth principal central fiber \(i:M_0=(U_0^\circ\setminus\mathcal D_0)\times U_0^\circ\hookrightarrow\mathcal M\) and open complement \(j:\mathcal M^*\hookrightarrow\mathcal M\), the cycle \((\iota_\lambda)_*\Gamma_V\) misses \(\mathcal M^*\), so \(j^*([\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}})=0\). Exactness of \(H^6(M_0,\mathbb Q)\xrightarrow{i_*}H^8(\mathcal M,\mathbb Q)\xrightarrow{j^*}H^8(\mathcal M^*,\mathbb Q)\) writes \([\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}}=i_*\eta\). Because \(M_0=\{\tau=0\}\) is globally principal in \(\mathcal M\), its normal line bundle \(N_{M_0/\mathcal M}\cong\mathcal O_{M_0}\) is trivial, so the self-intersection formula gives
   \[
   [\Delta_{U_0^\circ}]^{\mathrm{signed}}=i^*[\Delta_{\mathcal M/\Delta}]^{\mathrm{signed}}=i^*i_*\eta=c_1(N_{M_0/\mathcal M})\smile\eta=0
   \qquad\text{in }H^8\bigl((U_0^\circ\setminus\mathcal D_0)\times U_0^\circ,\mathbb Q\bigr).
   \]
   To pass to the smooth projective resolution \(\widetilde W_0\), choose a \(\langle\beta,\iota\rangle\)-invariant ample hyperplane section \(H_{\mathrm{amp}}\subset\widetilde W_0\) and set \(U_0''=(U_0^\circ\setminus\mathcal D_0)\setminus H_{\mathrm{amp}}\subset U_0^\circ\subset\widetilde W_0\). Let \(K_1''=\ker(H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\to H^4(U_0'',\mathbb Q)^{\mathrm{signed}})\) and \(K_2=\ker(H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\to H^4(U_0^\circ,\mathbb Q)^{\mathrm{signed}})\). Because \(U_0''\) misses \(H_{\mathrm{amp}}\), \(K_1''\) contains \(L\cdot H^2(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\), so its orthogonal complement \((K_1'')^\perp=\operatorname{im}(H^4_c(U_0'',\mathbb Q)\to H^4(\widetilde W_0,\mathbb Q))^{\mathrm{signed}}\) is a rational sub-Hodge structure of the primitive cohomology \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\). Pairing \(H^4_c(U_0'')^{\mathrm{signed}}\otimes H^4_c(U_0^\circ)^{\mathrm{signed}}\) against \([\Delta_{U_0^\circ}]^{\mathrm{signed}}=0\) on \(U_0''\times U_0^\circ\) forces \((K_1'')^\perp\perp K_2^\perp\supseteq(K_1'')^\perp\). By the Hodge–Riemann bilinear relations on \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)\)—which are strictly definite on each individual \((p,q)\) component—no nonzero rational sub-Hodge structure of \(H^4_{\mathrm{prim}}(\widetilde W_0,\mathbb Q)\) can be isotropic. Hence \((K_1'')^\perp=0\), so \(K_1''=H^4(\widetilde W_0,\mathbb Q)^{\mathrm{signed}}\subseteq N^1_{\text{a}}H^4(\widetilde W_0,\mathbb Q)\). ∎

**Algebraic twisted-divergence exactness.** Over a field \(k\) of characteristic zero, give \(x_0,x_1,s_1,X,s_0\) the respective bidegrees \((1,0),(1,0),(0,1),(4,4),(0,1)\). Parity refers to simultaneous negation of \(x_1,s_1\). Let \(\mathcal H\) be a nonzero even form of bidegree \((12,12)\). Write \(h,g_*\) for the restrictions of \(\mathcal H,\mathcal G\) at \(s_0=1\) in the variables \(z=(x_0,x_1,s_1,X)\).

For every odd form \(\mathcal G\) of bidegree \((12,12)\) there exists \(w\in k(z)^4\) with
\[
\mathcal D_{h,1/2}(w)=-g_*/h.
\]
This [twisted divergence](01-certificates.md#twisted-divergence-and-singular-specialization) requires no smoothness or discriminant hypothesis on \(\mathcal H\).

*Outline of the trace argument.* The universal even family has \(85+41+13+1=140\) coefficients. A quadratic presentation
\[
\mathcal H=-c^2+ef+(X+h_0)B
\]
of respective diagonal bidegrees \(6,6,6,4,8\) for \(c,e,f,h_0,B\), with only \(c\) odd, gives a curve of presentations after normalizing one coefficient. The [ordinary trace in §3B.13](03b-weighted-threefolds.md#moving-matrix-factorizations) uses the Clifford matrix squaring to \(-\mathcal H\), with **four** logarithmic derivations in **five** variables. One takes the ideal generated by the four derivatives of \(\mathcal H\) and the 61st powers of the five variables. The added powers make the quotient supported at the origin and do not affect bidegree \((30,30)\), where the determinant lies.

The determinant survives in this quotient, so the trace supplies a nonzero regular differential on the parameter curve. Projection along its velocity followed by the quadratic homotopy of §3B.13 produces a rational primitive for one nonzero numerator. Parameter differentiation and the Euler equations propagate this relation to the interior Laurent exponents. For an odd monomial of bidegree \((12,12)\), adding one to each exponent accounts for the logarithmic volume form and puts all five exponents in the interior. [Singular specialization](01-certificates.md#twisted-divergence-and-singular-specialization) gives the assertion for every nonzero specialization of the equation.

**Corollary (higher poles).** For every integer \(r\ge1\) and every odd form \(\mathcal G\) of bidegree \((12r,12r)\), the function \(g_*/h^r\) is a twisted divergence at \(\alpha=1/2\).

*Proof.* Induct on \(r\), starting with the theorem. By linearity take \(\mathcal G\) to be a monomial. For \(r\ge2\) it has an even factor \(\mathcal M\) of bidegree \((12,12)\). Take \(X^3\) if it divides \(\mathcal G\). Otherwise each binary block has degree at least \(12r-8\ge16\). In each block \(u_0^a u_1^b\) take \(u_0^{12-j}u_1^j\) with \(j=\min(12,2\lfloor b/2\rfloor)\). The product of these two factors has the required parity and bidegree.

Write \(\mathcal G=\mathcal M\mathcal G_0\) and put \(m=\mathcal M|_{s_0=1}\), \(g_0=\mathcal G_0|_{s_0=1}\). Apply the induction hypothesis over \(k(t)\) to \(\mathcal H+t\mathcal M\), with restriction \(h_t=h+tm\). The twisted parameter derivative commutes with every twisted spatial derivative, so it preserves their sum of images. Hence
\[
\left(\partial_t-\frac{m}{2h_t}\right)\frac{g_0}{h_t^{r-1}}
=-\left(r-\frac12\right)\frac{g_*}{h_t^r}
\]
is a twisted divergence. The scalar is nonzero and the right-hand side is regular at \(t=0\) since \(h\ne0\). Singular specialization now gives the result even if the primitive has a pole in \(t\). ∎

**Localization.** The degree condition identifies the exceptional case of Euler integration. With \(E=x_0\partial_{x_0}+x_1\partial_{x_1}+4X\partial_X\), one has \(\operatorname{div}E=6\) and \(E(h)=12h\). If \(\mathcal G\) has diagonal degree \(d\), then
\[
\mathcal D_{h,\alpha}\!\left(\frac{g_*}{h^r}E\right)
=\bigl(d+6-12(r+\alpha)\bigr)\frac{g_*}{h^r}.
\]
This integrates every nonresonant degree without a parity hypothesis. At \(\alpha=1/2\) the resonant degree is \(d=12r\). The corollary handles its odd part for \(r\ge1\), and for \(r=0\) the odd part is zero. It follows by decomposition into homogeneous parts that every odd element of the diagonal polynomial ring localized at \(\mathcal H\) therefore restricts to a twisted divergence.

The restriction on the denominator is essential. Take
\[
\mathcal H=x_0^{12}s_0^{12},\qquad
\mathcal G=\frac{2x_0^{18}s_0^{17}}{(x_1^2-x_0^2)s_1X}.
\]
The rational numerator \(\mathcal G\) is odd of bidegree \((12,12)\). With \(s_0=1\) and \(a=x_1/x_0\), however,
\[
h^{-1/2}\frac{g_*}{h}\,dx_0\wedge dx_1\wedge ds_1\wedge dX
=d\log x_0\wedge d\log\frac{a-1}{a+1}
 \wedge d\log s_1\wedge d\log X.
\]
Its iterated residue at \(x_0=0,a=1,s_1=0,X=0\) is \(1\), so it is not rationally exact. Thus degree and parity alone do not extend the theorem to arbitrary rational numerators.

**Example: a sextic with broken paired signs.** Consider the sextic
\[
F=X_0^6+X_1^6+X_2^6+Y_0^6+Y_1^6+Y_2^6+\tfrac12 X_0^3X_1Y_0Y_1+\tfrac13 X_0^2X_1X_2Y_0Y_2+\tfrac12 X_1^3X_2Y_1Y_2.
\]
At any coordinate of maximum modulus \(1\), the pure derivative has modulus \(6\) while the sum of mixed partial-derivative coefficients is at most \(\frac12+\frac13+\frac32=\frac73<6\), so \(X=V(F)\subset\mathbb P^5\) is smooth. Its projective diagonal symmetry group \(G_{36}=\langle g,h\rangle\) of order \(36\) (with \(g=\operatorname{diag}(1,\zeta_6^2,1,\zeta_6,-1,-1)\) and \(h=\operatorname{diag}(1,1,\zeta_6,1,1,\zeta_6^5)\)) fixes \(\operatorname{Res}_X(X_0^3Y_0^3\,\Omega/F^2)\), and its invariant primitive cohomology \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\) has Hodge numbers \((0,22,50,22,0)\), on which the coordinate exchange \(\sigma_2:X_2\leftrightarrow Y_2\) acts by \(-1\) identically.

Write \((x,r,z,u,y,v)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). On the affine chart \(y=1\), the order-\(18\) subgroup \(H_{18}=\langle g^2,h\rangle\le G_{36}\) (which has determinant \(1\) on \(\Omega\)) has invariants \(a=x\), \(p=ru\), \(Q=zv\), \(R=r^3\), \(q=(z/v)^3\), presenting the quotient \(X/H_{18}\) as the quartic
\[
R^4+\tfrac12 QR^3+dR^2+p^6=0,
\qquad
d=1+a^6+\tfrac12 a^3p+\tfrac13 a^2pQ+(q+q^{-1})Q^3.
\]
The [pair correspondence of §3C.2](03c-quadratic-nets.md#3c2-transfer-through-unordered-pairs) applies to this quartic over a rational base. Unordered root pairs \(\{R_1,R_2\}\) with product \(R_1R_2=p^3t\) satisfy \((R^2+u_1R+p^3t)(R^2+u_2R+p^3t^{-1})=0\); putting \(k=t+t^{-1}\) and \(J=k^2-4\) yields the plane cubic \(d-kp^3+Q^2/(4J)=0\) in \((p,Q)\) together with the two-sheeted cover \(w^2=J\) (\(w=t-t^{-1}\)) swapped by pair complementation \(\tau_{\mathrm{pair}}:t\mapsto t^{-1}\). Sending \(P\mapsto[3P-D_\infty]\) on the Jacobian of the cubic, twisting by \(J\) so that \(\tau_{\mathrm{pair}}\) induces fiber inversion \(\iota\), substituting \(q=i(s+1)/(s-1)\) and \(k=(\lambda s^2+2-\lambda)/s\), and rescaling \((X,Y)\) by \((s^2,s^3)\) cancels all poles and yields a \(\beta\)-even Weierstrass pencil \(\mathcal W_0\to\mathbb P^1_\lambda\) of exact coefficient bidegrees \((8,8)\) and \((12,12)\) on \(\mathbb P^1_a\times\mathbb P^1_s\). Every member \(W_\lambda\) is singular at \(a=0\), \(\lambda s^2+2-\lambda=0\), \(X=Y=0\) (where \(P_\lambda=\partial_a Q_\lambda=0\) and \((\lambda s^2+2-\lambda)^2\mid Q_\lambda\)), while generic slices of the discriminant are squarefree, so \(\mathcal W_0\) is reduced and irreducible with a dense smooth open.

On \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\), the map \(g\circ\sigma_2\) acts by \(-1\) and induces \(\beta\circ\iota\) on \(\mathcal W_0\), while \(\tau_{\mathrm{pair}}\) acts by \(-1\) modulo base support and induces \(\iota\); hence the target sector maps into \(H^4(\widetilde W_0,\mathbb Q)^{\beta=+1,\,\iota=-1}\). Combining the degree-\(18\) quotient, root-pair incidence (factor \(2\)), two sheets of \(w^2=J\) (factor \(2\)), and multiplication by three (factor \(9\)) yields a dominant generically finite fourfold correspondence \(\Gamma\subset X\times\widetilde W_0\) with \({}^t\Gamma\circ\Gamma=648\) on \(H^4(X,\mathbb Q)^{G_{36}}_{\mathrm{prim}}\) modulo \(N^1_{\text{a}}H^4(X,\mathbb Q)\). Applying the theorem above and pulling back along \(\Gamma\) proves
\[
H^4(X,\mathbb Q)^{G_{36}}\subseteq N^1_{\text{a}}H^4(X,\mathbb Q),
\]
supporting all \(94\) primitive invariant dimensions—and in particular every \(G_{36}\)-invariant \(Y\)-odd numerator at every pole order \(q\ge1\)—by [Chapter 1B](01-certificates.md#prescribed-support-and-pole-multiplicity). The cohomological argument gives no bound on the denominator. The algebraic argument applies directly to the singular pencil.
