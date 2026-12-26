# Weighted integration on a Fermat cover

The target in [`instance.rec`](instance.rec) is
\[
\begin{aligned}
 F&=\sum_{i=0}^2(X_i^6+Y_i^6)
      +X_0^3 X_1Y_0Y_1+X_1^3 X_2Y_1Y_2,\\
 A&=X_0^3Y_0^3,\qquad q=1.
\end{aligned}
\]
The two couplings share \(Y_1\). A sixth-root cover makes this variable interchangeable with the new root. On the quotient the sum of the weights exceeds the degree by one.

## The exchange quotient

Adjoin \(T^6=Y_0^6+Y_2^6\), put \(y=Y_1\) and write \((\alpha,\beta)=(Y_0,Y_2)/T\). The parameters \(\alpha,\beta\) satisfy \(\alpha^6+\beta^6=1\) and are held constant on the quotient. Let \(k\) be the field of constants for the five derivations below. The couplings now involve \(y,T\) only through \(P=yT\). Setting \(S=y^2+T^2\) gives \(y^6+T^6=S^3-3SP^2\), so \(F\) is the pullback of
\[
 G=\sum_{i=0}^2X_i^6+P(\alpha X_0^3X_1+\beta X_1^3X_2)+S^3-3SP^2.
\]
In five independent coordinates \((X_0,X_1,X_2,S,P)\) give the variables weights \((1,1,1,2,2)\). Since \(\deg_w G=6<7\), [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) applies to the polynomial density
\[
 U=\frac{X_0^3S}{2\alpha^2}\in k[X_0,X_1,X_2,S,P].
\]
It gives a rational field \(V\) with \(V(G)=0\) and \(\operatorname{div}V=U\). In particular \(W=V/G^2\) has divergence \(U/G^2\). The lemma `weighted_exact` in [`Weighted.lean`](../../formal/lean/HodgeComputer/Constructions/FermatCover/Weighted.lean) gives this primitive at deformation parameter zero.

## Pullback and trace

Use \(\beta\) as the sixth coordinate, with zero component of \(W\) in that direction. Differentiating the equation of the cover gives
\[
\begin{aligned}
 J&=\det\frac{\partial(S,P,\beta)}{\partial(Y_0,y,Y_2)}
   =\frac{2\alpha^5(T^2-y^2)}{T},\\
 J\cdot U&=X_0^3\alpha^3\frac{T^4-y^4}{T}
      =A\left(1-\frac{y^4}{T^4}\right).
\end{aligned}
\]
Pulling back the contraction of \(W\) with the coordinate volume multiplies its divergence by \(J\). Explicitly, the first three components become \(J\cdot W_i\), and the last two active directions become
\[
\begin{aligned}
 J\partial_S&=\alpha^5\left(\partial_T-\frac yT\partial_y\right),\\
 J\partial_P&=2\alpha^5\left(\partial_y-\frac yT\partial_T\right),\\
 \partial_T&=\alpha\partial_{Y_0}+\beta\partial_{Y_2}.
\end{aligned}
\]
The five coordinate derivations \(\partial_{X_i},\partial_S,\partial_P\) kill \(\alpha,\beta\) and act on \((X_0,X_1,X_2,S,P)\) by the identity matrix. This gives algebraic independence over \(k\). [`AmbientChart.lean`](../../formal/lean/HodgeComputer/Constructions/FermatCover/AmbientChart.lean) checks the divergence identity with these cofactor columns, using \(\operatorname{div}\partial_T=1/T\).

Choose \(\zeta\) with \(\zeta^6=1\) and \(\zeta^4\ne 1\). Apply the pullback twice in the same extension, using \(T\) and \(\zeta T\). The fields \(w_T,w_{\zeta T}\) have divergences \((A/F^2)(1-y^4/T^4)\) and \((A/F^2)(1-\zeta^{-4}y^4/T^4)\). Thus
\[
 \operatorname{div}\left(\frac{w_T-\zeta^4w_{\zeta T}}{1-\zeta^4}\right)
   =\frac{A}{F^2}.
\]
Normalized trace commutes with the extended coordinate derivatives and fixes the right hand side. This gives a rational field downstairs with the same divergence.

## The certificate

The polynomial \(F\) is monic in \(X_0\). Substituting \((X_1,X_2,Y_0,y,Y_2)=(0,0,t+1,0,i)\), with \(i^2=-1\), gives \(X_0^6+(t+1)^6-1\), Eisenstein at \(t\). Thus \(F\) is prime.

[Poles along \(F\)](../../docs/01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) can be reduced to at most a simple pole by skew corrections preserving the divergence. If \(w\) is the resulting field, take a regular field \(u\) at \((F)\) with \(u(F)=1\), obtained by dividing a coordinate field by a nonzero partial of \(F\). For \(e=\operatorname{div}(Fw)\), the regular field \(b=F(eu-w)\) has
\[
 b(F)=A,\qquad \operatorname{div} b=F\operatorname{div}(eu).
\]
Clearing denominators and [extracting homogeneous components](../../docs/04-explicit-constructions.md#clearing-a-residue-primitive) yields a homogeneous \(D\ne0\) coprime to \(F\), six homogeneous \(N_j\) of degree \(\deg D+1\), and a polynomial \(Q\) with
\[
 N(F)=AD,\qquad D\operatorname{div}N-N(D)=FQ.
\]
Consequently \(AD^2-DN(F)+F(D\operatorname{div}N-N(D))=F^2Q\). The proof gives no bound on \(\deg D\).

[`Solution.lean`](Solution.lean) proves `Submission.certificate` by applying `deformed_certificate` in [`Weighted.lean`](../../formal/lean/HodgeComputer/Constructions/FermatCover/Weighted.lean) with zero deformation. [`Ambient.lean`](../../formal/lean/HodgeComputer/Constructions/FermatCover/Ambient.lean) takes the quotient primitive through pullback and trace, then uses `DoubleOctic.PoleReduction.certificate` in [`PoleReduction.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean).

## Scope of the two quotients

The formal target is the single numerator above. The [two polynomial quotients](../../docs/04-explicit-constructions.md#two-polynomial-quotients-in-even-degree) give certificates for every \(Y\)-odd homogeneous numerator of degree \(6q\) on this sextic for every positive \(q\). The [cyclic-six support theorem](../../docs/14-coefficient-families.md#a-cyclic-six-family-and-complementary-quotients) explains the consequence for invariant fourth cohomology.

### Target characters

For an odd sextic monomial \(A=M(X)Y_0^aY_1^bY_2^c\), put \(m=a+c+1\), \(e=b-m\) and \(C=M(X)Y_0^aY_2^cY_1^m\). The formula under [The two residual characters](#the-two-residual-characters) gives the pulled-back density \(A-C T^e\). The same two-root cancellation removes the correction when \(e\not\equiv0\pmod6\). Otherwise the physical residue is invariant under the diagonal automorphism with weights \((0,0,0,5,1,5)\) modulo six, since its character is
\[
5(a+1)+(b+1)+5(c+1)\equiv b-a-c-1=e\pmod6.
\]

There are 226 odd sextic monomials. The cover criterion serves 158, and the diagonal quotient serves the complementary 68. Put \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). The eighteen odd Jacobian generators \(Z_j\partial_iF\), with \(i,j\) in opposite parity blocks, each have a distinct monomial \(6Z_i^5Z_j\). Their mixed terms have all exponents at most four. Hence the 208 odd sextic monomials with exponents at most four form a basis of the primitive target space. The cover and diagonal quotient account for 149 and 59 basis elements respectively. The complementary basis elements split into 47 with \(e=0\) and twelve with \(e=-6\). These exact counts follow from this enumeration.

```python
from itertools import product

raw = {e for e in product(range(7), repeat=6)
       if sum(e) == 6 and sum(e[3:]) % 2 == 1}
basis = {e for e in raw if max(e) <= 4}

def cover(e):
    return (e[4]-e[3]-e[5]-1) % 6 != 0

assert len(raw) == 226 and len(basis) == 208
assert sum(map(cover, raw)) == 158
assert sum(map(cover, basis)) == 149
assert len(raw) - sum(map(cover, raw)) == 68
assert len(basis) - sum(map(cover, basis)) == 59
assert sum(e[4]-e[3]-e[5]-1 == 0 for e in raw) == 50
assert sum(e[4]-e[3]-e[5]-1 == 0 for e in basis) == 47
assert sum(e[4]-e[3]-e[5]-1 == -6 for e in basis) == 12
```

For \(e=0\) the complementary quotient of [`holdout-bundle`](../holdout-bundle/solution.md) uses \(p=y(Y_0,Y_2)\) and \(\lambda=y^3/D_+(Y_0,Y_2)\), where \(D_\pm=Y_0^3\pm iY_2^3\). Its Jacobian in the order \((y,Y_0,Y_2)\) is \(6\lambda y\), so dividing the numerator by the Jacobian leaves a polynomial in \(X,p\) over \(\mathbb C(\lambda)\).

For \(e=-6\) we have \(b=0\) and \(a+c=5\). The same substitution gives a denominator \(y^6=\lambda D_+(p)\) in the density. Every binary quintic lies in \((D_+,D_-)=(Y_0^3,Y_2^3)\). Split the quintic into the two corresponding multiples, and on the second use \(D_-\) in place of \(D_+\). Both densities are now polynomial. Thus the two quotients serve all \(149+47+12=208\) primitive directions.

### The two residual characters

The ten paired-sign directions singled out in the [motivation](why.md) admit a common calculation. Keep \(m,e,C\) as above. For the physical source \(A=M(X)\cdot Y_0^a\cdot Y_1^b\cdot Y_2^c\), set
\[
\begin{aligned}
L&=\frac{T^m\cdot y^b-T^b\cdot y^m}{T^2-y^2},\\
B&=\frac{M(X)\cdot\beta^c}{2\alpha^{5-a}}\cdot L.
\end{aligned}
\]
Since \(m-b\) is even, cancelling the difference of powers gives a symmetric polynomial in \(y,T\) invariant under simultaneous negation. Thus \(L\) is polynomial in \(S,P\). The cover Jacobian above gives \(J\cdot B=A-C\cdot T^e\). Weighted integration applies to every such \(B\).

| Character | Numerators | \(e\) | \(L\) |
| --- | --- | ---: | --- |
| \(\chi\) | \(X_0^3\cdot Y_0^3\), \(X_2^3\cdot Y_2^3\), \(X_1\cdot Y_0^4\cdot Y_1\), \(X_1^2\cdot X_2\cdot Y_0^2\cdot Y_2\) | \(-4\) | \({S\cdot P^b}\) |
| \(\chi\) | \(X_2\cdot Y_1^4\cdot Y_2\), \(X_1^3\cdot Y_1^3\) | \(2\) | \(-P^m\) |
| \(\bar\chi\) | \(X_0\cdot Y_0^3\cdot Y_1^2\), \(X_0\cdot X_1\cdot X_2\cdot Y_0\cdot Y_1\cdot Y_2\), \(X_0\cdot X_1^4\cdot Y_0\), \(X_0^4\cdot X_2\cdot Y_2\) | \(-2\) | \(P^b\) |

Here \(\chi\) is the character of the first residue under the diagonal group fixing \(F\). Indeed, add \((1,1,1,1,1,1)\) to the numerator exponents to account for the volume form, then reduce modulo six and modulo the span of the two coupling vectors
\[
(3,1,0,1,1,0),\qquad (0,3,1,0,1,1).
\]
These are precisely the relations since the diagonal entries are sixth roots and the couplings must be fixed. Write \(u,v\) for the two vectors and \(h=(4,1,1,4,1,1)\) for the first shifted weight. Then \(3h=3v\) modulo six and \(h\) is outside their span. The shifted weight of the all-six product is \(-h+3v\) modulo six. For each sign, enumerate \(\pm h+r\cdot u+s\cdot v\) with \(0\le r,s<6\), subtract the volume shift and take least nonnegative residues. Keeping the vectors of degree six with odd \(Y\)-degree and exponents at most four gives exactly the six and four entries displayed. In particular the ten classes are independent. The three exponents in the table are all nonzero modulo six, so a primitive sixth root suffices for all ten cancellations. For the second summand of the [bundle](../holdout-bundle/solution.md), \(b=m\) and \(L=0\), which explains the need for a different quotient there.

`fqlx` contributed the certificates for these ten targets. Building on [`fqlx`’s count](https://github.com/hodge-computer/sextics/discussions/44#discussioncomment-18985807), `fringewidth` [identified the two characters](https://github.com/hodge-computer/sextics/discussions/44#discussioncomment-18986310). `DiamondJM` [tabulated the nine companion sources and checked both identities](https://github.com/hodge-computer/sextics/discussions/44#discussioncomment-19046728). Both credited Claude Code assistance. The formal specializations and shared assembly were prepared with OpenAI Codex assistance for `benediamond`.

### A restriction on monomial substitutions

For \(X_0\cdot X_1^4\cdot Y_0\), `1337isnot1337` reported an exact exclusion of homogeneous denominators of degree at most five and a separate obstruction to monomial substitutions, with OpenAI Codex assistance. Neither exclusion is needed for the certificate. The character calculation above extends the second obstruction to all ten numerators.

Write \(Z=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\) and let \(n\) be the volume-shifted weight of a numerator in the table. Consider a generically finite change of variables in which the \(Z_j\) are monomials in active variables \(t_i\) up to factors depending on passive parameters. Allow fractional powers on a cover. Write the transformed \(F\) as \(M\cdot G\) with \(M\) a common monomial factor, possibly \(1\). Suppose that the eight terms of \(G\) are ordinary monomials of common degree \(\delta\) for positive weights \(w_i\), and that the transformed numerator, including the full Jacobian and divided by \(M^2\), is polynomial in the \(t_i\).

Let \(r_i\) be the row of exponents of \(t_i\) in the six terms \(Z_j^6/M\). Integrality of the two mixed terms gives \(u\cdot r_i\equiv v\cdot r_i\equiv0\pmod6\). Writing the volume form in logarithmic differentials gives exponent \(n\cdot r_i/6-1\) in \(t_i\) for the resulting numerator. Indeed the logarithmic Jacobian depends only on the passive parameters, and the contribution from \(M\) cancels since \(\sum_j n_j=12\). Hence \(n\cdot r_i\) is a positive multiple of six. Since \(n\) is congruent to \(\pm(2,2,2,2,2,2)\) modulo six and the span of \(u,v\), the row sum \(|r_i|\) is a positive multiple of three.

A row \((x,a,c,y,b,d)\) of sum three is impossible. The first congruence forces \(a+y+b=0\) or \(3\). In the latter case \(x=0\), contradicting \(3x+a+y+b\equiv0\pmod6\). In the former, the second congruence forces \(c+d=0\), leaving \(x=3\), again impossible. Summing the six weighted degrees therefore gives
\[
6\delta=\sum_i w_i\cdot |r_i|\ \ge\ 6\sum_i w_i.
\]
Thus the strict Fano inequality \(\delta<\sum_i w_i\) cannot hold in this construction. The exchange quotient attains \(6<1+1+1+2+2\). Its coordinate \(S=y^2+T^2\) combines two monomials, and the individual sixth powers of \(y,T\) do not descend. See also [`1337isnot1337`’s related calculation for `mixed-polar`](https://github.com/hodge-computer/sextics/discussions/58#discussioncomment-19051338).

## Attribution

`fqlx` contributed the Fermat cover, exchange quotient, density, deck cancellation and original moving-conic certificate with OpenAI ChatGPT assistance. Earlier work by `fringewidth`, `rbajaj5` and `fqlx` in [the discussion](https://github.com/hodge-computer/sextics/discussions/44) clarified the residual symmetry sector and bounded-support obstructions. The cover draws on [hidden reflections](https://github.com/hodge-computer/sextics/discussions/54#discussioncomment-18986773) identified by `fringewidth` with Claude Opus 5.5 assistance and on [`one-reflection`](../one-reflection/solution.md) by `fqlx` with OpenAI ChatGPT assistance.

Benjamin E. Diamond (`benediamond`) and the repository contributors supplied the benchmark, the [certificate formalism](../../docs/01-support-and-certificates.md) and shared constructions. The geometric interpretation builds on Griffiths’s residue theory and [Diamond’s certificate correspondence](https://arxiv.org/html/2603.29157#S2). The fraction derivations in [`FiniteDifferentials.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/FiniteDifferentials.lean) adapt the work of `HeadOfNaps` in [`quadric-contact-broken`](../quadric-contact-broken/solution.md) with the collaborators and assistance credited there.

The ternary deformation is due to `hodgepodgeconjecture` with OpenAI Codex assistance. The variable-level argument uses the polynomial integration and trace developed for [`cycle-q2`](../cycle-q2/solution.md). OpenAI Codex assisted `benediamond` with the shared construction, the weighted proof and the exposition. The formalization uses the work of the Lean and mathlib contributors.
