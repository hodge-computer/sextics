# Three slopes and a weighted Taylor path

The [three-deck theorem](../../docs/11-weighted-threefolds.md#1113-a-degree-twelve-pencil-for-three-cubic-decks) gives a certificate for every odd numerator on this sextic. For the [prescribed numerator](instance.rec) we construct a primitive directly. Keeping \(q\cdot r/p^2\) and one of three slopes fixed leaves a sextic in weights \((1,1,2,3)\). We also fix the second weight-one coordinate and solve six Taylor equations in the remaining three variables.

## A cubic of slopes

Use \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). Here \(q\) denotes a coordinate and [the prescribed pole index](instance.rec) is one. Write
\[
 C=5/7,\quad U=q^3,\quad V=r^3,\quad z=a^2,\quad t=p^3,\quad h=q\cdot r/p^2.
\]
We want to integrate \(A/F^2=x^3\cdot a^3/F^2\) in the ambient function field. The terms involving \(U,V\) in \(F\) are
\[
 U^2+V^2+C\cdot a\cdot(y^2\cdot U+x^2\cdot V),\qquad U\cdot V=h^3\cdot t^2.
\]
To trade the two squares for a multiple of the product, factor a quadratic with the same linear terms. Put \(b=1-d^2\) and take a root of
\[
 P(d)=b\cdot(U+d\cdot V)+C\cdot a\cdot d\cdot(x^2-d\cdot y^2)=0.
\]
Then
\[
 \left(U+d\cdot V+\frac{C\cdot a\cdot d\cdot(x^2-d\cdot y^2)}{b}\right)\cdot\left(U+d^{-1}\cdot V+\frac{C\cdot a\cdot(y^2-d\cdot x^2)}{b}\right)=0.
\]
Expanding gives \(F=H_d(x,y,z,t)\), where
\[
\begin{aligned}
 H_d&=x^6+y^6+z^3+\lambda\cdot t^2\\
    &\quad+C\cdot(x\cdot y^3\cdot z+x\cdot y\cdot z^2+x\cdot z\cdot t)\\
    &\quad+\big(B\cdot(x^4+y^4)+E\cdot x^2\cdot y^2\big)\cdot z,\\
 \lambda&=1-(d+d^{-1})\cdot h^3,\\
 B&=\frac{C^2\cdot d^2}{b^2},\qquad E=-\frac{C^2\cdot d\cdot(1+d^2)}{b^2}.
\end{aligned}
\]
This identity holds **before** imposing \(F=0\). See [`Resolvent.lean`](Resolvent.lean).

Work over a splitting field, extending the coordinate derivations uniquely. The first five coordinates \(x,y,z,t,h\) are independent. They are killed by \(Z=q\cdot\partial_q-r\cdot\partial_r\). A root with \(Z(d)=0\) contributes zero in the transport below and can be skipped. In fact differentiating \(P(d)=0\) in that case gives \(b\cdot(U-d\cdot V)=0\), and none of \(1,-1,U/V\) is a root at the generic point. Adjoining \(d\) to the five coordinates therefore gives six independent coordinates. [`JetCoordinates.lean`](JetCoordinates.lean) and [`Resolvent.lean`](Resolvent.lean) use the dual derivations to prove independence.

## Relation to the family theorem

In the [weighted pencil](../../docs/11-weighted-threefolds.md#integration-using-the-three-slopes), write the five coordinates with primes to distinguish them from our deck cubes. Here
\[
 (X',Y',Z',U',V')=(q\cdot x,q\cdot y,q\cdot a,q^3,p^3),
 \qquad H=q^6\cdot F,\qquad (X')^3\cdot(Z')^3=q^6\cdot A.
\]
The weighted slope is \(h^3\cdot d\). Indeed, substituting \(\alpha=1,\ \gamma=h^6,\ L=C\cdot(Y')^2,\ M=C\cdot h^3\cdot(X')^2\) in the book's cubic gives \(p_{\mathrm{book}}(h^3\cdot d)=h^6\cdot q^3\cdot P(d)\). The logarithmic sum in those coordinates is four because it acts on the ratio of two squares. Below it is six because \(U,V\) are cubes.

The family proof moves both weight-one coordinates. At fixed \(h,d\), [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) would give a field \(T\) with \(T(H_d)=0\) and \(\operatorname{div}T=x^3\cdot z\), since \(6<1+1+2+3\). This gives a primitive \(T/H_d^2\). The Taylor construction formalized here instead gives a primitive \(\alpha/H_d\) with \(\operatorname{div}\alpha=0\), using only \(x,z,t\).

## Six equations in six jets

Fix \(y,h,d\). Apply the [weighted Taylor construction](../../docs/04-explicit-constructions.md#weighted-taylor-directions) to \(H_d\) with source \(x^3\cdot z\). Require
\[
 H_d(x(\tau),y,z(\tau),t(\tau))+\tau\cdot x(\tau)^3\cdot z(\tau)=H_d(x,y,z,t)
\]
for the path
\[
\begin{aligned}
 x(\tau)&=x+u\cdot\tau,\\
 z(\tau)&=z+v\cdot\tau+w\cdot\tau^2,\\
 t(\tau)&=t+\rho\cdot\tau+\sigma\cdot\tau^2+\ell\cdot\tau^3.
\end{aligned}
\]
Setting the coefficients of \(\tau,\ldots,\tau^6\) to zero gives a square system. At
\[
\begin{aligned}
 (x,y,z,t,h,d)&=(0,0,2,3,0,2),\\
 (u,v,w,\rho,\sigma,\ell)&=(1,2,2,1,1,2)
\end{aligned}
\]
modulo five, the polynomial on the left is constant and the jet Jacobian has determinant \(4\). This test takes place in the independent coordinates. Over their integral polynomial ring with \(7d\cdot(1-d^2)\) inverted, the locus with invertible Jacobian is étale. Its image contains the indicated point and hence the generic point. [`JetLift.lean`](JetLift.lean) takes a finite separable field factor there using [`GenericIncidence.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/GenericIncidence.lean).

On this branch put \(\alpha=(u,v,\rho)\). The first equation says \(\alpha(H_d)=-x^3\cdot z\). For the divergence, let \(J\) be the jet Jacobian and \(N\) the shift dropping the first row and appending a zero. In each block of columns of \(J\), shifting the first column gives the derivative of the equations in the corresponding initial coordinate, holding the jets fixed. Shifting a later column gives the preceding column. These are coefficient identities for the three partial derivatives of the path polynomial, of degrees at most \(5,4,3\) respectively.

Implicit differentiation now identifies the first, second and fourth diagonal entries of \(-J^{-1}\cdot N\cdot J\) with \(\partial_x u,\partial_z v,\partial_t\rho\). The three remaining diagonal entries vanish by the later-column identity. The trace is zero. Thus
\[
 \operatorname{div}\alpha=0,\qquad
 \operatorname{div}(\alpha/H_d)=x^3\cdot z/H_d^2.
\]
[`DelPezzo.lean`](DelPezzo.lean) proves the coefficient identities, [`JetField.lean`](JetField.lean) the trace calculation and [`JetDescent.lean`](JetDescent.lean) the divergence after division and normalized field trace. This gives a primitive \(w_d\) over the splitting field, since trace commutes with the derivations.

## Adding the three contributions

Use the three derivations
\[
\begin{aligned}
 B_x&=\partial_x,\qquad B_z=\frac{1}{2a}\cdot\partial_a,\\
 B_t&=\frac{p\cdot\partial_p+q\cdot\partial_q+r\cdot\partial_r}{3p^3}.
\end{aligned}
\]
They differentiate \(x,z,t\) at fixed \(y,h\), commute with \(Z\), and the four fields \(a\cdot B_i,a\cdot Z\) have zero divergence. To keep \(d\) fixed as well, use \(L_i=B_i-(B_i(d)/Z(d))\cdot Z\). For each component \(f\) the product rule gives
\[
\begin{aligned}
 &\operatorname{div}\left(
 a\cdot\frac{Z(d)}d\cdot f\cdot B_i-a\cdot\frac{B_i(d)}d\cdot f\cdot Z
 \right)\\
 &\qquad=a\cdot\frac{Z(d)}d\cdot L_i(f).
\end{aligned}
\]
The mixed derivatives of \(d\) cancel. Taking \(f=(w_d)_i\) and adding over \(i=x,z,t\) gives a field of divergence
\[
 \frac{Z(d)}d\cdot\frac{x^3\cdot a^3}{F^2}.
\]
By Vieta's formula
\[
 \prod_d d=U/V,\qquad \sum_d\frac{Z(d)}d=\frac{Z(U/V)}{U/V}=6.
\]
Add the three fields, divide by six and take normalized trace to the original field. This gives \(W\) with \(\operatorname{div}W=A/F^2\). See [`LogFrame.lean`](LogFrame.lean), [`Resolvent.lean`](Resolvent.lean) and [`Solution.lean`](Solution.lean).

## A legal clearing

[`DeckSextic.lean`](DeckSextic.lean) proves that \(F\) is prime, using the specialization \(x^6+(T+1)^6-1\) and Eisenstein at \(T\). The formal conclusion uses [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean). Starting with the least \(m\ge0\) for which \(F^{m+1}\cdot W\) is regular at \((F)\), it reduces the bound to zero by divergence-free corrections. For the resulting field \(W'\), set \(e=\operatorname{div}(F\cdot W')\) and choose a regular \(U_0\) with \(U_0(F)=1\). Then \(L=F\cdot e\cdot U_0-F\cdot W'\) satisfies
\[
 L(F)=A,\qquad \operatorname{div}L=F\cdot\operatorname{div}(e\cdot U_0).
\]
[`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) clears denominators away from \(F\) and extracts homogeneous data for `Submission.certificate`.

## Credits

The original three-deck solution, the pencil parameter and the primality proof are due to `kejace`. The [instance and sector analysis](why.md) are due to `benediamond` and the project contributors. The weighted Taylor calculation adapts the proof by `benediamond` for [`cyclic-triple-fano`](../cyclic-triple-fano/solution.md). The arithmetic lifting and descent use work of `fqlx` on [`reflection-coupled-fano`](../reflection-coupled-fano/solution.md), the [central holdout](../holdout/solution.md) and [`klein-conjugate-invariant`](../klein-conjugate-invariant/solution.md), including the shared [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) and [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) libraries. Jason Long (`HeadOfNaps`) contributed fraction derivations. OpenAI Codex assisted with the construction, Lean implementation and exposition.
