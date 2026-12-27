# Three slopes and a weighted Taylor path

Keep the ratio \(qr/p^2\) from the [three-deck pencil](../../docs/11-weighted-threefolds.md#1113-a-degree-twelve-pencil-for-three-cubic-decks). One more parameter turns the problem into integration in three moving variables of weights \(1,2,3\). There are three choices for this parameter. The product of the three is \(q^3/r^3\), which makes their logarithmic Jacobians add to a constant.

## A cubic of slopes

Use \((x,y,p,a,q,r)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\). Here \(q\) denotes a coordinate and [the prescribed pole index](instance.rec) is one. Write
\[
 C=5/7,\quad U=q^3,\quad V=r^3,\quad z=a^2,\quad t=p^3,\quad h=qr/p^2.
\]
We want to integrate \(A/F^2=x^3 a^3/F^2\) in the ambient function field. The terms involving \(U,V\) in \(F\) are
\[
 U^2+V^2+Ca(y^2U+x^2V),\qquad UV=h^3t^2 .
\]
To trade the two squares for a multiple of the product, factor a quadratic with the same linear terms. Put \(b=1-d^2\) and take a root of
\[
 P(d)=b(U+dV)+Cad(x^2-dy^2)=0.
\]
Then
\[
 \left(U+dV+\frac{Cad(x^2-dy^2)}b\right)
 \left(U+d^{-1}V+\frac{Ca(y^2-dx^2)}b\right)=0 .
\]
Expanding gives \(F=H_d(x,y,z,t)\), where
\[
\begin{aligned}
 H_d={}&x^6+y^6+z^3+C(xy^3z+xyz^2+xzt)+\lambda t^2\\
       &+\big(B(x^4+y^4)+E x^2y^2\big)z,\\
 \lambda={}&1-(d+d^{-1})h^3,\qquad
 B=\frac{C^2d^2}{b^2},\qquad E=-\frac{C^2d(1+d^2)}{b^2}.
\end{aligned}
\]
This identity holds **before** imposing \(F=0\). See [`Resolvent.lean`](Resolvent.lean).

Work over a splitting field, extending the coordinate derivations uniquely. The first five coordinates \(x,y,z,t,h\) are independent. They are killed by
\(Z=q\partial_q-r\partial_r\). A root with \(Z(d)=0\) contributes zero in the transport below and can be skipped. In fact differentiating \(P(d)=0\) in that case gives \(b(U-dV)=0\), and none of \(1,-1,U/V\) is a root at the generic point. Adjoining \(d\) to the five coordinates therefore gives six independent coordinates. [`JetCoordinates.lean`](JetCoordinates.lean) and [`Resolvent.lean`](Resolvent.lean) use the dual derivations to prove independence.

## Six equations in six jets

Fix \(y,h,d\). Apply the [weighted Taylor construction](../../docs/04-explicit-constructions.md#weighted-taylor-directions) to \(H_d\) with source \(x^3z\). Require
\[
 H_d(x(\tau),y,z(\tau),t(\tau))+\tau\cdot x(\tau)^3z(\tau)=H_d(x,y,z,t)
\]
for the path
\[
 x(\tau)=x+u\tau,\quad z(\tau)=z+v\tau+w\tau^2,\quad
 t(\tau)=t+\rho\tau+\sigma\tau^2+\ell\tau^3.
\]
The six positive coefficients give a square system. At
\[
 (x,y,z,t,h,d)=(0,0,2,3,0,2),\qquad
 (u,v,w,\rho,\sigma,\ell)=(1,2,2,1,1,2)
\]
modulo five, the polynomial on the left is constant and the jet Jacobian has determinant \(4\). This test takes place in the independent coordinates. Over their integral polynomial ring with \(7d(1-d^2)\) inverted, the locus with invertible Jacobian is étale. Its image contains the indicated point and hence the generic point. [`JetLift.lean`](JetLift.lean) takes a finite separable field factor there using [`GenericIncidence.lean`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/GenericIncidence.lean).

On this branch put \(\alpha=(u,v,\rho)\). The first equation says \(\alpha(H_d)=-x^3z\). For the divergence, let \(J\) be the jet Jacobian and \(N\) the shift dropping the first row and appending a zero. In each block of columns of \(J\), shifting the first column gives the derivative of the equations in the corresponding initial coordinate, holding the jets fixed. Shifting a later column gives the preceding column. These are coefficient identities for the three partial derivatives of the path polynomial, of degrees at most \(5,4,3\) respectively.

Implicit differentiation now identifies the first, second and fourth diagonal entries of \(-J^{-1}NJ\) with \(\partial_x u,\partial_z v,\partial_t\rho\). The three remaining diagonal entries vanish by the later-column identity. The trace is zero. Thus
\[
 \operatorname{div}\alpha=0,\qquad
 \operatorname{div}(\alpha/H_d)=x^3z/H_d^2.
\]
[`DelPezzo.lean`](DelPezzo.lean) proves the coefficient identities, [`JetField.lean`](JetField.lean) the trace calculation and [`JetDescent.lean`](JetDescent.lean) the divergence after division and normalized field trace. This gives a primitive \(w_d\) over the splitting field, since trace commutes with the derivations.

## Adding the three contributions

Use the three derivations
\[
 B_x=\partial_x,\qquad B_z=\frac{1}{2a}\partial_a,\qquad
 B_t=\frac{p\partial_p+q\partial_q+r\partial_r}{3p^3}.
\]
They differentiate \(x,z,t\) at fixed \(y,h\), commute with \(Z\), and the four fields \(a B_i,a Z\) have zero divergence. To keep \(d\) fixed as well, use \(L_i=B_i-(B_i(d)/Z(d))Z\). For each component \(f\) the product rule gives
\[
 \operatorname{div}\left(
 a\frac{Z(d)}d\cdot f B_i-a\frac{B_i(d)}d\cdot f Z
 \right)=a\frac{Z(d)}d\cdot L_i(f).
\]
The mixed derivatives of \(d\) cancel. Taking \(f=(w_d)_i\) and adding over \(i=x,z,t\) gives a field of divergence
\[
 \frac{Z(d)}d\cdot\frac{x^3a^3}{F^2}.
\]
By Vieta's formula
\[
 \prod_d d=U/V,\qquad \sum_d\frac{Z(d)}d=\frac{Z(U/V)}{U/V}=6.
\]
Add the three fields, divide by six and take normalized trace to the original field. This gives \(W\) with \(\operatorname{div}W=A/F^2\). See [`LogFrame.lean`](LogFrame.lean), [`Resolvent.lean`](Resolvent.lean) and [`Solution.lean`](Solution.lean).

## A legal clearing

[`DeckSextic.lean`](DeckSextic.lean) proves that \(F\) is prime, using the specialization \(x^6+(T+1)^6-1\) and Eisenstein at \(T\). The formal conclusion uses [pole reduction](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean). Starting with a bound \(m\ge0\) for which \(F^{m+1}W\) is regular at \((F)\), it reduces the bound to zero by divergence-free corrections. For the resulting field \(W'\), set \(e=\operatorname{div}(FW')\) and choose a regular \(U_0\) with \(U_0(F)=1\). Then \(L=FeU_0-FW'\) satisfies
\[
 L(F)=A,\qquad \operatorname{div}L=F\cdot\operatorname{div}(eU_0).
\]
[`Legal.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/Legal.lean) clears denominators away from \(F\) and extracts homogeneous data for `Submission.certificate`.

For the [displayed divisor](../../slices/notes/triple-deck-k3.md) one can make these choices explicit. The transport identity applied directly to the first velocities gives \(\operatorname{div}(FW)=0\). A product of weighted resultants over the three slopes clears \(FW\) together with the chart factors, for **any** of the simple branches used above. The visualization note proves that this homogeneous denominator \(D\) has degree \(5814\) and is nonzero somewhere on \(F=0\). Thus we may start at \(m=0\), take \(e=0\) and clear \(-FW\) by \(D\). The resulting \(N=-DFW\) satisfies \(N(F)=AD\) and \(D\cdot\operatorname{div}N-N(D)=0\). The formal proof leaves the choice of clearing existential.

## Credits

The original three-deck solution, the pencil parameter and the primality proof are due to `kejace`. The [instance and sector analysis](why.md) are due to `benediamond` and the project contributors. The weighted Taylor calculation adapts the proof by `benediamond` for [`cyclic-triple-fano`](../cyclic-triple-fano/solution.md). The arithmetic lifting and descent use work of `fqlx` on [`reflection-coupled-fano`](../reflection-coupled-fano/solution.md), the [central holdout](../holdout/solution.md) and [`klein-conjugate-invariant`](../klein-conjugate-invariant/solution.md), including the shared [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) and [`DoubleOctic`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/README.md) libraries. Jason Long (`HeadOfNaps`) contributed fraction derivations. OpenAI Codex assisted with the construction, Lean implementation, visualization and exposition.
