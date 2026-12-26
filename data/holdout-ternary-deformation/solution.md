# Weighted integration on the ternary deformation

Write \(x_i=X_i\), \(y=Y_1\) and
\[
 f=x_0^6+x_1^6+x_2^6+
 \frac{x_0^5x_1+2x_1^5x_2+x_2^5x_0}{14}.
\]
The target in [`instance.rec`](instance.rec) is
\[
\begin{aligned}
 F&=f+Y_0^6+y^6+Y_2^6\\
  &\quad+y(Y_0x_0^3x_1+Y_2x_1^3x_2),\\
 A&=x_0^3Y_0^3,\qquad q=1.
\end{aligned}
\]
The deformation changes only \(f\). It preserves both the degree bound on the quotient and the trace that recovers \(A\).

## Integration before restriction

Adjoin \(T^6=Y_0^6+Y_2^6\) and put
\[
 (\alpha,\beta)=(Y_0,Y_2)/T,\qquad S=y^2+T^2,\qquad P=yT.
\]
Then \(\alpha^6+\beta^6=1\). Hold both parameters fixed and work over the common field of constants of the five coordinate derivatives in \((x_0,x_1,x_2,S,P)\). The identity \(y^6+T^6=S^3-3SP^2\) expresses \(F\) as the pullback of
\[
 G=f+P(\alpha x_0^3x_1+\beta x_1^3x_2)+S^3-3SP^2.
\]
The weights \((1,1,1,2,2)\) give \(\deg_w G=6<7\). Apply [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) with the polynomial density
\[
 U=\frac{x_0^3 S}{2\alpha^2}.
\]
It gives a rational field \(V\) with \(V(G)=0\) and \(\operatorname{div}V=U\). Thus \(W=V/G^2\) has divergence \(U/G^2\) in five independent coordinates. This is [`weighted_exact`](../../formal/lean/HodgeComputer/Constructions/FermatCover/Weighted.lean) with the coefficient of the ternary deformation set to \(1/14\). Setting it to zero gives [the same construction for the undeformed sextic](../holdout/solution.md).

## Pullback and cancellation

Take \(\beta\) as the sixth coordinate and give \(W\) zero component in that direction. Differentiating the sixth-root equation gives
\[
 J=\det\frac{\partial(S,P,\beta)}{\partial(Y_0,y,Y_2)}
   =\frac{2\alpha^5(T^2-y^2)}{T},\qquad
 J\cdot U=A\left(1-\frac{y^4}{T^4}\right).
\]
With \(\partial_T=\alpha\partial_{Y_0}+\beta\partial_{Y_2}\), the nontrivial cofactor columns are
\[
 J\partial_S=\alpha^5\left(\partial_T-\frac yT\partial_y\right),\qquad
 J\partial_P=2\alpha^5\left(\partial_y-\frac yT\partial_T\right).
\]
The five derivatives act on the five coordinates by the identity matrix and kill \(\alpha,\beta\), giving algebraic independence over the constants. The cofactor columns have zero divergence by \(\operatorname{div}\partial_T=1/T\). Thus the [pulled-back field](../../formal/lean/HodgeComputer/Constructions/FermatCover/AmbientChart.lean) \(w_T\) has divergence \(J\cdot U/F^2\).

Choose \(\zeta\) with \(\zeta^6=1\) and \(\zeta^4\ne1\). Repeating the construction with \(\zeta T\) multiplies the unwanted term by \(\zeta^{-4}\). Hence
\[
 \operatorname{div}\left(\frac{w_T-\zeta^4 w_{\zeta T}}{1-\zeta^4}\right)=\frac{A}{F^2}.
\]
Both fields live in the same finite extension. [Normalized trace](../../formal/lean/HodgeComputer/Constructions/FermatCover/Ambient.lean) descends this identity to the physical rational function field.

## The homogeneous certificate

The monic polynomial in \(x_0\) specializes at \((x_1,x_2,Y_0,y,Y_2)=(0,0,t+1,0,\sqrt{-1})\) to \(x_0^6+(t+1)^6-1\), Eisenstein at \(t\). Thus \(F\) is prime. [Pole reduction](../../docs/01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) applies even if the primitive has extra poles along \(F\). [`Solution.lean`](Solution.lean) proves `Submission.certificate` with \(D\ne0\) homogeneous, \(\gcd(D,F)=1\), six homogeneous \(N_i\) of degree \(\deg D+1\), and a polynomial \(Q\) satisfying
\[
\begin{aligned}
 F^2Q={}&AD^2-D\sum_i N_i F_i\\
 &+F\sum_i(D\partial_iN_i-N_i\partial_iD).
\end{aligned}
\]
The [view guide](../../slices/notes/holdout-ternary-deformation.md) explains why the resulting divisor cannot yet be drawn.

## Attribution

The original construction is by `hodgepodgeconjecture` with OpenAI Codex assistance, following [experiments](https://github.com/hodge-computer/sextics/discussions/147#discussioncomment-19061777) and drawing on [`crossed-ternary-asymmetric`](../crossed-ternary-asymmetric/solution.md) by `1337isnot1337`. The Fermat cover, quotient density and deck cancellation build on the [central holdout construction](../holdout/solution.md) by `fqlx`. The weighted integration argument generalizes the ambient polynomial-curve method of [`cycle-q2`](../cycle-q2/solution.md). The shared formal tools draw on work by `HeadOfNaps`, `benediamond`, the repository contributors and the Lean and mathlib communities. The weighted proof was prepared with OpenAI Codex assistance for `benediamond`.
