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

Adjoin \(T^6=Y_0^6+Y_2^6\), put \((\alpha,\beta)=(Y_0,Y_2)/T\) and work over the function field of \(\alpha^6+\beta^6=1\). In the five independent coordinates \((x_0,x_1,x_2,S,P)\), where \(S=y^2+T^2\) and \(P=yT\), set
\[
\begin{aligned}
 G&=f+P(\alpha x_0^3x_1+\beta x_1^3x_2)\\
  &\quad+S^3-3SP^2,\\
 U&=\frac{x_0^3 S}{2\alpha^2}.
\end{aligned}
\]
Here \(U\) is polynomial over the coefficient field. The weights \((1,1,1,2,2)\) give \(\deg_w G=6<7\). By [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) there is a rational field \(V\) with \(V(G)=0\) and \(\operatorname{div}V=U\). Thus \(V/G^2\) integrates \(U/G^2\). Wedging the relative primitive with \(d\beta\) kills all derivatives along the coefficient curve.

The substitution pulls \(G\) back to \(F\). In the physical order \((Y_0,y,Y_2)\), differentiation of \(T^6=Y_0^6+Y_2^6\) gives
\[
\begin{aligned}
 J&=\det\frac{\partial(S,P,\beta)}{\partial(Y_0,y,Y_2)}
   =\frac{2\alpha^5(T^2-y^2)}{T},\\
 JU&=A\left(1-\frac{y^4}{T^4}\right).
\end{aligned}
\]
In particular the Jacobian is nonzero, justifying the coordinate substitution. Pull back the primitive and take normalized trace to the physical rational function field. The automorphism \(T\mapsto\zeta T\) for a primitive sixth root \(\zeta\) fixes the physical coordinates and multiplies \(T^{-4}\) by \(\zeta^{-4}\ne1\). Trace therefore gives a primitive of \(A\,d^6Z/F^2\).

The monic polynomial in \(x_0\) specializes at \((x_1,x_2,Y_0,y,Y_2)=(0,0,t+1,0,\eta)\), \(\eta^6=-1\), to \(x_0^6+(t+1)^6-1\), Eisenstein at \(t\). Thus \(F\) is prime. [Pole reduction](../../docs/01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) gives the required homogeneous certificate even if the primitive has extra poles along \(F\). The same integration and trace work for arbitrary ternary sextics \(f\) and at every pole order. Combining this construction with the complementary quotient of [`holdout-bundle`](../holdout-bundle/solution.md) by `fqlx` gives the [argument for all odd numerators](../../docs/04-explicit-constructions.md#two-polynomial-quotients-in-even-degree).

## The formal certificate

The formal proof integrates on \(G=0\) itself. It uses a moving conic to obtain a polynomial normal along the zero level. The variable-level proof allows poles there and removes them later by pole reduction.

At \((\alpha,\beta)=(1,0)\) over \(\mathbb F_5\) take
\[
\begin{aligned}
 x_0&=1+2t^2,\qquad x_1=t,\\
 x_2&=4+2t+2t^2,\\
 S&=4+t+t^2+3t^3+3t^4,\\
 P&=4+t+4t^2+4t^3+3t^4.
\end{aligned}
\]
The thirteen coefficients of \(14G\) vanish by [`ConicSeed.lean`](ConicSeed.lean). Vary all coefficients of \(x_0\) and the positive-degree coefficients of \(x_2,S,P\). [`DeformedConic.lean`](DeformedConic.lean) verifies an inverse for this Jacobian. Localizing at its determinant gives an étale algebra. Nontriviality at the seed and flatness give a complex solution of the same system in [`ComplexConic.lean`](ComplexConic.lean). Specializing the generic coefficient equations and their partial derivatives gives those very equations and derivatives. A second application of flatness in [`GenericConic.lean`](GenericConic.lean) gives a solution over a finite extension of the Fermat function field with three independent endpoint parameters \(x_2(0),S(0),P(0)\).

Applying the inverse Jacobian to the constant polynomial one and scaling by fourteen gives a polynomial normal for \(G\). Its only nonzero entry at zero is the first. Together with \(x_1=t\) and the three free endpoint values this gives a nonzero volume determinant. [`ConicTarget.lean`](ConicTarget.lean) and [`ConicDimension.lean`](ConicDimension.lean) establish the finite function-field extension. Polynomial integration and trace in [`ConicResidue.lean`](ConicResidue.lean) solve the residue equation. The cover Jacobian transports this solution by Piola pullback. Since \(J\) and the trace correction are independent of \(x_0\), the source identity also holds after normal differentiation, as checked in [`DeformedSourceBinding.lean`](DeformedSourceBinding.lean). [`DeformedDeck.lean`](DeformedDeck.lean) kills the correction by trace.

Finally [`DeformedCertificateClosure.lean`](DeformedCertificateClosure.lean) clears denominators nonzero modulo the prime \(F\) and extracts homogeneous components. [`Solution.lean`](Solution.lean) proves `Submission.certificate` with \(D\ne0\) homogeneous, \(\gcd(D,F)=1\), six homogeneous \(N_i\) of degree \(\deg D+1\), and a polynomial \(Q\) satisfying
\[
\begin{aligned}
 F^2Q={}&AD^2-D\sum_i N_i F_i\\
 &+F\sum_i(D\partial_iN_i-N_i\partial_iD).
\end{aligned}
\]
The [view guide](../../slices/notes/holdout-ternary-deformation.md) describes the factors introduced by clearing. The proof gives no denominator bound or expanded witness.

## Attribution

The accepted construction is by `hodgepodgeconjecture` with OpenAI Codex assistance, following earlier [experiments](https://github.com/hodge-computer/sextics/discussions/147#discussioncomment-19061777). Its moving conic, Fermat cover, Piola transport and trace build on [the central holdout proof](../holdout/solution.md) by `fqlx`. The arithmetic incidence method also draws on [`crossed-ternary-asymmetric`](../crossed-ternary-asymmetric/solution.md) by `1337isnot1337` with the assistance credited there. Benjamin E. Diamond (`benediamond`) and the repository contributors supplied the benchmark, certificate formalism and shared [`FermatCover`](../../formal/lean/HodgeComputer/Constructions/FermatCover/README.md) and [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) libraries. The fraction derivations also credit `HeadOfNaps` and [`quadric-contact-broken`](../quadric-contact-broken/solution.md). The formal proof uses the work of the Lean and mathlib contributors. The variable-level argument and Lean simplifications were prepared with OpenAI Codex assistance.
