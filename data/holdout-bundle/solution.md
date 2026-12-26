# Weighted integration on complementary quotients

Write \(y=Y_1\). The target in [`instance.rec`](instance.rec) at \(q=1\) is
\[
\begin{aligned}
 F&=\sum_{j=0}^2(X_j^6+Y_j^6)+X_0^3X_1Y_0y+X_1^3X_2yY_2,\\
 A&=A_0+A_*,\qquad A_0=X_0^3Y_0^3,\quad A_*=X_0^3Y_0y^2.
\end{aligned}
\]
Both summands use [weighted integration](../../docs/04-explicit-constructions.md#412-integration-on-variable-levels) in five coordinates of weights \((1,1,1,2,2)\). The different characters of the summands under the [cyclic symmetry](why.md) determine which quotient to use.

## The exchange quotient

For \(A_0\) use the [central holdout proof](../holdout/solution.md). Adjoin \(T^6=Y_0^6+Y_2^6\) and set \((\alpha,\beta)=(Y_0,Y_2)/T\). The two weight-two coordinates are \(S=y^2+T^2\) and \(P=yT\). The quotient density \(X_0^3S/(2\alpha^2)\) pulls back with the Jacobian to \(A_0(1-y^4/T^4)\). Combining two choices of the sixth root cancels the correction before taking normalized trace. This gives the first certificate by `deformed_certificate` in [`Weighted.lean`](../../formal/lean/HodgeComputer/Constructions/FermatCover/Weighted.lean) at parameter zero.

For \(A_*\) the corresponding difference of powers is \(T^2 y^2-y^2 T^2=0\). The complementary quotient handles precisely this invariant character.

## The cyclic quotient

Fix \(i^2=-1\) and take
\[
 p=Y_0y,\qquad v=yY_2,\qquad
 \lambda=\frac{y^3}{Y_0^3+iY_2^3}.
\]
These coordinates are invariant under \((Y_0,y,Y_2)\mapsto(\zeta^{-1}Y_0,\zeta y,\zeta^{-1}Y_2)\) for \(\zeta^6=1\). In the physical coordinate order,
\[
 J=\det\frac{\partial(p,v,\lambda)}{\partial(Y_0,y,Y_2)}
   =-6\lambda y\ne0.
\]
The denominator of \(\lambda\) is nonzero in the rational function field, as its \(Y_0\)-derivative is \(3Y_0^2\). The coordinate derivations dual to \((X_0,X_1,X_2,p,v,\lambda)\) therefore exist. Over the common constants of the first five derivations, which include \(i,\lambda\), the first five coordinates are algebraically independent.

Now
\[
\begin{aligned}
 \lambda(p^3+iv^3)&=y^6,\\
 \lambda^{-1}(p^3-iv^3)&=Y_0^6+Y_2^6.
\end{aligned}
\]
Thus the following weighted sextic pulls back to \(F\).
\[
\begin{aligned}
 G={}&X_0^6+X_1^6+X_2^6+X_0^3X_1p+X_1^3X_2v\\
     &+(\lambda+\lambda^{-1})p^3+i(\lambda-\lambda^{-1})v^3.
\end{aligned}
\]
The required density is polynomial over the coefficient field, since
\[
 U=-\frac{X_0^3p}{6\lambda},
 \qquad J\cdot U=X_0^3Y_0y^2=A_*.
\]
As \(6<1+1+1+2+2\), [`WeightedIntegration.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/WeightedIntegration.lean) gives a rational field \(V\) with \(V(G)=0\) and \(\operatorname{div}V=U\). Dividing by \(G^2\) gives a field of divergence \(U/G^2\). Extend by zero in the \(\lambda\) direction. Pulling the contraction with the coordinate volume back to the original variables multiplies the divergence by \(J\), giving \(A_*/F^2\).

In [`Solution.lean`](Solution.lean), `jacobian` computes the sign and factor above. The proof of `integral` uses `exact_quotient` for the weighted equation, then `substitute` and `reframe` from [`AmbientPullback.lean`](../../formal/lean/HodgeComputer/Constructions/PolynomialCurves/AmbientPullback.lean) for the change of coordinates.

## Adding the certificates

Primality of \(F\) follows from the [Eisenstein specialization](../holdout/solution.md) for the first summand. Thus [pole reduction](../../docs/01-support-and-certificates.md#from-a-rational-divergence-to-a-certificate) applies to both fields even if they have extra poles along \(F\). The theorem `second` applies [`PoleReduction.lean`](../../formal/lean/HodgeComputer/Constructions/DoubleOctic/PoleReduction.lean) to the cyclic quotient's primitive.

For the resulting certificate data \((D_0,N^{(0)},Q_0)\) and \((D_*,N^{(*)},Q_*)\), set
\[
\begin{aligned}
 D&=D_0D_*,\\
 N_j&=D_*N_j^{(0)}+D_0N_j^{(*)},\\
 Q&=D_*^2Q_0+D_0^2Q_*.
\end{aligned}
\]
The homogeneous denominator \(D\) is nonzero and coprime to \(F\), and each of the six numerators has degree \(\deg D+1\). The product rule cancels the cross terms, giving
\[
 AD^2-DN(F)+F(D\operatorname{div}N-N(D))=F^2Q.
\]
This is `HasCertificate.add` in [`CertificateOperations.lean`](../../formal/lean/HodgeComputer/CertificateOperations.lean), applied in `Submission.certificate`. The construction proves existence without specifying a denominator degree.

## Attribution

`fqlx` contributed both quotient constructions, the density calculations and certificate addition with OpenAI ChatGPT assistance. The original moving-conic proofs also used the finite incidence work of `fqlx` and `hodgepodgeconjecture`. The [central holdout proof](../holdout/solution.md) records the prior work on reflections, transport and trace. The [cyclic-six support theorem](../../docs/14-coefficient-families.md#a-cyclic-six-family-and-complementary-quotients) explains the geometric roles of the two quotients.

The shared integration and pullback results draw on [`cycle-q2`](../cycle-q2/solution.md) and the [`ResidueCalculus`](../../formal/lean/HodgeComputer/Constructions/ResidueCalculus/README.md) library. OpenAI Codex assisted `benediamond` with the weighted proof, formalization and exposition using Lean and mathlib.
