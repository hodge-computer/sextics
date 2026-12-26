# Two conjugate Euler fields for the Klein sextic

Write \(F=K(X)+K(Y)\) with \(K(X)=X_0^5\cdot X_1+X_1^5\cdot X_2+X_2^5\cdot X_0\). Set
\[
r=X_0\cdot X_1\cdot X_2,\qquad
Z=(U,V,W)=(X_0^3\cdot X_1^2,X_1^3\cdot X_2^2,X_2^3\cdot X_0^2).
\]
Then \(K(X)=P(Z/r)\) for the cubic \(P(u,v,w)=u^2\cdot w+u\cdot v^2+v\cdot w^2\). We first construct a divergence-free field \(L\) with \(L(P)=u\).

## A field on the cubic

For a primitive cube root \(\omega\), take coordinates
\[
a=u+v+w,\qquad b=u+\omega\cdot v+\omega^2\cdot w,\qquad c=u+\omega^2\cdot v+\omega\cdot w.
\]
Then \(9P=a^3+\omega\cdot b^3+\omega^2\cdot c^3\). Put
\[
H_b=a^3+\omega\cdot b^3,\qquad H_c=a^3+\omega^2\cdot c^3,
\]
\[
L=\frac{a+2b}{2H_b}\cdot(a\cdot\partial_a+b\cdot\partial_b)
 +\frac{a+2c}{2H_c}\cdot(a\cdot\partial_a+c\cdot\partial_c).
\]
Each Euler field has divergence \(2\) and its multiplier has degree \(-2\) in the same two variables. Thus each summand has zero divergence. The Euler fields send \(P\) to \(H_b/3\) and \(H_c/3\), so \(L(P)=(a+b+c)/3=u\). Conjugation interchanges the summands, giving rational coefficients in \(u,v,w\).

## Pullback to the sextic

The map \(\Phi=Z/r\) has Jacobian determinant \(14r\). By [cofactor transport](../../docs/04-explicit-constructions.md#41-cofactor-transport), the field
\[
T=\frac1{14}\cdot\operatorname{adj}(d\Phi)\cdot L(\Phi)
\]
satisfies \(\operatorname{div}T=0\) and \(T(K)=r\cdot(U/r)=U\).

The denominator is \(D=(H_b\cdot H_c)(Z)\), a nonzero form of degree thirty. To see that this clears all poles, let \(B\) be the exponent matrix of \(\Phi\), with rows \((2,1,-1),(-1,2,1),(1,-1,2)\). Factoring \(d\Phi\) into diagonal matrices and \(B\), and using the degree \(-1\) of the components of \(L\), gives
\[
T=\operatorname{diag}(X)\cdot B^{-1}\cdot
\operatorname{diag}(r^3/U,r^3/V,r^3/W)\cdot L(Z).
\]
All three diagonal ratios are monomials. Since \(F\) contains \(Y_0^5\cdot Y_1\) with coefficient one, it is coprime to \(D\).

Finally take \(N(X)=Y_0\cdot D\cdot T,\ N(Y)=0\). This degree-thirty-one numerator satisfies \(N(F)=U\cdot Y_0\cdot D\) and \(D\cdot\operatorname{div}N=N(D)\). [`Solution.lean`](Solution.lean) checks the expanded zero-quotient certificate in [`witness.json`](witness.json).
