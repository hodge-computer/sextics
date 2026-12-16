# Use the cyclic monomial map
Define
\[
U=X_0^3\cdot X_1^2,\qquad V=X_1^3\cdot X_2^2,\qquad W=X_2^3\cdot X_0^2,
\]
\[
P=U^2\cdot W+U\cdot V^2+V\cdot W^2,\qquad
Q=U^2+V^2+W^2-U\cdot V-U\cdot W-V\cdot W.
\]
The target is the individual monomial \(A=U\cdot Y_0\). The rational denominator is
\[
D=Q^3+9\cdot (U+V+W)^3\cdot P,
\]
which has degree thirty in the original variables.

## Fourier channels and rational descent
The construction diagonalizes the cyclic structure using a primitive cube root of unity. It constructs logarithmic fields in the resulting Fourier coordinates, then transports them through the monomial map by the rational Piola formula. The two conjugate fields are combined by a normalized trace, giving coefficients in \(\mathbb Q\).

After simplification, only the three active \(X\)-components remain. The exact rational expressions are supplied in [`witness.json`](witness.json) and verified in [`Solution.lean`](Solution.lean). Their total degree is 31. The multiplier \(Y_0\) is passive, so it does not introduce an extra derivative in the active field.

The descended tuple satisfies \(N(F)=A\cdot D\) and \(D\cdot\operatorname{div}N=N(D)\). These identities establish the strict certificate; the denominator norm by itself would not.

## What the larger denominator buys
The lower-degree Klein–Hesse branch serves zero-sum combinations of \(U,V,W\). This construction reaches individual monomials. Cyclic permutation and the three passive linear multipliers give nine target directions, with a mirrored block yielding a corresponding packet. The scope is this explicit family and target space, not all odd sextic targets. Degree thirty is a usable rational denominator, without a minimality claim.
