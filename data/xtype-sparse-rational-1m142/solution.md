# A compatible target bundle
Put \(u=X_0^2\), \(w=Y_0^2\). The active binary block is
\[
P(u,w)=u^3+u^2\cdot w-\frac14\cdot u\cdot w^2+2\cdot w^3.
\]
The selected target and denominator are
\[
A=X_1\cdot Y_0^5-\frac1{29}\cdot X_0^2\cdot X_1\cdot Y_0^3,\qquad
D=(u+w)^3+\frac12\cdot X_1^6.
\]
The denominator is a cube of a quadratic form plus one spectator sixth power. This shape makes its logarithmic tangency equation sparse. The coefficient \(-1/29\) in \(A\) is a compatibility condition of the construction: it is not a freely adjustable decoration on the target.

## How the numerator is obtained
With this \(D\) fixed, write each component of \(N\) as an unknown homogeneous polynomial of degree seven, retaining the parity sectors dictated by \(F\) and \(A\). Substitution into \(N(F)=A\cdot D\) and \(D\cdot\operatorname{div}N=N(D)\) gives linear equations in those unknown coefficients. The retained sparse-family recipe specializes its rational parameter to \(1\); at the displayed binary-block coefficients, the exact compatibility system determines the strict completion.

This is an instance of designing the polar divisor and target together. One does not first choose an arbitrary sextic denominator and hope that a numerator exists. The cubic block's discriminant is nonzero, and the additional denominator-legality factors in the recipe are nonzero at this specialization, so this is a legal rational fiber of the family.

## Scope of the construction
The result is the displayed two-term target bundle. It does not individually solve both summands. [`witness.json`](witness.json) contains all six rational numerator components for the displayed sextic denominator, and [`Solution.lean`](Solution.lean) verifies the certificate. A construction with a different denominator or coefficient field would require its own certificate check.
