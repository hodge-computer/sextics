# A linear-contact constituent of a larger family
Write
\[
R=\frac{13}{17}\cdot Y_0^2+\frac59\cdot Y_0\cdot Y_2+\frac7{11}\cdot Y_2^2.
\]
The active part of the sextic is \(X_0^6+X_1^6+X_0^2\cdot X_1^2\cdot R\). The displayed divisor is
\[
D_L=X_0^6+X_1^6+X_0^2\cdot X_1^2\cdot R-\frac{R^3}{27}.
\]
This is the singular Hesse value: in squared active coordinates the cubic correction turns the expression into a product of three conjugate linear factors, whose pullbacks are quadrics. Their product is rational even when the factors are not individually rational.

## Serve the selected target with a logarithmic field
The target is \(A=X_0^3\cdot X_1\cdot X_2\cdot Y_1\). The factor \(X_2\cdot Y_1\) is passive for the active contact construction. The retained family formula chooses the appropriate ordered active pair and logarithmic density, then clears \(D_L\) to obtain a degree-seven numerator. The resulting identities are strict: \(N(F)=A\cdot D_L\) and \(D_L\operatorname{div}N=N(D_L)\).

The passive quadratic \(R\) enters the factorization algebraically, but its variables are not differentiated by the active part. This is why a mixed term such as \(Y_0\cdot Y_2\) can be included without forcing a new denominator shape.

## Keep the constituent distinct from the whole bundle
This instance uses the strict linear-contact field for the displayed target, recorded in [`witness.json`](witness.json) and verified in [`Solution.lean`](Solution.lean). Combining it with other Piola fields generally requires a common denominator, and those fields can have nonzero quotients. The degree-six denominator here certifies the stated target; extending the target space requires additional fields satisfying both certificate equations.
