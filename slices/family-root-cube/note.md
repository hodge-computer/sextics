On this slice the denominator determines \(|X_2|\) uniquely from \(X_0,Y_0,Y_2\). Write \(R=X_0^2-Y_0^2\), \(t=Y_2^2\), \(s=-X_2^2\). All three quantities are nonnegative because \(Y_0,X_2\) are imaginary. The [weight-six part](../../data/family-root-cube/solution.md) is a cubic in \(s\) with leading coefficient \(-1\) and nonnegative constant term.

## Why there is only one root

Set \(c=101/103\), \(a=2t+c\cdot R\) and \(b=3t^2+2c\cdot R^2\). Differentiating and applying Cauchy–Schwarz gives
\[
\begin{aligned}
D'(s)&=-3s^2+2a\cdot s-b,\\
a^2&\le(\tfrac43+\tfrac c2)\cdot b.
\end{aligned}
\]
Since \(4/3+c/2<3\), the derivative is negative unless \(R=t=0\), when \(D=-s^3\). Thus the cubic decreases strictly and its unique root is nonnegative.
