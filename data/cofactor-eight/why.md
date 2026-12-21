The long target factors as \(A=J\cdot C\cdot Y_1\), where
\[
\begin{aligned}
C&=X_0^2+X_0\cdot X_1+2X_1^2+X_2^2-2Y_0^2,\\
r&=Y_0\cdot(C-X_1^2+Y_0^2/2),\qquad
J=\det\frac{\partial(C,r)}{\partial(X_0,Y_0)}.
\end{aligned}
\]
Replacing \(X_0,Y_0\) by \(C,r\) separates \(F\) into a polynomial in \(C,X_1,X_2\) and one in \(r,Y_1,Y_2\). [Cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport) supplies \(J\). The same construction allows any linear combination of \(C,X_1^2,X_1\cdot X_2,X_2^2\) in place of \(C\) in the target, and either \(Y_1\) or \(Y_2\), giving eight independent directions.

The [mixed example](../cofactor-mixed/why.md) changes which variables move.
