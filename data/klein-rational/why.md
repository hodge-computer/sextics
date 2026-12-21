Put \(U=X_0^3\cdot X_1^2\) and \(V=X_1^3\cdot X_2^2\). The [Klein–Hesse example](../klein-hesse/why.md) asks for \((U-V)\cdot Y_0\). Here we ask for \(U\cdot Y_0\) and remove \(2(X_0\cdot X_1\cdot X_2)^2\) from the equation.

Removing that term restores a symmetry. For a primitive ninth root \(\zeta\), the substitution
\[
(X_0,X_1,X_2)\longmapsto(\zeta\cdot X_0,\zeta^4\cdot X_1,\zeta^7\cdot X_2)
\]
preserves \(F\) and scales \(U,V\) by \(\zeta^2,\zeta^8\), respectively. Given a certificate for the difference on this sextic, we could combine it with its transform to recover each monomial separately. The [split theorem](../../docs/03a-split-and-k3.md) gives existence for all odd targets.
