In the [Hesse triangle](../hesse-triangle/why.md) a cubic splits into three lines. Here the corresponding cubic is a line times a smooth conic. Put
\[
U=X_0^2+Y_0^2,\qquad V=X_0^2-Y_0^2,\qquad
Q=\frac{101}{103}\cdot(X_1^2+Y_1^2).
\]
Then \(F=U\cdot(U^2+V^2+Q^2)+D\), where \(D\) is a weighted sum of four sixth powers.

The conic admits the infinitesimal rotation \((\dot V,\dot Q)=(Q,-V)\). Set \(\dot U=0\), \(\dot V=Q^2/3\) and \(\dot z=-V\cdot z/6\) for \(z=X_1,X_2,Y_1,Y_2\). Then \(\dot Q=-V\cdot Q/3\) and \(\dot D=-V\cdot D\). Multiplication by \(X_1^2\) and [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport) give the displayed target.
