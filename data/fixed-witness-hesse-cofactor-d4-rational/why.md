The target is the same as in the [radial example](../hesse-radial-hesse-cofactor-d4-rational/why.md). Here the Hesse factorization is easier to see after setting
\[
u=X_0^2,\qquad v=X_2^2-2X_0^2,\qquad w=X_1^2+X_0^2.
\]
The \(X\)-part of \(F\) becomes
\[
w^3+(u+v+w)\cdot
(u^2+v^2+w^2-u\cdot v-u\cdot w-v\cdot w).
\]
The quadratic factor pulls back to a quartic in the original coordinates. The Jacobian of \((u,v,w)\) with respect to \((X_0,X_1,X_2)\) is \(-8X_0\cdot X_1\cdot X_2\). This accounts for three factors of \(A\) in [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport), leaving \(X_2^2\cdot Y_1=(v+2u)\cdot Y_1\).
