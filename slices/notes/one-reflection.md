Two degree-30 factors contribute to this trace. They come from splitting the target into
\[
 A_\pm=\tfrac12 X_0^3\cdot(Y_0^3\pm Y_1^3).
\]
Changing the signs of \(X_1,Y_1\) preserves the sextic and exchanges the two targets. The [solution](../../data/one-reflection/solution.md) by `fqlx` constructs a field for \(A_+\) and transports it by this symmetry \(\sigma\). Adding the fields gives the common denominator
\[
 D=D_+\cdot (D_+\circ\sigma).
\]
Both factors are real on this slice. The viewer traces each separately so that an edge crossing both can register two zeros even when the product has the same sign at both ends.

## The two factors on this slice

Write
\[
\begin{aligned}
 p&=Y_0\cdot Y_1,\qquad T=Y_2^3,\\
 R&=T+(Y_0^3-Y_1^3)/\sqrt 3,\\
 G&=X_0^6+X_1^6+X_2^6,\\
 c&=X_0^3\cdot X_1+X_1^3\cdot X_2,\\
 f&=G+c\cdot p+2p^3,\\
 \delta&=324G^2+24c^3,\\
 h&=-c^2+18G\cdot p+6c\cdot p^2.
\end{aligned}
\]
The first factor is
\[
\begin{aligned}
 Z&=R^3\cdot(R^3+2f\cdot T),\\
 D_+&=9\delta\cdot Z+4h^3\cdot T^2.
\end{aligned}
\]
Here the \(X_i\) are real and the \(Y_i\) purely imaginary. Thus \(R,T\) are purely imaginary, making \(Z\) and \(T^2\) real. The sign change preserves these phase conditions. The product is `OneReflectionPhysical.fullD` in [`Solution.lean`](../../data/one-reflection/Solution.lean).
