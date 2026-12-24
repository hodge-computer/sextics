The saved slice lies in \(X_0=0\). There the degree-\(30\) denominator in the [certificate](../../data/klein-rational/solution.md) becomes
\[
D=(X_1^3\cdot X_2^2)^6.
\]
The two coordinate cuts \(X_1=0\) and \(X_2=0\) therefore give the whole highlight. Tracing them separately avoids looking for a sign change in a sixth power.

## Why this slice reveals curves

Put \(U=X_0^3\cdot X_1^2,\ V=X_1^3\cdot X_2^2,\ W=X_2^3\cdot X_0^2\). Let \(\omega\) be a primitive cube root of unity. The two Euler fields in the proof have conjugate denominators. In the Fourier coordinates
\[
\begin{aligned}
S&=U+V+W,\\
Z&=U+\omega\cdot V+\omega^2\cdot W,\\
Z'&=U+\omega^2\cdot V+\omega\cdot W,
\end{aligned}
\]
their product is
\[
D=(Z^3+\omega^2\cdot S^3)
  \cdot((Z')^3+\omega\cdot S^3).
\]
Indeed, writing \(P=U^2\cdot W+U\cdot V^2+V\cdot W^2\), we have
\[
S^3+\omega\cdot Z^3+\omega^2\cdot(Z')^3=9P.
\]
This gives the rational expression \(D=(Z\cdot Z')^3+9S^3\cdot P\) with
\(Z\cdot Z'=U^2+V^2+W^2-U\cdot V-U\cdot W-V\cdot W\).

In fact the denominator splits into six quintics. For a ninth root \(\zeta\) with \(\zeta^3=\omega\),
\[
D=\operatorname{Norm}_{\mathbb Q(\zeta)/\mathbb Q}
   (Z+\zeta^2\cdot S).
\]
The three conjugates fixing \(\omega\) give the first factor of degree \(15\), and the other three give the second.

For real \(X_i\) we are tracing the zeros of a squared absolute value. Both real and imaginary parts of the first factor must vanish, which can leave just isolated points on a real surface. Here \(U=W=0\), so both conditions reduce to \(V=0\).
