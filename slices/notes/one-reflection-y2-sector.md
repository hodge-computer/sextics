The [solution](../../data/one-reflection-y2-sector/solution.md) associates a moving plane quartic to each of the two sheets of a square root. On each sheet it takes the product of the **28 bitangents** of the generic quartic and clears fractions. Multiplying the two degree-204 factors gives the denominator
\[
 D=L_R\cdot L_{-R}.
\]

On this slice write the coordinates as \((x,y,w,ia,ib,it)\), with all six parameters real. Then \(R^2=h=t^6-x^6\). Where \(h>0\), the viewer traces the two real factors separately. Where \(h<0\), they are complex conjugates. The real and imaginary parts of one factor must vanish together, so isolated points can appear alongside curves.

Close to \(h=y=0\), even **one** sheet can give two crossings of a mesh edge with the same sign at its ends. Their limiting positions tell us where to sample between them.

## Separating the two crossings

Put
\[
\begin{aligned}
 A&=a^6,\quad B=b^6,\quad W=w^6,\\
 C&=x^3\cdot a\cdot b,\quad H=C\cdot y.
\end{aligned}
\]
Approach a generic point of \(y=h=0\) with \(C\ne0\), holding \(T=H^2/h>0\) fixed. On either sheet the first possible term of \(L_R\) has order 22 in \(y\). It cancels on the sextic. The coefficient of order 23 has two simple positive roots in \(T\), namely
\[
 T=4B,\qquad T=4A+8B.
\]
Thus the viewer looks for a point of the edge where
\[
 H^2-(2A+6B)\cdot h=0.
\]
This samples the midpoint in \(T\). Only zeros of the original bitangent factors supply curves.

## Deriving the limiting roots

Write \(\mathcal H\) for `Plane408.H`, the normalized bitangent product in [`PlaneData.lean`](../../data/one-reflection-y2-sector/PlaneData.lean). Substitution of the phases into `Reflection408.vH` in [`TableWeights.lean`](../../data/one-reflection-y2-sector/TableWeights.lean) gives
\[
\begin{aligned}
 L_R&=-2^{40}R^{34}\cdot a^4\cdot b^{58}\cdot w^{40}\\
    &\qquad{}\cdot\mathcal H(z,p,u,k),\\
 z&=-\frac{H+2h-2R\cdot y^3}{2R\cdot a\cdot b\cdot w},\\
 p&=\left(-\frac{y\cdot w}{a\cdot b}\right)^3,\qquad
 k=-\frac{a^4}{b^2\cdot w^2},\\
 V&=p\cdot u=-\frac{T\cdot w^2}{4a^4\cdot b^4}.
\end{aligned}
\]
The minus sign comes from \(i^{58}\). The viewer groups all 9,484 terms of the cleared table using the numerator of \(z\).

The frame in the [bitangent resultant](../../docs/02-explicit-constructions.md#the-product-of-the-bitangents) contributes \(p^{-4}\). Since \(R^{34}/p^4\) has order 22 and \(p\) has order three, we only need the constant term of \(p^4\cdot\mathcal H\) at fixed \(V\). Expand
\[
\begin{aligned}
 &k\cdot((z+s)^2-k)^2-4\\
 &\quad{}+4k\cdot V\cdot(1+d\cdot s)^2\\
 &=q+j\cdot s+m\cdot s^2+n\cdot s^3+e\cdot s^4 .
\end{aligned}
\]
For the two forms
\[
\begin{aligned}
 J&=j^3-4q\cdot j\cdot m+8q^2\cdot n,\\
 M&=j^2\cdot m-4q\cdot m^2\\
  &\quad{}+2q\cdot j\cdot n+16q^2\cdot e,
\end{aligned}
\]
the constant term is
\[
\begin{aligned}
 &\frac{\operatorname{Res}_d(J,M)}{2^{38}\cdot k^7\cdot q^5}\\
 &=16k^3\cdot V^6\cdot(k\cdot V-1)\\
 &\quad{}\cdot(z^4-k^2\cdot V\cdot z^2+k\cdot V^2)\\
 &\quad{}\cdot(k\cdot(z^2-k)^2-4)^4 .
\end{aligned}
\]
Cancel \(q^5\) before specializing, since \(q\) vanishes at the second limiting root.

Put \(Z=(H+2h-2R\cdot y^3)/H\), so \(z^2=T\cdot Z^2/(4a^2\cdot b^2\cdot w^2)\). Substitution gives
\[
\begin{aligned}
 K&=(4A+T\cdot Z^2)^2+64B\cdot W,\\
 L_R&=-\frac{2^{10}\cdot C^{34}\cdot y^{22}}{T^9}\\
 &\quad{}\cdot W\cdot(4B-T)\cdot K^4\\
 &\quad{}\cdot(A\cdot Z^2+B\cdot Z^4-W)\\
 &\quad{}+O(y^{25}).
\end{aligned}
\]
On the sextic \(W=A+B+H+O(y^2)\) and \(Z=1+2H/T+O(y^3)\). Hence
\[
\begin{aligned}
 &A\cdot Z^2+B\cdot Z^4-W\\
 &=\frac{H}{T}\cdot(4A+8B-T)+O(y^2).
\end{aligned}
\]
The extra factor \(H=C\cdot y\) accounts for the cancellation at order 22. At order 23 the coefficient on either sheet is
\[
\begin{aligned}
 &-\frac{2^{10}\cdot C^{35}\cdot(A+B)}{T^{10}}\cdot K_0^4\\
 &\quad{}\cdot(4B-T)\cdot(4A+8B-T),
\end{aligned}
\]
where \(K_0=(4A+T)^2+64B\cdot(A+B)\) and the coordinates take their limiting values. This gives the two roots used above.

The branch calculation is due to `benediamond` with OpenAI ChatGPT assistance.
