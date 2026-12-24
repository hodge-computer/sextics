The two reflections in the [solution](../../data/holdout-q2/solution.md), due to Jason Long (`HeadOfNaps`), give two degree-\(42\) denominators \(D_1,D_\omega\). The proof uses their product. On this slice the first factor is real and the second is complex. The renderer follows the real factor through sign changes and looks for simultaneous zeros of both parts of the complex factor.

## One quadratic for both reflections

Write the coordinates in order as \((x,a,c,y,b,d)\). For \(k=1,\omega\), with \(\omega^2+\omega+1=0\), put
\[
\begin{aligned}
M&=c^2+k^2\cdot d^2,& N&=k\cdot c\cdot d,\\
J&=x^3\cdot y\cdot a\cdot b,& K&=k^2\cdot a^3\cdot b,\\
L&=a^6+b^6,& v&=x^6+y^6.
\end{aligned}
\]
Then \(R=M^3-3M\cdot N^2=c^6+d^6\) and \(F=v+R+J+L+K\cdot N\).

The Taylor resultant \(H=D_k/4\) has weight \(21\) in \((M,N,J,L,K)\) with weights \((1,1,3,3,2)\). Scaling by \(k^2\) preserves \(H\) and replaces \((M,N,K)\) by
\[
(k^2\cdot c^2+k\cdot d^2,\ c\cdot d,\ a^3\cdot b).
\]
Only the first entry depends on \(k\). Reducing powers of that entry by \(M^3=R+3M\cdot N^2\) leaves one quadratic. The two evaluations, each multiplied by four, recover the two denominators.

## Keeping small values accurate

Before this reduction we rearrange the resultant on \(F=0\). In the Taylor forms of the cubic \(g\) at \((1,M,N)\), each coefficient of \(u^r\), with \(u\) the first increment, has degree at least \(2r\) in \(a,b\). Scaling \(u\) gives the resultant weight \(1\cdot2\cdot3=6\). Thus every term has degree at least \(12\) in that pair.

To get the same bound in \(x,y\), shear the cubic by
\((Y,Z)\mapsto(Y+M\cdot X,Z+N\cdot X)\).
The coefficient of \(X^3\) becomes \(L+K\cdot N+R=-v-J\). Let \(\ell,q,c_3\) be the terms of degrees \(1,2,3\) in the remaining increments at \(X=1\). The sheared Taylor forms \(f_i\) give
\[
\begin{aligned}
f_1&=\ell-(3v+2J)\cdot u,\\
f_2-2u\cdot f_1&=q+(3v+J)\cdot u^2,\\
f_3-u\cdot f_2+u^2\cdot f_1&=c_3-v\cdot u^3.
\end{aligned}
\]
These operations preserve the resultant. The same weight argument now applies in \(x,y\).

To keep both bounds, remove the parts of degrees \(0,2,\ldots,10\) in \(a,b\) successively. Each current part is \((v+R)\cdot Q\), since the difference from the original resultant is a multiple of \(F\) and the lower parts have vanished. Replace it by
\[
-(J+L+K\cdot N)\cdot Q.
\]
This raises the degree in \(a,b\). The lowest part of \(v+R\) in \(x,y\) is \(R\), so every term of \(Q\) already has degree at least \(12\) in \(x,y\).

Finally, where \(v\cdot L\) changes sign on a mesh edge, the renderer samples the real factor again. This can separate two nearby crossings with equal signs at both ends. The probe contributes no curve of its own.
