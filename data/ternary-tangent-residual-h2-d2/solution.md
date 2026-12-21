# A square on the contact quadric

Write \(a=X_0,\ b=Y_0,\ c=X_1\) and \((u,w,x)=(a^2,b^2,c^2)\). Put
\[
D=u-2w+x,\quad H=c\cdot(w-x),\quad
K=u^2+3u\cdot w+x^2-2x\cdot w+7w^2.
\]
The ternary part of \(F\) equals \(D\cdot K-\tfrac52\cdot H^2\). This suggests looking for a cubic field that preserves both \(D=0\) and the value of \(H\) there. Take
\[
\begin{aligned}
N_a&=b\cdot(41u+33x-78w)/150,\\
N_b&=-a\cdot(24u+27x-49w)/75,\\
N_c&=-2a\cdot b\cdot c/75
\end{aligned}
\]
and set the other components to zero. Direct differentiation gives
\[
N(H)=-\tfrac{16}{25}\cdot a\cdot b\cdot c\cdot D,\qquad
N(D)=\tfrac{137}{75}\cdot a\cdot b\cdot D=D\cdot\operatorname{div}N.
\]
Consequently \(N/D\) is divergence-free. Applying it to \(F\) gives
\[
N(K)+\tfrac{137}{75}\cdot a\cdot b\cdot K+\tfrac{16}{5}\cdot a\cdot b\cdot c\cdot H=A.
\]
The quotient is zero. The nonzero quadric \(D\) is coprime to \(F\) since \(F\) is monic in \(X_2\) and \(D\) omits it. [`Solution.lean`](Solution.lean) checks the polynomial identities.
