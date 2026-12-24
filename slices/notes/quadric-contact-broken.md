The [proof](../../data/quadric-contact-broken/solution.md) uses a degree-\(42\) denominator \(D\). The renderer evaluates a degree-\(60\) polynomial to avoid losing precision near two different coordinate planes. On the sextic this polynomial is
\[
D\cdot\bigl((a^2-b^2)^9+(d^2-c^2)^9\bigr),
\]
where \((x,a,c,y,b,d)=(X_0,X_1,X_2,Y_0,Y_1,Y_2)\).

On the saved slice \(a,d\) are real and \(b,c\) are purely imaginary. Each weight is nonnegative. Their sum vanishes only if all four coordinates vanish, which is impossible at a projective point since the corresponding four rows of the slice matrix are independent. Thus the extra factor preserves the entire real zero set.

## Two evaluations of one resultant

Use the cubic \(G\) of the solution, in the coordinates of Jason Long (`HeadOfNaps`). Put \(S=2(x^2+y^2)\), \(T=4x\cdot y\) and homogenize to
\[
\begin{aligned}
K(S,T,Z,W)={}&W^3\cdot G(S/W,T/W,Z/W)\\
 &+112(a^6+b^6)\cdot W^3.
\end{aligned}
\]
At \(p=(S,T,1,1)\) we have \(K(p)=112F\). Take the resultant of the three positive-degree Taylor terms at \(p\) in each of the two directions
\[
v=(X,Y,U,0),\qquad w=(X,Y,0,-U),
\]
with the same normalization as \(D\). Weight the first value by \((a^2-b^2)^9\) and the second by \((d^2-c^2)^9\). Each weight suppresses the evaluation prone to cancellation when its coordinate pair is small.

Why do the two values agree? The determinant-one shear \((X,Y)\mapsto(X+S\cdot U,Y+T\cdot U)\) changes \(v\) into \(w+U\cdot p\). Write \(f_i\) for the degree-\(i\) Taylor terms in direction \(w\). On \(F=0\), homogeneity gives
\[
\begin{aligned}
K(p+w+U\cdot p)={}&(1+U)^2\cdot f_1\\
 &+(1+U)\cdot f_2+f_3.
\end{aligned}
\]
Collecting by degree adds \(2U\cdot f_1\) to the quadratic and \(U\cdot f_2+U^2\cdot f_1\) to the cubic. Adding multiples of lower forms preserves the resultant.
