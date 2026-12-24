The four lobes that look pressed together belong to **one smooth torus**. As observed by `benediamond`, the divisor runs around four of its waists. Cutting the torus along these circles leaves four annuli in cyclic order.

## Why the rings lie at the waists

On this slice \(X_1=0\), \(X_0=x\), \(X_2=z\) and \(Y_j=i\cdot y_j\), with \(x,z,y_j\) real. Put \(G(y)=y_0^6+2y_1^6+3y_2^6\). For \(L=z^2-3x^2\), direct substitution gives \(D=L^2/9\) and
\[
\begin{aligned}
F&=R^6-G(y),\\
R^6&=x^6+z^2\cdot L^2.
\end{aligned}
\]
At fixed \(x\ne0\), the radius \(R\) has local minima at \(z=\pm\sqrt{3}\cdot x\). Along both lines the term \(z^2\cdot L^2\) vanishes to second order, so the surface has the same tangent plane there as \(x^6=G(y)\). The minimum at \(z=0\) lies off the divisor.

## Why there are four circles

The [saved plane](../fixed-witness-hesse-cofactor-d4-rational.json) imposes one more equation
\[
a\cdot x+b\cdot z+c\cdot y_0+y_1+e\cdot y_2=0.
\]
Solving the linear relation among the rows of its matrix gives
\[
\begin{aligned}
(a,b)&\approx(-0.114355,0.348686),\\
(c,e)&\approx(-0.551068,0.356751).
\end{aligned}
\]
Using the matrix entries as exact decimals gives \(a^2+b^2<1/7\).

The pair \((x,z)\) cannot vanish on the sphere, since \(G(y)\) would vanish too. Rescale each ray to \(x^2+z^2=1\). Then \(R\ge1/\sqrt{5}\). Indeed, if \(|z|\le2|x|\), use \(R\ge|x|\). Otherwise \(z^2>4/5\) and \(L>z^2/4\), so \(R^6>z^6/16>1/125\).

For each direction \((x,z)\), the plane cuts the interior of the strictly convex body \(G(y)\le R^6\). In fact \(p=(0,-a\cdot x-b\cdot z,0)\) lies in the plane and
\[
G(p)\le 2(a^2+b^2)^3<2/343< R^6.
\]
The plane therefore cuts the boundary in a smooth oval. All the planes are parallel, so rays from \(p\) in a fixed circle of directions parametrize these ovals smoothly all the way around. This gives a product of two circles. Radial normalization recovers the sphere cover shown here.

The two lines \(L=0\) pick out four directions on the first circle, one oval over each. Antipodal ovals are identified in projective space. The argument uses this particular four-plane and works independently of the viewing angle.

## Where the square comes from

The [certificate](../../data/fixed-witness-hesse-cofactor-d4-rational/solution.md) uses the quadratic map \(\Phi(X)=(u,v,w)\) with \(u=X_0^2\), \(v=X_2^2-2X_0^2\) and \(w=X_1^2+X_0^2\).
Write \(S=u+v+w\) and take the quadratic Hesse factor
\[
Q=\tfrac12\sum_{\mathrm{cyc}}(u-v)^2.
\]
Then \(Q\circ\Phi=9D\) and \(F\) is the pullback of \(\widetilde F=S\cdot Q+w^3+G(Y)\). On this slice \(u=w\), so \(Q=(v-w)^2=L^2\).

The linear field with components
\[
E=(2u-v-w,\ u+v-2w,\ 0)
\]
satisfies \(E(Q)=3Q\) and \(\operatorname{div}E=3\). Consequently \(W=E/Q\) has zero divergence and sends \(\widetilde F\) to \(3(2u+v)\). For \(J=d\Phi\), [cofactor transport](../../docs/02-explicit-constructions.md#21-cofactor-transport) gives a field with \(V_Y=0\) and
\[
V_X=-\frac{Y_1}{24}\cdot\operatorname{adj}(J)\cdot(W\circ\Phi).
\]
Since \(\det J=-8X_0\cdot X_1\cdot X_2\) and \(2u+v=X_2^2\), this sends \(F\) to \(A\) and has zero divergence. Multiplication by \(D\) gives exactly the numerator in the [checked witness](../../data/fixed-witness-hesse-cofactor-d4-rational/witness.json).

More generally, for \(\widetilde F=S\cdot Q+K\), the [Darboux integrating-factor calculation](https://www.math.rwth-aachen.de/~Graduiertenkolleg/publications/christopher_llibre_pantazi_walcher_inverse_problems_in_darboux_theory_of_integrability.pdf) requires only \(E(K)=0\) and \(E(Q)=Q\cdot\operatorname{div}E\). The field \(E/Q\) then has zero divergence and sends \(\widetilde F\) to \(E(S)+S\cdot\operatorname{div}E\). To yield a certificate, the transport must still produce the prescribed target and satisfy the degree and denominator conditions.
