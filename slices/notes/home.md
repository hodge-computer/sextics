Press and hold where the long **pink** arcs meet. Inside that knot is a much smaller flower with four petals. The flower and the long arcs come from **two different straight lines**.

A general plane quartic has [28 bitangents](../../docs/02-explicit-constructions.md#24a-double-planes-and-the-28-bitangents) over the complex numbers, each tangent to it at two points. The [transverse proof](../../data/one-reflection-y2-sector/solution.md) multiplies their equations to get a denominator and differentiates the product as the quartic moves to build a vector field. On this slice the quartic degenerates. Eighteen bitangents collapse onto two conjugate lines. Of the ten others, only two leave real arcs.

The **cyan** oval marks where two choices of a square root coincide. **Gold** and **green** come from another classical configuration, the 27 lines on a cubic surface. Each color picks out 18 lines on its own auxiliary cubic, of which two suffice over the reals. Both spheres show the same projective picture.

## A map of the two spheres

The six coordinates on this slice are
\[
 (x,y,0,ia,ib,2ix).
\]
The sextic forces \(y\ne0\) at every real projective point. Set \(y=1\). The surface becomes
\[
 63x^6+x^3\cdot a\cdot b+a^6+b^6=1.
\]
Each ray from the origin meets it once. The two lifts to the unit sphere in four dimensions, with opposite signs of \(y\), give the two shapes on screen. Stereographic projection makes them look different.

Call the points \(a=b=0\) the **poles**. The **cyan** oval between them is
\[
 x=0,\qquad a^6+b^6=1.
\]
The transverse proof adjoins \(R\) with \(R^2=63x^6\) here. Write \(R=\delta\cdot x^3\) for \(\delta=\pm\sqrt{63}\). The two sheets meet along the oval and separate on normalization. Each contributes a factor \(x^{102}\) to the cleared denominator. The viewer draws the common zero set once.

## Pink · the flower and the long arcs

For each sign \(\delta=\pm\sqrt{63}\), put
\[
 z=\frac{126x^3+a\cdot b}{\delta}-2.
\]
Completing the square in the sextic gives
\[
 z+\frac{z^2}{4}=\frac{a^2\cdot b^2}{252}-a^6-b^6.
\]

**The flower** comes from \(z=0\). Looking down the \(x\)-axis gives
\[
 252(a^6+b^6)=a^2\cdot b^2.
\]
Along each ray off the coordinate axes the two sides grow like the sixth and fourth powers of the radius. They agree at exactly one positive radius, which shrinks to zero on approaching either axis. That gives one petal in each quadrant. The two signs put the flowers at opposite poles.

**The long arcs** come from a different equation. Let \(c\) be the positive root of \(c^3+c/63=16\). Then
\[
 z\cdot b^2=-c\cdot a^4.
\]
To follow one, fix the signs of \(a,b\) and let \(s=|a|/b^2\). Substitution gives
\[
 b^6=\frac{4c\cdot s^4+s^2/63-4}{c^2\cdot s^8+4s^6}.
\]
Start at the positive root of the numerator and let \(s\) increase to infinity. Both \(a,b\) return to zero, but \(z\) starts at \(0\) and ends at \(-4\). The arc lands at the **opposite** pole.

The flowers meet the long arcs exactly at the poles. The numerical trace can leave gaps there or miss a tiny petal. The four petals follow from the equation.

## Gold and green · lines on a cubic

The [residual proof](../../data/one-reflection/solution.md) splits its target into two halves
\[
 A_\pm=\tfrac12 X_0^3\cdot(Y_0^3\pm Y_1^3).
\]
**Gold** traces the denominator \(D_+\) for the first half. Changing the signs of \(X_1,Y_1\) gives **green**, the denominator \(D_-\) for the second half. In our \(y=1\) chart this is the half-turn
\[
 (x,a,b)\longmapsto(-x,-a,b).
\]
Gold crosses the cyan oval at \(a=b\) and green at \(a=-b\).

For fixed \(x\ne0\) consider the binary cubic
\[
 (1+x^6)\cdot u^3+x^3\cdot u^2\cdot p+2p^3.
\]
The [Hessian construction](../../data/one-reflection/solution.md#3-the-active-hessian-identity-and-the-trace-of-euler-fields) writes it as \(L^3+M^3\) for real linear forms \(L,M\). Evaluate at \(u=1,\ p=-a\cdot b\). Put
\[
\begin{aligned}
 v&=-4x^2,\qquad h=-\frac{a^3-b^3}{2x},\\
 P,Q&=2^{-1/3}(v\pm h/\sqrt3).
\end{aligned}
\]
The point now lies on the cubic surface
\[
 L^3+M^3+P^3+Q^3=0.
\]
Pair the four cubes so that each pair cancels. Each of the three pairings gives nine lines over the complex numbers, since each pair allows three cube roots. These are the 27 lines.

Gold selects the two pairings in which \(P^3\) cancels \(L^3\) or \(M^3\). Indeed, for \(\Delta=324(1+x^6)^2+24x^9>0\),
\[
 \frac{D_+}{36\Delta\cdot Y_2^6}=(L^3+P^3)\cdot(M^3+P^3).
\]
That selects 18 of the 27 lines. At a real point the test reduces to
\[
 (L,M)=(-P,-Q)\quad\text{or}\quad(-Q,-P).
\]
As \(x\) varies, the inverse images of these two lines sweep out the gold trace. At \(x=0\) the original polynomial \(D_+\) is a nonzero constant times \((a^3-b^3)^6\).

## Where the 28 bitangents go

The bitangents live in an auxiliary plane. The point of that plane moves as you move across the sphere. This is how a straight line can give a curved trace.

The [quartic in the proof](../../data/one-reflection-y2-sector/solution.md#the-double-plane) uses a chart that divides by \(X_2\). Our entire slice has \(X_2=0\), so we take a limit. Put \(t=b\cdot X_2/a^2\). In the proof's plane coordinates use
\[
 [Z:\xi:y]=[U:-2t\cdot W:2t^2\cdot V].
\]
The quartic becomes
\[
\begin{aligned}
 B&=U^2+4W^2,\\
 H&=W^4+U\cdot V^3-V^2\cdot W^2/252,\\
 Q_t&=B^2+64t^6(H+t\cdot W\cdot V^3).
\end{aligned}
\]
At \(t=0\) we have two doubled lines \(U=\pm2iW\). They meet at the vertex \([0:1:0]\). On each line \(H=0\) marks that vertex and three more points.

- **Nine** bitangents collapse onto each doubled line.
- **Nine** join a marked point off the vertex on one line to a marked point off the vertex on the other. There are \(3\cdot3\) choices.
- **One** passes through the vertex, the line \(U=0\).

Thus \(28=9+9+3\cdot3+1\), with multiplicities. The line through the vertex gives the flowers. One of the nine joins gives the long arcs.

## Checking the limiting lines

The quartic restricts to a square on each bitangent. On a moving line whose limit is not a component of \(B=0\), choose the square root tending to \(B\) on the line. Subtracting squares shows that it has the form \(B+32t^6\cdot K\) with \(K\) a bounded quadratic. The condition is
\[
 H+t\cdot W\cdot V^3=B\cdot K+16t^6\cdot K^2.
\]
So \(B\) must divide \(H\) on the limiting line. Away from the vertex this picks out exactly the nine joins. Each persists uniquely for small \(t\) by the implicit function theorem. Indeed, the two intersections with \(B=0\) move independently and each is a simple zero of \(H\) on its component.

Through the vertex, \(H\) must vanish twice, forcing \(U=0\). For nearby lines \(U=m\cdot V+n\cdot W\), the remainder of \(H\) modulo \(B\) has linear part \(m\cdot V^4+n\cdot W\cdot V^3\). This gives the same uniqueness. The other 18 limits split equally between the conjugate components.

For completeness, the quartic is smooth for small nonzero \(t\). Any limiting singular point must lie on \(B=0\). Off the vertex it would give a multiple zero of \(H\) along that line, since the derivative normal to the line forces \(B=O(t^6)\). At the vertex set \(V=1\). The two partial derivatives would give
\[
\begin{aligned}
 U\cdot B&=-16t^6,\\
 4W/U&=4W^3+t-W/126.
\end{aligned}
\]
Then \(W=o(U)\), so \(Q_t/U^4\) tends to \(-3\), a contradiction.

One can check the result directly against the [cleared product](../../data/one-reflection-y2-sector/solution.md#clearing-the-two-sheets). Let \(r,s\) run independently over the three roots of
\[
 2r^3+r^2/252+1=0.
\]
The marks are \([2i:i\cdot r:1]\) and \([-2i:-i\cdot s:1]\). Their join is \(J_{rs}=0\), where
\[
\begin{aligned}
 J_{rs}={}&4V-(r+s)\cdot U\\
          &-2i\cdot(r-s)\cdot W.
\end{aligned}
\]
The point of the plane corresponding to our slice is
\[
 U=z\cdot b^2,\quad V=a^4,\quad W=a^3\cdot b^2.
\]
Up to a nonzero constant the degree-\(204\) factor for each sign is
\[
 x^{102}\cdot\frac{U\cdot B^9}{b^{38}}\cdot\prod_{r,s}J_{rs}.
\]
The \(b^{38}\) cancels exactly, since \(U\cdot B^9=b^{38}\cdot z\cdot(z^2+4a^6)^9\). This is why one must clear the product before restricting it to the slice.

## Why only two lines give pink arcs

Away from \(a\cdot b=0\) put \(u=U/V\), \(w=W/V\). The sextic forces
\[
\begin{aligned}
 H(u,1,w)&=w^4+u-w^2/252\\
 &=-\frac{a^4}{4b^2}\cdot(u^2+4w^2)<0.
\end{aligned}
\]
The two doubled lines are conjugate and miss this real region. The vertex line gives \(z=0\).

For the joins we need
\[
 4=(r+s)\cdot u+2i\cdot(r-s)\cdot w.
\]
Write the roots as \(r_0,\alpha\pm i\beta\), with
\[
 \begin{aligned}
 -0.80&<r_0<-0.79,\\
 0.39&<\alpha<0.40,\\
 0.68&<\beta<0.70.
\end{aligned}
\]
These bounds follow by bracketing the real root and using the sum and product of the roots.

- For \(r=s\) only \(r_0\) works. It gives \(u=2/r_0=-c\), the long arcs.
- For distinct conjugates \(u=(2\pm2\beta\cdot w)/\alpha>5-4|w|\), contradicting the inequality.
- For one real and one nonreal root, taking real and imaginary parts gives \(|w|=1008\beta/|r_0|>800\) and \(|u|<4|w|\), again impossible.

On the axes \(a\cdot b=0\), direct substitution in the canceled product gives only the poles for the pink factors.
