The [contact construction](../../data/contact46006/solution.md) uses three lines twice, once with \(Z=X+Y\) and once with \(Z=X-Y\). All coordinates here are real. For each choice of \(Z\) the renderer traces the three linear cuts
\[
Z_1=a\cdot Z_2,\quad a\in\{4,-2,-7\}.
\]
Together these account for all six factors of the denominator. On each cut the corresponding summand \(f(Z)\) becomes the perfect square \((Z_0^3+2Z_2^3)^2\).

## Where three curves cross

The six cuts form two groups of three. Each group meets along \(Z_1=Z_2=0\). The group with \(Z=X+Y\) has **eight triple points** on the sphere cover, the other **four**.

For an exact count, write the [saved plane](../contact46006.json) in coordinates \(p_1,\ldots,p_4\), using the decimal entries as rationals. For each group solve \(Z_1=Z_2=0\) for \(p_1,p_2\). At \((p_3,p_4)=(t,1)\) the two restrictions of \(F\) are squarefree sextics. Their Sturm variations at \(-\infty,+\infty\) are \(5,1\) and \(4,2\), giving four and two projective roots respectively. Each lifts to two points. By simplicity, \(Z_1,Z_2\) are local coordinates on the surface at each such point, giving three distinct tangent directions.

Cuts from opposite groups never meet on this real surface. Indeed, imposing one linear equation from each group makes \(F\) a sum of two squares. For each of the nine pairs, restricting the two cubics inside the squares to the resulting two-plane gives binary forms with greatest common divisor \(1\).
