# A height and tangent test for every diagonal residue quadric

Work over an algebraic closure of the residue field at five. Write

$$
F_0=\sum_{i\bmod3} (X_{i+1}^5X_i+Y_{i+1}^5Y_i),
  \qquad q=\sum_{i\bmod3} q_i X_iY_i .
$$

Consider the reduced identity $`\operatorname{Pf}(M)=F_0+qR`$, with $`M`$ an alternating matrix of six rows and quadratic entries. The sign convention here agrees with the local obstruction at five. The results concern any matrix satisfying this identity.

## Projective quadrics up to residue scalings

For a quadric with all coefficients nonzero, normalize $`(q_0,q_1,q_2)=(1,h,m)`$ and put

$$
a=h^5/m,\qquad b=h m^4 .
$$

These two numbers identify its orbit under all diagonal changes preserving $`F_0`$, up to projective rescaling of the quadric. Indeed, writing the coordinate changes as $`(u,u^{25},u^{-5},v,v^{25},v^{-5})`$ with $`u^{126}=v^{126}=1`$, one sees that $`(h,m)`$ changes by multiplication by $`(\theta,\theta^5)`$ where $`\theta=(uv)^{24}`$ ranges through the 21st roots of unity. Conversely $`h^{21}=ba^4`$, $`m=h^5/a`$, which gives exactly those 21 choices for each nonzero pair $`a,b`$.

**The period of a quadric orbit is not necessarily the period of the normalized matrix tuple.** The trial space below is the quotient of the correcting quadrics alone. A matrix's normalized tuple or a lift must still be found.

## Classifying the singularities

Outside the vertex of $`q`$, any singular point of $`F_0=q=0`$ satisfies $`\nabla F_0=\lambda\nabla q`$ with $`\lambda\ne 0`$. Rescale the affine representative so $`\lambda=1`$. Then

$$
X_{i+1}^5=q_iY_i,\qquad Y_{i+1}^5=q_iX_i .
$$

If any $`q_i=0`$ this forces all six coordinates to vanish. In the remaining case a zero coordinate likewise forces all coordinates to vanish by the six-step cycle. Set $`s_i=q_iX_iY_i`$, all nonzero. Their equations are

$$
s_{i+1}^5=q_i q_{i+1}^5 s_i,\qquad s_0+s_1+s_2=0.
$$

The equation $`F_0=0`$ follows from the gradient relation and Euler's formula. The projective direction of $`s`$ is $`(1,t,-1-t)`$ for $`t\ne 0,-1`$. Taking ratios gives

$$
a=-t^5(1+t),\qquad b=(1+t)^6/t .
$$

Conversely, these equalities give $`s`$ by taking $`s_0^4=-m(1+t)`$. With any such choice, take $`X_0^{126}=q_2^{25}q_1^5 s_0`$ and put $`Y_0=s_0/(q_0 X_0)`$. The recursions then give $`X_1,Y_1,X_2,Y_2`$ by unique fifth roots. The closing equation for $`X_0`$ holds by its 126th-power equation, and the closing equation for $`Y_0`$ follows from the product equations. This gives $`4\cdot126`$ affine solutions for each $`t`$, with exactly four per projective point. Indeed changing the representative by $`\rho`$ changes $`\lambda`$ by $`\rho^4`$.

The parameter $`t`$ obeys $`a+bt-1-t=0`$. If $`(a,b)\ne(1,1)`$ the resulting inverse is $`t=(1-a)/(b-1)`$. If $`b=1`$ the first equation forces $`a=1`$. Equivalently the singular locus in the orbit plane is

$$
(b-a)a^5+(a-1)b+(1-b)ab^5=0.
$$

To see sufficiency off $`(1,1)`$, this equation forces $`a\ne b`$ and $`a,b\ne1`$ there. Substitution of $`t=(1-a)/(b-1)`$ then gives both displayed ratios. At $`(1,1)`$ the equation for $`t`$ is $`t^6+t^5+1=0`$, with six distinct roots. The map $`t\mapsto-1/(1+t)`$ has order three and gives the Frobenius action there. Its fixed points would solve $`t^2+t+1=0`$ in the prime field, where there are none. Thus these six roots all have degree three.

Every such point is an ordinary double point. The quadratic part of $`F_0`$ restricted to the smooth quadric is given by the Hessian of $`F_0-\lambda q`$ on tangent directions. The Hessian of $`F_0`$ vanishes identically and the Hessian of $`q`$ restricted to the affine tangent hyperplane has exactly its radial kernel. On projective tangent space the resulting quadratic form is nondegenerate.

For a full quadric the number of nodes is therefore 756 on the exceptional orbit $`(a,b)=(1,1)`$ of $`Q`$, 126 on each other singular orbit, and zero elsewhere. As a direct check, the script computes the affine gradient-system lengths over the prime field for one example of each type, namely 3025, 505 and 1. These include the origin. The six gradient equations have invertible constant Jacobian matrix for nonzero $`q_i`$, so all their solutions are reduced.

For any $`n`$, over $`\mathbf F_{5^n}`$ the number of singular orbit parameters $`(a,b)`$ is $`5^n-1-6[3\mid n]`$. Here the inverse away from the exceptional pair is rational over the prime field, and the exceptional pair occurs once regardless of $`n`$. Thus one can count exact periods without enumerating the normalized Pfaffian tuples.

| Exact period of the quadric orbit | Smooth sections | 126 nodes | 756 nodes |
|---|---:|---:|---:|
| 1 | 12 | 3 | 1 |
| 2 | 540 | 20 | 0 |
| 3 | 15,246 | 114 | 0 |

In this table the classified points are the orbit parameters. The individual coefficient triples need not be defined over the same field. The table includes only quadrics with three nonzero coefficients.

## Consequences for a proposed matrix

A point with $`q=0`$ and $`\operatorname{rank}M\le 2`$ annihilates both the six-row Pfaffian and its differential, since all the four-row Pfaffians vanish there. It must therefore satisfy

$$
F_0=0,\qquad \nabla F_0=-R\nabla q.
$$

It cannot lie at the quadric vertex and $`R\ne0`$, since the gradient of $`F_0`$ has no projective zero. Hence the points just listed are the only possible such locations. This also treats a sparse quadric, where the possibility is excluded entirely.

If there is no such point, a general translation $`M\mapsto M+qK`$ by a constant skew matrix gives an ideal of four-row Pfaffians of height six. Indeed the skew rank-at-most-two locus has dimension nine in affine space of dimension 15, by the parametrization as the cone on the Grassmannian of planes in a six-dimensional space. At each projective point off the quadric, the translated matrix ranges through the entire affine space of skew matrices. The bad incidence then has dimension at most $`5+9=14`$, smaller than the 15-dimensional space of translations. This argument allows unrestricted translations. It does not require the translated presentation to retain its original symmetry. A chosen translation achieving height six in the residue field also has that property under an integral lift of the presentation and the translation, by projectivity of the rank locus.

A rank-at-most-two point on $`q=0`$ would give a further necessary tangent constraint. Differentiate the Pfaffian identity while holding $`F_0`$ fixed and evaluate at the point. The derivative of the Pfaffian vanishes, and $`R\ne0`$, so the quadric variation must vanish there. For $`(q_0,q_1,q_2)=(1,h,m)`$ the constraint is

$$
t\,\dot h/h-(1+t)\,\dot m/m=0 .
$$

Outside the exceptional orbit this line is the tangent to the singular-quadric curve. Indeed $`da/a=-dm/m`$, $`db/b=dh/h-dm/m`$, and the parametrization gives $`dm/m=-dt/(1+t)`$, $`dh/h=-dt/t`$. At the exceptional orbit two distinct such parameters would force both variations to vanish. These are conditional statements about singular points where the matrix has low rank. A singular quadric section does not force low rank there.

## Application to the new period-three matrix orbits

In the finite field and generator convention of the companion verification, the three new representative quadrics have nonzero entries with the following multiplicative logarithms.

| $`\log(q_0,q_1,q_2)`$ | $`\log(a,b)`$ |
|---|---|
| $`0,504,13104`$ | $`5040,6048`$ |
| $`0,2520,3024`$ | $`9576,14616`$ |
| $`0,12600,15120`$ | $`1008,10584`$ |

They cycle under Frobenius in the orbit plane and all three quadric sections are smooth. Thus there are no nodes imposing the tangent constraint above. This smoothness conclusion is unchanged by the diagonal residue scalings.

For each of these representative matrices the script reconstructs the Pfaffian and directly divides its discrepancy by the correcting quadric. The remainder is zero and the quartic has 17 nonzero terms. No translation is needed for these matrices. A Gröbner calculation of the quotient by their fifteen four-row Pfaffians gives Krull dimension zero and length 896, with Hilbert function

$$
(1,6,21,56,111,162,182,162,111,56,21,6,1).
$$

Thus the ideal has height six. These calculations apply to the specified representatives, and the height is invariant under invertible coordinate changes and row congruences. Adding multiples of a quadric to the entries can change this ideal.

## A smooth whole Pfaffian curve over the residue field

Smoothness of the quadric intersection concerns the threefold. For each representative the script also tests the whole curve section of the five-row Pfaffian locus. Let $`e_0,\ldots,e_5`$ be the standard basis of the row space. Use the hyperplane spanned by

$$
e_i+d(i+1)e_5,\qquad i=0,\ldots,4 .
$$

Its matrix restriction has entries $`M_{ij}+d(j+1)M_{i5}-d(i+1)M_{j5}`$. Cut by the five maximal Pfaffians of this restriction and by the quadric. The six-row Pfaffian vanishes on the curve by expansion in the adapted basis, so the curve lies on the reduced fourfold. At any point of the locus the restriction has rank two. Rank zero is excluded because then the six-row matrix would have rank at most two. On any skew pivot chart the rank condition therefore has three local equations, and the quadric gives a fourth.

For $`d=0,1`$, the homogeneous coordinate quotient has Krull dimension two and Hilbert numerator

$$
1,4,9,16,20,16,9,4,1
$$

over the denominator $`(1-z)^2`$. Thus the section has projective dimension one, degree 80 and arithmetic genus 241. It has local dimension one at every projective closed point by the four local equations. Adjoining all four-row minors of the Jacobian of the six equations cuts out its singular cone. The cone has dimension one for $`d=0`$ but dimension zero for $`d=1`$. Consequently the sheared hyperplane gives a **smooth whole curve on the reduced fourfold** even though the coordinate hyperplane gives a singular section. For the Jacobian computation Singular uses its built-in finite field of size $`5^6`$. The script checks that the field generator satisfies the same irreducible polynomial as the Python generator.

This is a positive geometric check in characteristic five. Changing only the auxiliary hyperplane cannot supply the missing motions of the underlying corrected matrix. A smooth residue curve does not guarantee a lifting family, nonzero trace or protected certificate.

Run the following from this directory, with Python 3.11, python-flint 0.9.0 and Singular.

~~~sh
python3 quadric.py
python3 height.py ../galois
~~~
