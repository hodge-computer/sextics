# Directional resultants for cubic surfaces

[`DirectionalResultant.lean`](DirectionalResultant.lean) implements the [directional resultant](../../../../../docs/04-explicit-constructions.md#a-directional-resultant) for a linear form \(L\), a conic with Hessian \(Q\), and a cubic \(C(y)=\sum_i y_i^2\cdot(By)_i\). This covers cubics with no square-free term. The source may have degree at most two with diagonal quadratic part.

Let \(J\) be the matrix of cross product with \(L\) and put \(P=J\cdot Q\cdot J^t\). Generically the conic cuts \(L=0\) in two points \(u,v\) scaled so that \(2P=u\cdot v^t+v\cdot u^t\). For example, take \(L=y_3\) and restrict the conic to \(a y_1^2+b y_1 y_2+c y_2^2\). The upper block of \(P\) has rows \((2c,-b)\) and \((-b,2a)\). For the roots \(z_1,z_2\) of \(a+bz+cz^2\), take \(u=(1,z_1,0)\) and \(v=2c\cdot(1,z_2,0)\). Thus \(C(u)\cdot C(v)\) is eight times the binary resultant. A determinant-one change of coordinates and polynomiality give the formula for arbitrary \(L\).

To compute this product without finding the roots, pair the \((i,j)\) and \((j,i)\) summands. With \(D=B\cdot P\) and \(E=D\cdot B^t\), expansion gives
\[
C(u)\cdot C(v)=
\sum_{i,j}\big(
(2P_{ij}^2-P_{ii}\cdot P_{jj})\cdot E_{ij}
+2P_{ij}\cdot(D_{ij}\cdot D_{ji}-D_{ii}\cdot D_{jj})
\big).
\]

`CubicResultant.Cubic.variation` evaluates the same formula to first order after adding \(\epsilon\cdot y_i\) times the source. The [broken contact](../../../../../data/quadric-contact-broken/solution.md) and [pole-two holdout](../../../../../data/holdout-q2/solution.md) applications generate their candidates this way. Both check the resulting identities in the kernel independently of the generator.
