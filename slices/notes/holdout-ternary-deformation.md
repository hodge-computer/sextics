On this [section](../holdout-ternary-deformation.json) the \(X_i\) are real and \(Y_j=i\cdot r_j\) with \(r_j\) real. One factor of the clearing polynomial vanishes precisely where \(r_0=r_2=0\). Another cuts the surface by
\[
 6X_0^5+\frac{5X_0^4X_1+X_2^5}{14}
       -3r_0r_1X_0^2X_1=0 .
\]
The remaining factor is a norm of three weighted resultants. The viewer cannot yet trace the full norm, so the divisor switch is disabled.

## The denominator on this section

Use the [common calculation for the two holdouts](holdout.md) with \(\delta=1/14\). With \(B=Y_0^6+Y_2^6\), \(F_0=\partial_{X_0}F\) and \(R_\lambda\) the resultant for paths with fixed \(X_0\), the clearing polynomial is
\[
 N=\prod_{\lambda^3=B}R_\lambda,\qquad D=B^2\cdot F_0^2\cdot N^{10}.
\]
Here \(B=-r_0^6-r_2^6\) and \(F_0\) is the polynomial above. Conjugation permutes the sheets and negates the three \(Y_j\). In the path equations this is absorbed by negating both coefficients of the moving \(P/T\) coordinate. The corresponding resultant exponents are \(180\) and \(90\), both even, so \(N\) is real on this section.

## Relation to the proof

In the [solution](../../data/holdout-ternary-deformation/solution.md) choose a path whose first coordinate goes from \(X_0\) to zero. The resultant tests escape to infinity for the equations with first slope one. The same pole bound holds for the normalized trace of any one orbit of these paths. Taking the first partial as normal gives a single pole reduction, and \(D\) clears the resulting field. The degree is \(44{,}302\). The final homogenization changes only multiplicities, so one can test \(B\cdot F_0\cdot N=0\), of degree \(4439\). The common calculation gives the explicit equations, the pole estimate and a nonvanishing test for this deformation.

The deformation is due to `hodgepodgeconjecture`, using the Fermat cover of `fqlx`. The clearing calculation was prepared for `benediamond` with OpenAI Codex assistance.
