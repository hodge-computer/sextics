# Six nonstable Frobenius orbits in the rank-two pure stratum

The preceding [rank calculation](rank.md) treats the table $`[D\ B]`$ of one-pair coefficients. Here impose the additional condition that **all six columns restricted to the six pure quartic rows have rank two**. This is a closed boundary stratum, since the two unit pivots force rank at least two. We exclude it over the entire algebraic closure of the residue field. The unrestricted cases remain open.

## Coordinate reduction

Continue with the rescalings and pivots of the rank calculation. The nine remaining invertible characters in row order in `coeff` are denoted by $`a,b,c,x,y,z,f,g,h`$ in this note. These are quotient coordinates and differ from the original 13 units. Write $`X=[d\ C]`$ for the four residual columns, numbered from zero, keeping the original row numbers. The following three entries or differences must vanish.

$$
X_{9,1}=1-ay,\qquad X_{10,3}=1-c/y,\qquad
 X_{5,2}-X_{11,2}=-1+(acz)^{-1}.
$$

Thus $`a=1/y,\ c=y,\ z=1`$. After substitution rows 0, 3, 9 and 10 vanish, and rows 5 and 11 coincide. Impose the vanishing of row 5, the two pure coefficient equations and all three-row minors of the four-column residual table on rows $`1,2,4,6,7,8`$. This last condition imposes rank at most four on the original table.

After clearing monomial units, adjoin $`s b x y f g h=1`$. The dimension of the quotient algebra in these seven variables over $`\mathbf F_5`$ is **141** by a Gröbner calculation. A lexicographic basis yields an equation in $`s`$ of degree 141 and six expressions for $`h,g,f,y,x,b`$ in terms of $`s`$. The univariate equation is squarefree with factor degrees $`3,3,12,41,41,41`$. The script verifies the saturation equation, pure equations, pure rank and full table rank directly in each corresponding field. Thus the resulting distinct solutions already fill the dimension of the finite algebra. Each is an orbit in the monomial quotient coordinates. The degree count has no a priori search bound on the residue field.

## Testing the correction cubic

One orbit of length three has rank two for $`D`$, contradicting the necessary condition proved in [`rank.md`](rank.md). On the other five orbits the first three columns have rank three and the full table has rank four. The last pivot row determines the projective correction $`q`$.

For clarity let $`c_j`$ now denote the six Laurent **column scales** in the code, distinct from the single character $`c`$ above. If the original three diagonal products are $`Y_j=X_j^{\rm orig} Y_j^{\rm orig}`$, write $`T_j=c_{3+j}Y_j`$. Then the rescaled opposite entries are linear forms

$$
L'_i=c_i L_i=\sum_j\ell'_{ij}T_j.
$$

This convention follows from dividing the original table entries by the row scale and the corresponding column scale. Negating the right block of the first three rows in the reduced row echelon form gives a representative for $`\ell'`$. Changing it by adding multiples of $`q`$ to the $`L'_i`$ changes the Pfaffian only by a multiple of $`q`$.

It remains to evaluate the fully matched part $`H(T)`$ of the discrepancy. The residue target has no such monomials. To avoid counting an opposite entry more than once, the script enumerates its monomials using only its placeholder $`Y_0`$, then replaces the whole placeholder by $`L'_i/c_i`$. For each remaining matched pair $`Y_j`$ substitute $`T_j/c_{3+j}`$. The resulting 51 terms have a common Laurent prefactor up to multiplication by integral monomials in the 13 quotient characters. The script checks this by the same exponent matrix as before, subtracting the exponent of the first term. Dropping that invertible common factor preserves divisibility. Finally substitute for $`T_0`$ on $`q=0`$, since the leading coefficient of the correction is nonzero on all five orbits.

Every one of the four coefficients of the resulting binary cubic is nonzero in each of these five fields. Thus all 138 of these candidate points fail divisibility, independently of scalar extensions. Together with the other three points, **none** of the 141 candidates gives a residue presentation, so lifting and detection cannot arise from this stratum.

## Verification

Run `PYTHONPATH=../reference python3 cubic.py` in the same setting as `rank.py`. The script uses only Python, python-flint and Singular, regenerating both the finite algebra and the splitting tests. This is an external exact algebra calculation.
