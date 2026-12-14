# A rank restriction over the algebraic closure of the residue field

Work in the normalized integral diagonal-correction chart at five. Use the notation of the local obstruction calculation, in particular the 13 units $`a_i,c_i,f_i,h_i,z`$. Let $`D`$ and $`B`$ be the $`12\times3`$ coefficient tables for quartic monomials of weight zero without matched pairs. Thus, varying the three opposite entries by a coefficient matrix $`\ell`$, the table of sextics with one matched pair is $`D\ell+B`$. Divisibility by a diagonal quadric requires

$$
\mathrm{rank}[D\ B]\le \mathrm{rank}(D)+1.
$$

Write $`D_{\mathrm{pure}}`$ for the six rows with quartic monomials entirely in one block.

**Over every extension of the residue field, $`D`$ must have rank three. Moreover, if $`[D\ B]`$ has rank three, then $`D_{\mathrm{pure}}`$ must already have rank three.** These conditions apply to all the Frobenius orbit lengths at once. They only require the two pure coefficient equations and the rank bound, before testing the remaining ternary cubic. In particular if a valid presentation has rank two in $`D_{\mathrm{pure}}`$, the full table has rank four and the correction line is uniquely determined by its quotient modulo the three columns of $`D`$.

## Verification

The companion script `rank.py` imports the signed matching expansion in `standard.py`. It substitutes the compulsory 12 coefficient formulas in the local obstruction calculation, working throughout with Laurent polynomials in the 13 units. The six column and twelve row scalings are Laurent monomials, so they preserve the ranks in question. The script also divides each pure equation by one of its monomials.

For a compact polynomial system use the 13 monomial characters with exponent rows given in `coeff`. Their exponent matrix has determinant of absolute value 378. Each exponent remaining in the rescaled tables and pure equations is an integer combination of those rows, checked by solving for it and checking integrality. Consequently every tuple of original units gives values of the new units satisfying all transformed equations. Only this direction is needed.

Number rows starting at zero in lexicographic order of the quartic monomials, using the variable order of the protected instance. In the rescaled first three columns the six pure rows are exactly

$$
\begin{array}{c|rrr}
 0&1&0&1\\
 3&0&1&1\\
 5&u&1&0\\
 9&1&0&v\\
 10&0&w&1\\
 11&t&1&0
 \end{array}
$$

where $`u,v,w,t`$ are the last four characters. The first two rows are independent. If $`D_{\mathrm{pure}}`$ has rank two, the last four rows force $`(u,v,w,t)=(-1,1,1,-1)`$. Only nine units remain.

Use the two pivot rows to clear the first two columns from the other rows. Negate the residual third column and denote the resulting four-column table on the remaining rows by $`[d\ C]`$. The first column is $`d=D_0+D_1-D_2`$ for the three rescaled columns. Now

$$
\mathrm{rank}(D)=2+\mathrm{rank}(d),\qquad
 \mathrm{rank}[D\ B]=2+\mathrm{rank}[d\ C].
$$

* If $`D`$ has rank two, impose $`d=0`$, both pure equations, and all two-row, two-column minors of $`C`$. There are 143 nonzero equations.
* If $`D_{\mathrm{pure}}`$ has rank two and the full table has rank at most three, impose both pure equations and all two-row, two-column minors of $`[d\ C]`$. There are 266 nonzero equations.

For each system remove Laurent units from the individual equations and adjoin a variable times the product of the nine units minus one. Singular gives the reduced Gröbner basis $`\{1\}`$ in both cases over the prime field. The unit identities persist over the algebraic closure. These are exact external algebra calculations, independent of any bound on extension degree. They leave the other rank cases open.

From this directory run `PYTHONPATH=../reference python3 rank.py` with assertions enabled, python-flint 0.9.0 and Singular.
