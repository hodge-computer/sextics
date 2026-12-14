# Exhaustive seven-row projection for the second Frobenius iterate

This is a finite-field screening step for the thirteen-unit Laurent system of the diagonal order-seven Pfaffian problem. It tests *all* assignments of order dividing 24 to the nine characters below. It allows the underlying thirteen units to lie outside the field of 25 elements.

## Why nine characters suffice for this step

Write $`p=(a_0,a_1,a_2,c_0,c_1,c_2,f_0,f_1,f_2,h_0,h_1,h_2,z)`$ for the residue tuple, and $`G`$ for the group of 378 diagonal translations induced by the scalings of the two coordinate triples preserving the six pure fifth-linear terms. If $`[p^{25}]=[p]`$, then $`p^{24}\in G`$. Hence for every $`G`$-invariant Laurent monomial $`p^d`$,

$$
(p^d)^{24}=1.
$$

This applies also to tuples whose orbits are interchanged by fifth power. Here $`[p]`$ means an orbit under $`G`$, and powering is coordinatewise.

Use the Laurent table $`[D\ B]`$ of the twelve quartic rows, with $`D`$ the three coefficients of the opposite entries and $`B`$ the three constant columns. The source `model.py` expands all 15 signed Pfaffian matchings and uses the previous compulsory coefficient normalization. For each weight-zero quartic $`w`$ containing no $`X_iY_i`$, the row comprises the coefficients at $`wX_iY_i`$ for $`0\le i<3`$. Terms from an opposite entry give $`D\ell`$, with $`\ell`$ its arbitrary $`3\times3`$ coefficient array. Every row of $`D\ell+B`$ is proportional to the correcting quadric. Therefore the full table has rank at most $`\operatorname{rank}D+1\le4`$.

Index all rows and columns from zero, ordering the quartics lexicographically by their sorted variable-index tuples. Take the rows $`0,1,2,3,4,5,11`$, corresponding to $`0001,0024,0115,0222,0455,1112,4445`$, and columns $`0,1,2,4,5`$. Call this submatrix $`N`$. Its rank must be at most four. The other constraint for this sieve is the pure coefficient at $`(X_0X_1X_2)^2`$.

For every nonzero cell of $`N`$, keep its list of signed Laurent exponents. Choose row and column offsets $`\ell_i,r_j\in\mathbf Z^{13}`$, starting with $`\ell_0=0`$. Each time one offset is known and one unknown at a nonempty cell, the first exponent $`d`$ in that cell prescribes the unknown by $`\ell_i+r_j=d`$. The script chooses the eligible cell with fewest terms, then lexicographically by indices. Replace every exponent $`d`$ in cell $`ij`$ with $`d-\ell_i-r_j`$. This divides rows and columns by nonzero monomials and preserves rank, even when the original scalings do not belong to the field of 25 elements.

The resulting lattice has basis the nine rows of `H.txt`, denoted $`H`$. The script verifies the following by exact integer arithmetic.

* $`H`$ has rank nine. Its rows pair to zero modulo 126 with the exponents of the two diagonal generators, so every basis character is $`G`$-invariant.
* Each adjusted exponent is an integral combination $`uH`$. The list of all such $`u`$ has row Hermite normal form with nonzero part the identity, proving that these adjusted exponents generate the stated lattice.
* Subtracting the first pure exponent from each pure exponent puts them in the same lattice.

Fix $`r^2=2`$ over $`\mathbf F_5`$. The generator $`\lambda=2+r`$ of $`\mathbf F_{25}^\times`$ is checked to have order 24. Denote by $`h`$ the nine logarithms of the basis characters to this base, as a column modulo 24. Every eligible tuple yields such a column. The sieve does not presume that every column extends to a solution of the full equations.

## Exact change of coordinates and pure coefficient

Use $`h=T v`$ where $`T`$ is `transform.txt`. Its determinant is a unit in the integers, so this is bijective also modulo 24. A Laurent term with adjusted exponent $`uH`$ has logarithm $`uTv`$. Write the nine field elements with exponents $`v`$ as

$$
P_0,P_1,P_2,P_3,a,b,c,k,x.
$$

These lowercase letters are local variables for the sieve. The script verifies directly from the original signed matching expansion that the five pure coefficients in insertion order are $`1,1,-1,1,-1`$ and that the last four ratios of monomials to the first have transformed exponents the first four coordinate vectors. Thus

$$
P_3=1+P_0-P_1+P_2 .
$$

Enumerate all three initial nonzero values and keep only nonzero right sides. Exactly 13,271 choices remain. Each is processed in one of six disjoint parts, assigned by its index modulo six. The five other variables each range over all 24 nonzero values.

## An exact quadratic filter for the rank condition

Work now in the seven-row, five-column numbering. Multiply rows 1, 2, 3 by $`a`$, multiply row 2 also by $`k`$, and divide columns 1 and 4 by $`a`$. All factors are units. Write $`Z`$ for the resulting matrix. The script verifies that rows 0, 3 in columns 0, 1 form the identity matrix. Consequently rank at most four is equivalent to rank at most two for the five three-entry rows

$$
R_i=(Z_{ij}-Z_{i0}Z_{0j}-Z_{i1}Z_{3j})_{j=2,3,4},
               \qquad i=5,1,2,6,4.
$$

There is no assumption about a third pivot or the rank of the full $`D`$ block.

In the first three rows of this list, the variable $`x`$ appears only as follows, directly checked from the exponents.

$$
R_5=(d_5,v_5,w_5),\quad
 R_1=(d_1,v_1,w_1+g x),\quad
 R_2=(d_2,v_2+j x,w_2).
$$

The two coefficients $`g,j`$ are single signed monomials in the pure ratios. All the $`d_i,v_i,w_i`$ here are independent of $`x`$. The code groups evaluations depending only on $`a,b`$ or only on $`c,k`$, with those dependencies checked in the generator. Set

$$
U=d_5v_1-v_5d_1,\quad V=d_5w_1-w_5d_1,\quad W=v_5w_1-w_5v_1.
$$

The determinant of these three rows is

$$
(Uw_2-Vv_2+Wd_2)
 +(g v_5d_2 - Vj - d_5gv_2)x - d_5g j x^2.
$$

The lookup table is constructed by evaluating every polynomial of degree at most two at each of the 24 nonzero values. This includes the identically zero polynomial, for which all 24 values are retained. Every root is also verified directly by a scalar triple product of the three rows.

If there is a nonzero cross product among the first three rows, it is a normal to their plane. The fourth row must pair to zero with this normal. If all first three rows together have rank at most one, freely add the fourth row and seek a nonzero cross product with it. In either case the fifth row is accepted exactly when it pairs to zero with the resulting normal, allowing the normal to remain zero when the preceding rows span at most a line. This is equivalent to rank at most two in all cases.

## Counts and validation

| Stage | Assignments |
|---|---:|
| All 9 logarithms | 2,641,807,540,224 |
| Pure coefficient zero | 105,671,983,104 |
| First three residual rows dependent | 4,395,948,022 |
| First four residual rows have rank at most two | 183,174,902 |
| All five residual rows have rank at most two | 7,319,181 |

Every emitted tuple is converted back to $`h`$. A second routine evaluates the full signed pure coefficient and the 35 original cells after the spanning-tree rescaling directly in these nine logarithms. It checks the pure equation and rank by independent Gaussian elimination before writing. Thus the output consists exactly of the projected assignments passing the stated two tests. It still requires the join with the other projections and the remaining equations.

Run `python3 sieve.py OUTPUT --jobs 6` with Python 3.11, python-flint 0.9.0, assertions enabled and a C++17 compiler. Smaller job counts produce the same six files. Each output file `hits0.bin` through `hits5.bin` is a sequence of nine-byte records in the row order of $`H`$, with exponents from 0 through 23. The script validates counts and SHA-256 digests against `counts.txt` and `digests.txt`. The “pure” column in each log line is the shared number of distinct pure quadruples before partitioning. The three rank counts are disjoint across parts and are summed above.
