# A local obstruction at five for the corrected quadratic Pfaffian

We work at the protected integer parameter $`t=5`$. Use the distinct order-seven row weights and notation in `standard.md`. For convenience change the sign of the arbitrary correction and write

$$
\operatorname{Pf}(M)-F_5=qR,\qquad q\in\operatorname{span}\{y_0,y_1,y_2\},\quad y_i=X_iY_i .
$$

Take $`q\ne0`$. This includes exact Pfaffians by setting $`R=0`$. The quartic $`R`$ has weight zero, since multiplication by $`q`$ is injective.

**Result.** There is no such representation with integral matrix coefficients at a place above 5 and normalized residue parameters $`a_i,c_i,f_i,h_i,z`$ in $`\mathbf F_5`$. The same exclusion holds if those reduced parameters can be brought to the prime field by a diagonal coordinate change preserving the reduced sextic. There is no restriction on the ramification index. This leaves open other residue solutions, nonintegral presentations, and more general correspondences.

## Reduction over the algebraic closure

Let the coefficient field be a finite extension of $`\mathbf Q_5`$. We may pass to further finite extensions. Scale $`q`$ to be integral with at least one unit coefficient. Then $`R`$ is integral by multiplicativity of the coefficient Gauss norm. Each pure fifth-power times linear coefficient equals 1 and arises from a unique matching. Integrality makes each factor of such a product a unit. This justifies the unit normalizations $`u_i,v_i,a_i,c_i`$ of `standard.md` over the valuation ring.

By a diagonal row and column congruence of determinant 1 we can arrange $`u_0=z^{-1}`$, $`u_1=u_2=v_0=v_1=v_2=1`$. Indeed choose unit multipliers $`\alpha_i,\beta_i`$ for the three $`A_i`$ and three $`B_i`$ with $`\prod_i\alpha_i\beta_i=1`$. For $`P^2=\prod_i\alpha_i`$ the row factors $`P/\alpha_i,P^{-1}/\beta_i`$ do the job. The ratios defining $`a_i,c_i,f_i,h_i`$ and the parameter $`z`$ are unchanged.

Modulo five the six pure fifth-power terms are all that remain in $`F_5`$. The twelve mixed compulsory equations of `standard.md` now give

$$
b_i=-\frac{a_i a_j}{c_kh_i},\quad d_j=-\frac{c_k c_j}{a_if_i},\quad
 e_k=\frac{c_kh_i}{Zf_i},\quad g_k=\frac{a_jf_j}{Wh_i}.
$$

Here $`j=i+1,k=i+2`$ cyclically, $`Z=z/\prod_i c_i,\ W=z/\prod_i a_i`$. In particular $`f_i,h_i`$ must all be units, by the first two equations before division. Only 13 nonzero parameters $`a_i,c_i,f_i,h_i,z`$ remain outside the three $`E_i`$. Two compulsory equations, from $`(X_0X_1X_2)^2,(Y_0Y_1Y_2)^2`$, must still be imposed.

For each of the 12 invariant quartic monomials $`w`$ without a matched pair $`y_i`$, tabulate the coefficients of $`wy_0,wy_1,wy_2`$. These are exactly the sextics having one matched pair. Write $`L_i=\sum_l\ell_{il}y_l`$. The resulting $`12\times3`$ table of $`\operatorname{Pf}(M)-F_5`$ modulo five is

$$
D\ell+B .
$$

A term involving an $`E_i`$ is linear in the entries of $`\ell`$ here, with coefficients $`D_{wi}`$ independent of the chosen $`y_l`$. All terms without an $`E_i`$ give $`B`$. Each row must be a multiple of $`q`$, hence $`\operatorname{rank}[D\ B]\le\operatorname{rank}D+1`$. Adding a multiple of $`q`$ to any of the three $`E_i`$ only changes $`R`$. Conversely, when $`D`$ has rank 3, the first three rows of the reduced row echelon form fix $`\ell`$ modulo those multiples by negating the last block. If the full rank is 4, the remaining nonzero row determines $`q`$ up to scalar. If the full rank is 3, there is no constraint on $`q`$ from this table.

The only remaining invariant sextics are cubics in $`y_0,y_1,y_2`$. Indeed a sextic with two matched pairs leaves a weight-zero quadric, necessarily another matched pair. Subtracting the already divisible terms reduces the last check to divisibility of this ternary cubic $`H`$ by $`q`$ in the polynomial ring on $`y_0,y_1,y_2`$. This is necessary even in the ambient six-variable ring, by taking the component of $`R`$ with each $`X_i`$ exponent equal to the corresponding $`Y_i`$ exponent. It is also sufficient.

## Exhaustion of prime-field parameters

`good.py` regenerates the signed-matching coefficient table from `standard.py`, then compiles `filter.cpp` to check the two compulsory coefficients and the matrix ranks. It independently recalculates each surviving matrix and its cubic with FLINT. The encoding $`j`$ lists the 12 units $`a_0,\dots,a_2,c_0,\dots,c_2,f_0,\dots,f_2,h_0,\dots,h_2`$ as one plus the base-four digits from least significant first.

| Test | Number of tuples |
|---|---:|
| All 13 units | 67,108,864 |
| Both remaining compulsory coefficients | 2,664,448 |
| Rank bound | 20 |
| Cubic divisibility | 2 |

Every rank survivor has $`\operatorname{rank}D=3`$. For 18, the rank of the full matrix is 4 and $`H\bmod q\ne0`$. For the remaining two its rank is 3 and $`H=cQ^3,\ Q=y_0+y_1+y_2`$. Thus $`q=Q`$ up to scalar, even over the algebraic closure. The tuples $`(j,z,c)`$ are $`(5593770,3,3)`$ and $`(11184810,3,2)`$. The calculation allows $`q,\ell`$ a priori over any residue extension.

## Obstruction after arbitrary ramification

Choose the residue representative just obtained for $`M`$ and lift its raw coefficients to integers $`0,\ldots,4`$ to obtain $`M_0`$. Use the gauge above and fix the coefficients of $`y_0`$ in all three $`E_i`$ equal to those in $`M_0`$, by adding multiples of $`q`$. Normalize

$$
q=Q+v,\qquad v=v_1 y_1+v_2 y_2,\qquad
 M=M_0+\Delta,\qquad R=c(Q^2-Qv+v^2)+\sigma.
$$

All coefficients of $`v,\Delta,\sigma`$ reduce to zero. Write $`5V=\operatorname{Pf}(M_0)-F_5-cQ^3`$ over the integers. The equation becomes

$$
0=5V+D\operatorname{Pf}_{M_0}(\Delta)-Q\sigma-cv^3+
 O(\Delta^2)-v\sigma .
$$

In the 66 invariant sextic coefficients, let $`J`$ have as columns the derivatives in the 37 free raw matrix coefficients (45 minus five unit normalizations and three fixed $`E_i`$ coefficients), followed by the 18 columns of multiplication by $`Q`$ on invariant quartics. Let $`C`$ consist of $`y_1^3,y_1^2y_2,y_1y_2^2,y_2^3`$. For both residue matrices, modulo five, `good.py` obtains

$$
\operatorname{rank}J=55,\quad\operatorname{rank}[J\ C]=59.
$$

The class of $`V`$ modulo $`J`$ lies in the image of $`C`$ with coordinates $`(4,2,0,1)`$ and $`(1,3,0,4)`$, respectively.

Normalize $`\nu(5)=1`$, take the minimum valuation of coefficients of a vector, and take $`\nu(0)=+\infty`$. Set

$$
m=\min\{1,\nu(\Delta),\nu(\sigma),3\nu(v)\}.
$$

The last two error terms have strictly greater valuation. If $`m<1`$, the leading term yields a nonzero kernel vector of $`[J\ C]`$, which is impossible. If $`m=1`$, the class of $`V`$ must be a scalar multiple of a binary cube, possibly zero. Both computed vectors have nonzero endpoints but zero third coefficient. This is impossible in characteristic five, even after extension of the residue field.

## All diagonal translates

A diagonal scaling preserving the reduced sextic has the form

$$
(u,u^{25},u^{-5},w,w^{25},w^{-5}),\qquad u^{126}=w^{126}=1 ,
$$

by equating the six coefficients of the fifth-power times linear terms. A common scalar can be removed from projective symmetries. This symmetry group is finite. All its elements occur in $`\mathbf F_{5^6}`$. Each has a lift to roots of unity of the same orders in characteristic zero because $`5\nmid126`$. Apply such a change of variables to bring the reduced presentation back to a prime-field tuple. It preserves the six pure fifth-power terms exactly and keeps the correction diagonal. The transformed target is $`F_5(gX,gY)`$, so only $`V`$ changes in the obstruction. The new vector has entries

$$
(V_g)_s=V_s+\frac{(F_5)_s}{5}(1-g^s)
$$

for monomials $`s`$ other than the six fixed terms, where $`g^s`$ is the monomial's scaling factor.

`orbit.py` constructs an $`11\times66`$ matrix annihilating $`J`$, of rank 11, taking $`C`$ to the first four coordinate vectors. For each of the two residue matrices 14,112 of the 15,876 choices have a nonzero last-seven component of the transformed vector. The remaining 1,764 have first four components $`(a,b,c',d)`$ violating at least one of

$$
b^2=3ac',\qquad (c')^2=3bd,\qquad bc'=9ad.
$$

These equations are necessary for a scalar multiple of a binary cube. Thus no translate lifts.

## Replay and scope

Run `python3 standard.py`, `python3 good.py` and `python3 orbit.py` with assertions enabled, Python 3.11, python-flint 0.9.0 and a C++17 compiler (`CXX` or `c++`). These are external arithmetic checks with mathematical deductions as above. They do not furnish the protected Hodge certificate or classify all residue solutions over $`\overline{\mathbf F}_5`$.
