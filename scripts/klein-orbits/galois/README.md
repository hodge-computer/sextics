# Frobenius acting by a cyclic permutation with optional block exchange

For the [protected Klein fourfold](../../../data/klein-conjugate-invariant/instance.rec) we found a cycle of **three genuinely distinct diagonal orbits** of corrected Pfaffians in characteristic five. Frobenius permutes them transitively. Their normalized linearizations have full column rank. All three fail to lift, even allowing arbitrary ramification or a pencil parameter of positive valuation over five. The arithmetic is external to Lean.

## Precise search domain

Take $`F_t=F_0+tP`$ in characteristic zero, where $`F_0`$ comprises the pure blocks of the protected $`F_5`$. In characteristic five with $`t`$ reducing to zero, only the six fifth-linear terms survive. Consider

$$
\operatorname{Pf}(M)-F_t=qR,\qquad q=\sum q_i y_i,\quad y_i=X_iY_i,
$$

with nonzero $`q`$, and $`M`$ a skew matrix of quadrics whose row weights are $`(1,4,2,6,3,5)`$ modulo seven. The weight of an entry is the sum of its row weights. The characteristic-zero lifting conclusion assumes integrality of the matrix over a valuation ring above five, possibly after normalization. Scale $`q`$ to have integral coefficients with at least one unit. Then $`R`$ is integral by the coefficient Gauss norm or reduction modulo the maximal ideal.

The normalized tuple is $`p=(a,c,f,h,z)`$, comprising four triples and a scalar. Let $`G`$ be the image on these tuples of diagonal coordinate scalings preserving the reduced equation. Write $`\rho_s`$ for simultaneous rotation sending each triple $`(p_i)_i`$ to $`(p_{i+s})_i`$ with $`s=1,2`$. Let $`\sigma`$ exchange $`a,c`$ and send $`f_i,h_i`$ to $`h_{i+1},f_{i+2}`$, respectively. Both transformations fix $`z`$. We exhaust the equations

$$
p^5=g\,\pi p,\qquad g\in G,\qquad
               \pi=\rho_s\sigma^b,\quad b\in\{0,1\}.
$$

Orbits of lengths three and six in general need not satisfy any of these four conditions.

## Coefficient reduction

With cyclic $`j=i+1,k=i+2`$ define the directed matrix entries at positions $`(j,k),(3+j,3+k),(i,3+j),(i,3+k),(i,3+i)`$, respectively, by

$$
\begin{aligned}
 A_i&=u_i(X_jX_k+a_iY_j^2+b_iX_iY_k),\\
 B_i&=v_i(Y_jY_k+c_iX_j^2+d_iX_kY_i),\\
 C_i&=(X_k^2+e_iY_iY_k+f_iX_iY_j)/(u_iv_jc_j),\\
 D_i&=(Y_j^2+g_iX_jX_k+h_iX_iY_k)/(u_iv_ka_i),\\
 E_i&=L_i/(u_i v_i),\qquad L_i=\sum_l\ell_{il}y_l .
\end{aligned}
$$

These are the allowed terms. The six fifth-linear coefficients of 1 each come from a single matching, forcing $`u_i,v_i,a_i,c_i`$ to be units and the displayed leading coefficients in $`C_i,D_i`$. Put $`z=1/\prod_i u_iv_i`$. Determinant-one row and corresponding column scalings arrange $`u_0=z^{-1}`$ with all five other $`u,v`$ equal to 1. In fact if the desired multipliers on $`A_i,B_i`$ are $`\alpha_i,\beta_i`$ of combined product 1, the row scalars are $`r/\alpha_i,r^{-1}/\beta_i`$ for $`r^2=\prod_i\alpha_i`$. Swapping blocks of both variables and indices exchanges $`A_i,B_i`$, takes $`C_i,D_i`$ to the switched versions of $`-D_{i+1},-C_{i+2}`$, and preserves their coefficient ratios as prescribed by $`\sigma`$. A row sign compensates the sign of the Pfaffian under that permutation. The product defining $`z`$ is unchanged since each row scalar occurs twice.

Of the 66 sextic coefficient equations, 20 have no matched pair $`y_i`$. Besides the six leading equations, twelve mixed equations in the residue field give

$$
b_i=-a_i a_j/(c_k h_i),\quad d_j=-c_k c_j/(a_i f_i),\quad
 e_k=c_k h_i\prod c/(zf_i),\quad g_k=a_j f_j\prod a/(zh_i).
$$

The first two cross-multiplied equalities force $`f_i,h_i`$ nonzero. All thirteen tuple coordinates are units. The two remaining pure equations on $`(X_0X_1X_2)^2,(Y_0Y_1Y_2)^2`$ are the first search test. The formulas follow by the signed expansion in [`standard.py`](../reference/standard.py).

There are twelve weight-zero quartic monomials $`w`$ without a matched pair. For each, record the three coefficients of $`wy_i`$. The resulting $`12\times3`$ table has the form $`D\ell+B`$. Each entry involving some $`E_i`$ contributes to $`D`$, which is independent of the selected pair. The table must have all rows proportional to $`q`$, hence

$$
\operatorname{rank}[D\ B]\le\operatorname{rank}D+1.
$$

Every rank survivor has $`\operatorname{rank}D=3`$, verified independently in [`verify.py`](verify.py). In row echelon form the first three rows determine $`\ell`$ modulo adding multiples of $`q`$ to the three $`L_i`$. Such additions change the Pfaffian by a multiple of $`q`$ and can be absorbed in $`R`$. At rank four the last nonzero row fixes $`q`$ projectively. The ten remaining coefficients give a ternary cubic in the matched pairs. At rank four it must vanish identically on the line $`q=0`$, equivalently at four distinct points there. At rank three all outcomes belong to the previously found prime-field orbit.

## Exact enumeration of twists

For a primitive 126th root, the exponents of the six diagonal coordinate scalings preserving the reduced sextic are

$$
x=(u,25u,-5u),\qquad y=(v,25v,-5v).
$$

Indeed the six surviving monomials force these powers and $`126u=126v=0`$ in the additive exponent group. Their action on $`p`$ has exponents

$$
2y_j-x_j-x_k,\quad 2x_j-y_j-y_k,\quad
 x_i+y_j-2x_k,\quad x_i+y_k-2y_j,\quad -2\textstyle\sum_i(x_i+y_i).
$$

[`cosets.py`](cosets.py) computes the image $`G`$ of order 378. Replacing $`p`$ by $`d p`$ changes the twist by $`d^5/(\pi d)`$. The script enumerates the image and kernel of this map on $`G`$, chooses coset representatives, and then quotients each twist by the kernel. This treats the solvability of the reduced equations only. All $`126^2`$ coordinate changes are considered again for the lifting obstruction.

For the order $`n=3`$ or 6 of $`\pi`$, write $`m=5^n-1`$. Choose a primitive root $`\theta`$ of order $`126m`$ so that $`\theta^{126}`$ generates the finite field's unit group. Write the twist with exponents $`g_i`$ of $`\theta^m`$. For a permutation cycle of length $`l`$ starting at $`i`$, the first coordinate is $`\theta^k`$ where

$$
k=\frac{m}{5^l-1}
 \left(\sum_{j=0}^{l-1}5^{l-1-j}g_{\pi^j i}+126x\right),\qquad
             0\le x<5^l-1 .
$$

Indeed the next exponent is $`5k-mg_i`$, and the return equation gives precisely these solutions. The kernel of the twist map acts on the free exponents $`x`$ by translations. In order of cycles, restrict $`x`$ to the initial interval of length $`(5^l-1)/h`$, where $`h`$ is the number of distinct translations in this coordinate by elements fixing all earlier ones. This is a transversal since the translation subgroup is cyclic. The final stabilizer is verified trivial.

The [search script](zsearch.py) and [Laurent expansion](grading.py) extract a common power of $`\theta`$ in each pure equation, and one power per row and column of the rank matrix. The script explicitly checks every remaining term has exponent divisible by 126. Hence all remaining operations take place in the field of $`5^n`$ elements even if individual coordinates live in an extension. [`zrank.cpp`](zrank.cpp) uses a table of $`\log(1+\lambda^i)`$ computed in that field with $`\lambda=\theta^{126}`$, using $`m`$ as the sentinel for zero. Rank is Gaussian elimination with an early exit as soon as two extra pivots appear after the three $`D`$-columns.

| Rotation $`s`$ | Exchange $`b`$ | Twists | Representatives tested | Pure equations | Rank survivors | New after divisibility |
|---|---|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 945,685,504 | 37,678,888 | 19 | 0 |
| 1 | 1 | 6 | 976,437,504 | 39,054,792 | 19 | 0 |
| 2 | 0 | 2 | 945,685,504 | 37,678,888 | 91 | 3 |
| 2 | 1 | 18 | 976,437,504 | 39,054,792 | 91 | 3 |

There are 3,844,246,016 trials across these four overlapping cases. Every case contains the prime-field orbit. The last two cases give the same three additional orbits. There are no other survivors. The rank survivors are independently recomputed from the original signed matchings in [`verify.py`](verify.py), including the cubic divisibility test. For orbit recognition the code takes the minimum tuple of exponent residues over all 378 diagonal images.

## The new solutions and the obstruction to lifting

Let $`\lambda`$ be the primitive root used by FLINT in the field defined by

$$
x^6+x^4+4x^3+x^2+2=0
$$

over the field of five elements. The first new tuple has logarithms to base $`\lambda`$

$$
(252,6300,1260,\ 252,6300,1260,\ 6363,2835,8379,\ 8379,6363,2835,\ 0),
 \qquad \log q=(0,504,13104).
$$

The other two are its Frobenius conjugates up to diagonal scaling. Run [`verify.py`](verify.py) to print all three representatives. Frobenius cyclically permutes three distinct $`G`$-orbits, so these give $`3\cdot378=1134`$ distinct normalized tuples. The matrix and quartic coefficients are reconstructed by [`lift.py`](lift.py), which independently checks the full sextic equation.

At each representative, fix the five normalized unit entries and the three $`y_0`$ coefficients in $`E_i`$ by the gauges above. This works over the valuation ring since $`q_0=1`$ after scaling. Normalize the latter coefficient of $`q`$ as well. There are now $`45-5-3=37`$ raw matrix coordinates, eighteen quartic coordinates, and two quadratic coordinates. The resulting $`66\times57`$ Jacobian $`J`$ of the equation, up to column signs, has rank 57 over the residue field in each of the three cases. There is no first-order motion in this normalized system.

To test actual lifts, lift the residue coefficients by the indicated monic polynomial over the integers modulo 25. Its reduction is irreducible and separable, so this models the unramified extension modulo 25. For fixed lifted representatives $`M_*,q_*,R_*`$ define

$$
V=\big(\operatorname{Pf}(M_*)-q_* R_*-F_5\big)/5\bmod5.
$$

For a diagonal coordinate transformation $`g`$, lift its entries to roots of unity of the same orders. These preserve the six surviving terms exactly. Thus replacing $`F_5`$ by $`F_5(gX,gY)`$ changes $`V`$ by adding $`(F_5)_m(1-g^m)/5`$ at each remaining monomial $`m`$. Write $`V_g`$ for the changed vector and $`W_g=-P(gX,gY)\bmod5`$ for the negative mixed direction.

The script constructs two rows annihilating $`J`$ and directly verifies that the $`2\times2`$ projection of $`[V_g\ W_g]`$ has nonzero determinant for every one of the 15,876 diagonal choices, separately for each representative. The first row already gives a nonzero value on $`V_g`$. Thus $`[J\ V_g\ W_g]`$ has rank 59. The same holds after replacing $`V_g`$ by $`V_g-W_g`$.

Suppose a lift specialized to one of these tuples after applying a diagonal coordinate change. Pass to a further finite extension to make all gauges and roots available. Let $`\Delta`$ be the deviation of its normalized coordinates from the chosen lifts. In the exact equation for $`F_t(gX,gY)`$ the constant discrepancy has the form
$`5(\widetilde V_g-\widetilde W_g)+t\widetilde W_g`$,
where the tildes reduce to the indicated vectors. Assume $`t`$ has positive valuation. Divide by an element of valuation
$`\min\{\nu(5),\nu(t),\nu(\Delta)\}`$
and reduce. Higher-order terms in $`\Delta`$ disappear. At least one surviving coefficient is nonzero, contradicting independence of the 59 columns. This allows arbitrary ramification and includes $`t=5`$.

## Replay

Run with Python 3.11, python-flint 0.9.0, assertions enabled and a C++17 compiler. The first command regenerates the four raw logs in temporary directories and compares their candidate lines and counts. The last two commands independently check the survivors and lifts against the supplied files.

~~~sh
python3 zsearch.py
python3 verify.py
python3 lift.py
~~~

This result concerns integral presentations with the indicated order-seven row symmetry and diagonal correction, in the specified Frobenius classes. It does not supply a correspondence or a Hodge certificate. Other residue orbits, presentations with poles, different correcting weights and less symmetric constructions remain open.

The [full differential calculation](../tangent/rigidity.md) separately removes the symmetry restriction on perturbations of these residue representatives. The [whole-section argument](../wide/universal.md) extends that nonlifting conclusion to flat embedded lifts.
