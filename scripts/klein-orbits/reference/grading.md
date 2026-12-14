# The torus calculation and Frobenius-stable residue orbits

Continue with the normalized 13-unit tuple $`p=(a,c,f,h,z)`$ of `good.md` in characteristic five. Let $`G`$ be the image on this tuple of the diagonal coordinate changes preserving the reduced sextic.

**Result.** Exactly one Frobenius-stable $`G`$-orbit of tuples admits a corrected Pfaffian in the residue field. Its 378 tuples give no lift at $`t=5`$, even after arbitrary ramification. Frobenius here is coordinatewise fifth power, and stability refers to the orbit of the 13-unit tuple. This leaves other orbits and presentations with poles untreated.

## Computing the group

Use a primitive 126th root of unity to write the six coordinate scalings by their exponents modulo 126,

$$
x=(u,25u,-5u),\qquad y=(v,25v,-5v).
$$

Taking the ratios of the relevant matrix coefficients gives the action on the 13 parameters by componentwise multiplication by roots of unity with exponents

$$
2y_j-x_j-x_k,\quad 2x_j-y_j-y_k,\quad
 x_i+y_j-2x_k,\quad x_i+y_k-2y_j,\quad -2\textstyle\sum_i(x_i+y_i),
$$

respectively, with the first four expressions indexed by $`i`$ and $`j=i+1,\ k=i+2`$. Direct enumeration gives $`|G|=378,\ |G^4|=189`$, where $`G^4`$ is the subgroup of fourth powers. The sign $`s`$ from $`Y\mapsto -Y`$ negates $`f,h`$ and fixes the other parameters. It represents the other coset of $`G^4`$.

## No further diagonal grading of the coefficient tables

In the Laurent ring on 13 variables, impose that the two pure equations are each homogeneous under diagonal translation. Also require each nonzero entry of the matrix $`[D\ B]`$ in `good.md` to be homogeneous, allowing a separate scaling for each entry. Each constraint on a Laurent polynomial requires the characters attached to its exponents to agree, hence each exponent difference must evaluate to 1. After combining like terms modulo five, `grading.py` produces 98 differences. Their integer lattice has rank 13 and Smith factors $`1^{11},3,126`$. Consequently the subgroup satisfying these constraints has exactly 378 elements over the algebraic closure. Both generators of the coordinate action satisfy all constraints, so the subgroup is exactly $`G`$. The script verifies the same result with row and column scalings imposed, up to the trivial simultaneous inverse scalings of all rows and all columns. This test concerns homogeneity of the actual table entries. It does not rule out other symmetries of the underlying equations.

There is a partial reduction. The eight differences of the pure equations alone have rank 8 and Smith factors $`1^7,2`$ inside the lattice of $`G`$-invariant characters. Indeed the full lattice above is the invariant lattice, by containment and index 378. Dividing the two pure equations by a respective term gives two affine linear equations, each in four independent ratio characters. For a fixed tuple of eight nonzero ratios, the fibers on the quotient torus consist of two copies of a five-dimensional torus, by the stated Smith form. The rank conditions still constrain those fibers.

## The two Frobenius cases

An orbit is Frobenius-stable exactly when $`p^5=g p`$ for some $`g\in G`$. Replacing $`p`$ by $`d p`$ for $`d\in G`$ replaces $`g`$ by $`d^4g`$. Thus it suffices to use $`g=1`$ or $`g=s`$. The coordinate changes preserve solvability of the residue problem. For lifts they can change the target above the residue field, which is why `orbit.py` tests all lifted changes separately.

For $`g=1`$ the prime-field search in `good.md` gives just two tuples, interchanged by $`s`$. Explicitly $`a_i=c_i=z=3`$, and either all $`f_i=h_i=2`$ or all $`f_i=h_i=3`$. Their orbit is excluded from lifting by `orbit.py`.

For $`g=s`$, take $`r^2=2`$, so $`r^5=-r`$. Then $`a,c,z`$ are prime-field units, and $`f,h`$ are $`r`$ times prime-field units. Equations in `good.md` make $`b,d`$ likewise $`r`$ times prime-field units, while $`e,g_i`$ are prime-field units. If $`f_i=r f'_i,\ h_i=r h'_i`$, then

$$
b_i/r=-a_i a_j/(2c_kh'_i),\qquad d_j/r=-c_k c_j/(2a_i f'_i).
$$

One may write $`L_i=rL'_i`$ with $`L'_i`$ still arbitrary over the algebraic closure. The odd $`Y`$-degree monomials in the matrix entries now carry one factor $`r`$ each. In a signed matching contributing to a given sextic, the number $`N`$ of such monomials has fixed parity determined by the total $`Y`$-degree. Dividing out $`r^{N\bmod 2}`$ leaves the prime-field factor $`2^{\lfloor N/2\rfloor}`$. In $`[D\ B]`$ this division is uniform in each row since all three matched pairs have odd $`Y`$-degree. Row and column rescaling preserve the rank test. Thus no restriction on the field of $`L'_i`$ or $`q`$ is imposed.

With `TWIST=2` the same exhaustive calculation tests all $`4^{13}=67{,}108{,}864`$ choices for the prime-field units in this case. Of those, 2,664,448 pass the pure equations and **none** pass the rank test. This completes the stable-orbit calculation.

Run `python3 grading.py` and `python3 twist.py` with the same dependencies and settings as `good.md`.
