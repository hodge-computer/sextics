# The obstruction survives arbitrary matrix perturbations

Consider any of the three [period-three residue presentations](../galois/README.md). For the sign convention of [`all.py`](all.py), replace the quartic of that calculation by its negative. We work with $`\Phi(M,q,R)=\operatorname{Pf}(M)+qR`$. Over the residue field the sextic is the sum of the six fifth-power times linear terms.

**Conclusion.** No corrected quadratic Pfaffian lifting one of these data can realize the protected $`F_5`$, even if every entry, the quadric and the quartic are allowed to lose all symmetry on lifting. This also holds for $`F_t`$ with $`t`$ of positive valuation. The hypothesis is on the reduction. No integrality of all possible presentations of $`F_t`$ is claimed.

## Full differential

Let $`S_d`$ denote the polynomials of degree $`d`$ in the six variables. At the chosen point the differential is

$$
D:(S_2)^{15}\oplus S_2\oplus S_4\to S_6,\qquad
  (U,a,b)\mapsto d\operatorname{Pf}_M(U)+Ra+qb.
$$

Both dimensions are 462. The script reconstructs the sextic identity by all signed matchings and division by $`q`$. It forms the full differential without imposing a degree-seven character restriction on the perturbations. Column grouping by the weight of the output gives the following ranks on all three examples.

| Output weight | Matrix only | With quartic | With quartic and quadric |
|---|---:|---:|---:|
| Zero | 40 | 55 | 57 |
| Each of the six others | 40 | 56 | 59 |
| Total | 280 | 391 | 411 |

The script additionally eliminates the unpartitioned matrix. The 51 kernel dimensions are all accounted for by changes preserving the presentation identity.

* There are 35 traceless congruences from the determinant-one group on the six indices.
* There are 15 shifts $`M\mapsto M+qK`$ by a constant skew matrix with $`R`$ adjusted by $`-(\operatorname{Pf}(M+qK)-\operatorname{Pf}(M))/q`$. This difference quotient is a polynomial identity in the inputs.
* There is one reciprocal scaling of $`q`$ and $`R`$.

The script constructs all 51 vectors, checks that they are killed by the differential and verifies independence. Hence they span the kernel. In particular an arbitrary infinitesimal presentation motion changes $`q`$ at most by rescaling. The vanishing of the projected motion is stronger than a bound derived by restricting the search to equivariant tangents.

## From the two projected columns to nonlifting

The image of the full derivative in the invariant sextics is precisely the span of the 57 columns of the normalized invariant test. Indeed, the latter are in the former and the ranks agree. Other weight blocks project to zero. The two functionals of [`lift.py`](../galois/lift.py), extended by zero on all other output weights, therefore annihilate the **entire** image of $`D`$. For every diagonal translate they are independent on the two columns $`V_g,W_g`$ defined in the [local computation](../galois/README.md). This test includes the change to the characteristic-zero target under diagonal coordinate rescaling.

Work over a discrete valuation ring of mixed characteristic with uniformizer $`\pi`$, allowing any finite ramification. Residue-field extensions preserve all verified ranks. Congruences, shifts and reciprocal scalings over the residue field may be lifted first, so one can work at the chosen representative. Use lifts of its coefficients over the unramified ring with discrepancy on the transformed $`F_t`$ of the form

$$
5(\widetilde V_g-\widetilde W_g)+t\widetilde W_g .
$$

Write $`e=\min(\nu(5),\nu(t))>0`$, with $`\nu(\pi)=1`$. Suppose a presentation existed even modulo $`\pi^{e+1}`$. For $`1\le j<e`$, if it agrees with the chosen lifts modulo $`\pi^j`$, divide the deviation by $`\pi^j`$ and reduce. Since the target discrepancy has order at least $`e`$, this vector lies in $`\ker D`$. It is a linear combination of the 51 vectors. Undo the corresponding exact symmetries at scale $`\pi^j`$. Off-diagonal generators use elementary matrices, diagonal differences use paired units $`1+\pi^j c`$ and their inverses, and the other changes use the displayed shift and scaling. Products add their leading terms because $`2j\ge j+1`$. This gives agreement modulo $`\pi^{j+1}`$. No division by the ramification index is involved.

At order $`e`$, the leading equation is

$$
Dv+r(V_g-W_g)+sW_g=0,\qquad
 r=\overline{5/\pi^e},\quad s=\overline{t/\pi^e}.
$$

At least one of $`r,s`$ is nonzero. The two projected functionals force both to vanish. This contradiction rules out a lift. The kernel and projected linear algebra implications are checked in Lean by `full_kernel`, `motion_is_symmetry` and `projected_obstruction`. The concrete ranks and the valuation argument are external.
