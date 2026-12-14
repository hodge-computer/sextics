# Every diagonal orbit of exact Frobenius period two

Use the [thirteen units and the diagonal group](../reference/grading.md) and the [seven-row calculation](../sieve/sieve.md). Let $`p=(a,c,f,h,z)`$ be the normalized tuple. All assertions in this section are in characteristic five. The quotient is by the diagonal group $`G`$ of order 378. **There is no corrected Pfaffian with diagonal correction in an orbit of exact period two.** This applies even if individual entries require a residue extension larger than the field of order 25.

## The parameter space

Let $`B`$ be the $`13\times13`$ integer matrix called `basis` in [`grading.py`](../reference/grading.py). Its rows are a basis of the characters trivial on $`G`$. Indeed each generator difference is trivial there, and their lattice has index 378 by integer Hermite reduction. The quotient torus is therefore parametrized by the thirteen values $`p^B`$, one per row. More explicitly the monomial map is onto over an algebraically closed field by Smith normal form. Its kernel contains $`G`$ and has size 378 since the determinant is prime to five. The map is compatible with fifth powers.

Hence $`[p^{25}]=[p]`$ if and only if each quotient character is a 24th root of unity. Represent these roots as powers of $`\gamma=2+t`$ in $`\mathbf F_5[t]/(t^2-2)`$, using logarithms modulo 24. The code checks the order. Fifth-power stability is equivalent to every logarithm being divisible by six. There are $`24^{13}-4^{13}=876{,}488{,}338{,}398{,}248{,}960`$ points of exact period two. The count describes the space covered by the reduction. The program does not loop over them individually.

## Reconstructing points from two projections

Let $`H`$ be the nine rows of [`H.txt`](../sieve/H.txt) and $`H'`$ the rows obtained by applying the block exchange and one simultaneous cyclic rotation to the thirteen exponent coordinates. The exact order of the permutation is the function **turn` in [`generate.py`](generate.py). On the triples of an exponent vector it first exchanges the two leading triples and takes the third and fourth to $`(h_{i+1})_i,(f_{i-1})_i`$, then replaces each triple by its shift by one. The last coordinate is unchanged. This is the pullback of a symmetry on the tuples, since block exchange is involutive and the two cyclic rotations are inverses. Both actions preserve the reduced equation and the presentation problem, as checked in the [cyclic calculation](../galois/README.md). Thus if the full system is soluble, both nine-coordinate projections belong to the `same** set of 7,319,181 records.

Put

$$
A=\begin{pmatrix}H\\H'\end{pmatrix}B^{-1}.
$$

The generator verifies integrality by multiplying back by $`B`$. It computes a unimodular $`18\times18`$ matrix $`V`$ with

$$
V A=\begin{pmatrix}I_{13}\\0_{5\times13}\end{pmatrix}.
$$

In particular the two projections together recover the entire quotient point, without a missing root choice. For a proposed ordered pair of records $`w=(x,y)`$, arranged as a column, the last five entries of $`Vw`$ must vanish modulo 24. Conversely this test suffices because $`V`$ is invertible modulo 24. The first thirteen entries give the unique logarithms in the $`B`$-coordinates. The abstract equivalence is also checked in Lean by `join_exact`.

[The join program](join.cpp) places each first record into the bucket specified by the five linear forms applied to $`(x,0)`$. For each second record, it visits every entry in the bucket for the negative forms on $`(0,y)`$. This tests every compatible ordered pair. A signed unimodular basis change $`T`$ produced by the pure-ratio Hermite reduction is used for compact evaluation. The logged code is $`v=(T^{\mathsf T})^{-1}(Vw)_{1:13}\bmod24`$, with values 0 through 23 encoded as A through X. The program asserts the reconstruction matrices multiply to the identity. All entries are reduced modulo 24 before C++ multiplication.

For the full twelve-by-six table, the generator divides rows and columns by nonzero Laurent monomials and verifies that all adjusted exponents belong to the lattice of $`B`$, again by exact multiplication. Elimination discards a tuple as soon as a fifth independent row appears. The preliminary seven-row tests included the pure $`X`$ coefficient and its transformed pure $`Y`$ counterpart. Both are independently rechecked for every full-table survivor.

| Test | Count |
|---|---:|
| One projected table | 7,319,181 |
| Compatible ordered pairs | 6,990,358 |
| Full table of rank at most four | 523 |
| Of those, fixed by Frobenius | 11 |
| Of those, exact period two | 512 |
| Exact period two passing the cubic | 0 |

## Independent divisibility check

[The fixed candidate list](fixed.txt) is reproduced by the compiled join and checked in [`check.py`](check.py). For a code $`v`$, use $`\mu_{3024}`$ in the field of order $`5^{36}`$. Choose a generator $`\lambda`$ so that $`(\lambda^{126}-2)^2=2`$. Either embedding of the quadratic field is valid. The integer exponent vector $`126 B^{-1}T^{\mathsf T}v\bmod3024`$ recovers a tuple of units as powers of $`\lambda`$. The script checks by multiplication that the quotient characters are correct. All subsequent computations use the original signed Pfaffian terms over this extension field.

Each of the 512 nonstable candidates has $`\mathrm{rank}\,D=3`$ and $`\mathrm{rank}[D\ B_{\rm table}]=4`$. Echelon reduction fixes the quadric $`q`$ projectively and the three opposite entries up to multiples of $`q`$. Such changes leave divisibility modulo $`q`$ unchanged. The fully matched part is a cubic in the three matched products. After restriction to $`q=0`$, the script exhibits a nonzero value for every candidate, ruling out divisibility over any extension. The 512 codes are distinct and closed under fifth power, giving 256 actual two-cycles. Among the eleven stable codes one fails the sharper rank requirement, nine fail the cubic and one has rank three. The latter case was handled by the [stable-orbit calculation](../reference/good.md).

An initial version of the seven-row sieve used a wrong sign in the pure equation. Reconstructing the original tuples exposed the error. The corrected generator asserts the actual coefficient signs $`+,+,-,+,-`$ and checks every projected record by independent Gaussian elimination. All counts and files in this directory use the corrected version.

For separate replay, run `sh join/replay.sh OUTPUT` from `scripts/klein-orbits/` with the output directory from `sieve/sieve.py`. The main replay automates both stages.
