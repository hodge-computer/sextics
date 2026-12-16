# A certificate for the Klein sextic at five

[Matrix proof](dihedral/algebraic.tex) · [Strict rational supplement](dihedral/rational.tex) · [Mathematical explanation](lean/argument.md) · [Lean proof](lean/README.md) · [Six-page geometric proof](dihedral/direct.tex) · [Main paper](dihedral/dihedral.tex) · [Degree bound](dihedral/factored.tex) · [PR 311](https://github.com/hodge-computer/sextics/pull/311) · [Discussion](https://github.com/hodge-computer/sextics/discussions/299)

The paper and the [strict Lean supplement](lean/strict/README.md) prove existence of a rational certificate for the [protected instance](../../../data/klein-conjugate-invariant/instance.rec) with $F=F_5$, $q=1$ and $A=Q^3$. The [rational theorem](lean/strict/KleinRational.lean) gives the stronger identities $B=0$, $N(F)=Q^3D$ and $D\operatorname{div}N=N(D)$ with $D$ homogeneous and coprime to $F$. It also verifies the scalar extension of those same polynomials over the complex numbers. The shortest algebraic route to existence needs no degree bound or coefficient search.

The project accepts a proof of the existential [`HasCertificate`](../../../formal/lean/HodgeComputer/Verify.lean) proposition. [The proof of cycle-q2](../../../data/cycle-q2/solution.md) and its [final theorem](../../../data/cycle-q2/Solution.lean) illustrate this route. The matrix proof uses the same strategy of propagating a single relation by two classes of primes. It constructs that relation for Klein using a scalar square of a four-by-four matrix. Lean now proves the [four-variable equation](lean/KleinOctic.lean) for every nonzero even octic over a characteristic-zero field, including singular targets. The [six-variable lift](lean/KleinLift.lean) is proved under explicit coordinate hypotheses. Lean also verifies the [squared Jacobian](lean/KleinDiscriminant.lean) by factoring it through an angular derivative. The [input criterion](lean/KleinCriterion.lean) supplies the base field embedding and the branch hypotheses. The [final Lean theorem](lean/KleinCertificate.lean) verifies primality, the open-set hypotheses and the protected existential goal. No expanded tuple is required.

## How to read the proof

For the argument formalized in Lean, read the first nine pages of [the matrix proof](dihedral/algebraic.tex), then [the three-page supplement](dihedral/rational.tex). The latter derives the strict identities from the protected existence theorem. Its final step gives a denominator even in $Y$ with the [component signs proved in Lean](lean/strict/KleinParity.lean).

1. **For the algebraic existence argument**, start with [the matrix proof](dihedral/algebraic.tex). Pages 1–3 give the exact change of variables, the inverse Jacobian construction and specialization at possibly singular octics. Page 5 reduces the initial calculation to four monomials and a Koszul argument. Page 6 proves the needed trace class cannot be an exact derivative. The deformation on page 7 turns it into a relation. Pages 7–9 propagate it to all 144 columns and conclude the proof. The optional appendix treats higher pole orders with the coordinates of the main paper.
2. **For the geometry**, the [six-page proof](dihedral/direct.tex) gives an independent argument for the rational differential equation using a moving curve and a matching of monomials. Sections 1–5 of [the main draft](dihedral/dihedral.tex) derive the coordinates from the dihedral quotient and treat three sextics.
3. **For an optional finite prescription for the coefficients**, see Sections 6–9 of the main draft. The [smaller bound](dihedral/factored.tex) retains the quadric branch factor. Section 6 bounds the incidence degrees by filtering a polynomial space over a line. Section 7 gives an even denominator of degree at most $17\,838\,476\,040$ over the rationals, or $5\,946\,158\,680$ over the real cubic field. Its strict coefficient formula is on page 15. These are upper bounds. No calculation here needs to build the system at those degrees.
4. **For computations at five**, Appendix A of the main draft and [the coefficient table](dihedral/octic.csv) give the smaller rational equation. Appendix B, included from [lower.tex](dihedral/lower.tex), proves necessary degree bounds by exact finite linear algebra. The minimum possible degree is unknown. Appendix C gives a strict rational field with $v(F)=Q^3$ and $\operatorname{div}v=0$ identically. The degree-bound paper avoids the extra factor of six in that construction.


| Restriction on the denominator | Proved lower bound |
| --- | ---: |
| None, even with complex coefficients | 7 |
| One character of the diagonal order-seven action | 8 |
| Even or odd under the block sign alone | 8 |
| One character of both that action and the block sign | 9 |

The [fixed-fiber note](criterion/criterion.tex) proves that a single nonzero projected pairing suffices. It also shows that a particular divisor supporting $Q^3$ already supports the two other rational sextic directions. Only the degree-eight exclusion in Appendix B uses that second result. The note's separate fourth-order calculation concerns the variation along the pencil.

The [vertical Hilbert components paper](vertical.tex) develops the obstruction in the original PR. The proof of existence does not require lifting those Pfaffian sections.

## Build and verify

Use a TeX installation with `latexmk`, Latin Modern, Palatino and `microtype`. Run the following from the directory of this README. Each paper can be built on its own. Keep `dihedral/lift.tex` alongside `direct.tex` and `algebraic.tex`. The main paper also needs `lower.tex`.

```sh
(cd dihedral && latexmk -pdf direct.tex dihedral.tex algebraic.tex rational.tex factored.tex)
(cd criterion && latexmk -pdf criterion.tex)
latexmk -pdf vertical.tex
```

For the algebraic and geometric checks use Python 3.11 with assertions enabled and `python-flint==0.9.0`. The compact checks use no network or saved search results. The last two tests are the most expensive of the following commands.

```sh
python3 dihedral/direct.py
python3 dihedral/matrix.py
python3 dihedral/arithmetic.py
python3 dihedral/quotient.py
python3 dihedral/curve.py
python3 dihedral/factored.py
python3 dihedral/degree.py
python3 dihedral/solve.py
python3 dihedral/lower.py
python3 dihedral/graded.py
python3 dihedral/block.py
```

The first three commands cover the matrix proof. The [separate Lean guide](lean/README.md) lists the checked lemmas and provides a replay command.

The six scripts `direct.py`, `quotient.py`, `solve.py`, `lower.py`, `graded.py` and `block.py` accept a path to `instance.rec` as their only argument when run outside the repository. The reference record has SHA-256 `0a742b1f67d1d97d84f73d5d14e598d3e0f0f7c3c409789011216c78b65771c3`.

| Check | What it establishes |
| --- | --- |
| [direct.py](dihedral/direct.py) | Checks the determinant identity and a point of full rank over the real cubic field directly from the protected input. It uses neither the group action nor the coefficient table. |
| [matrix.py](dihedral/matrix.py) | Tests the four monomial reductions and the 19 versus 18 dimension count. Checks the trace identity over the integers, verifies the deformation and independently tests the determinant modulo the Jacobian ideal at two primes. |
| [quotient.py](dihedral/quotient.py) | Matches the actual record. Checks the matrices, weights, both changes of variables, field of definition, signs, Jacobian factors, all coefficients in the table, and the first-order cancellation for the three sextics. |
| [curve.py](dihedral/curve.py) | An explicit rational presentation has ranks 81, 85 and 84, with a vertical motion having nonzero trace. Also checks smoothness and the Fermat matrices. |
| [arithmetic.py](dihedral/arithmetic.py) | Checks the matching, 2,128 edges, the two shifts at four sample primes, and the angular recurrence through $q=20$. The general proofs are in the algebraic companion. |
| [factored.py](dihedral/factored.py) | Checks the genus-thirteen construction, the grid pairing by two methods, the 36-dimensional calculation and the elementary degree estimate. |
| [degree.py](dihedral/degree.py) | Checks the two bundle splittings and computes the sharper weighted degree estimate by exact rational interpolation and partial fractions. |
| [solve.py](dihedral/solve.py) | Tests both exact coefficient formulas on the split fiber and on two auxiliary numerators at five. Checks strictification on the split fiber. It also detects the inconsistent system for $D=1$ at the protected pair. |
| [lower.py](dihedral/lower.py) | Checks a rank of 15,504 and the unconstrained Hessian test over $\mathbf F_{109}$. |
| [graded.py](dihedral/graded.py) | Checks the joint rank of 11,628 and the additional character tests, including the opposite block sign. |
| [block.py](dihedral/block.py) | Checks the cubic deformation test, elimination on the ternary sextic and the two Hessian tests for degree seven with either block sign. |

For the fixed-fiber note the two Python scripts use only the standard library. The smoothness check uses Singular 4.4.1.

```sh
python3 criterion/frobenius.py
python3 criterion/jets.py
Singular -q criterion/smooth.sing
```

## Provenance

Prepared with OpenAI Codex for the Hodge Computer project, starting from the work of `fqlx` at revision `38efcbdd86a7f417d4b1ee2805eb40716d72177c` and the quadric-contact work of `kejace`. The moving-curve, period-map and support arguments draw on Chapters 1, 3, 3B and 3D of the project. The algebraic proof adapts the two-prime strategy of `fqlx` and its use by `benediamond` in [four-plus-two-residual](https://github.com/fqlx/sextics/blob/38efcbdd86a7f417d4b1ee2805eb40716d72177c/data/four-plus-two-residual/solution.md). The papers contain more detailed references.

## Vertical Hilbert components

The results in this section refer to [vertical.tex](vertical.tex).

### Reading guide

- **Sections 2–3** prove the reconstruction step for arbitrary local Artin rings. The argument preserves the given last column and quartic. It applies to singular whole sections as well.
- **Sections 4–5** identify the formal incidence space and cut it by the pencil. The completed local ring of the relative Hilbert scheme is $k[[h_1,\ldots,h_5]]$ with $5=t=0$. For a smooth member the obstruction also excludes specialization to its multiplicity-one cycle.
- **Sections 6–7** verify the input and count 1,134 distinct components in the three diagonal lists. Each component is a projective five-space. The lists cycle with period three, and individual components have period six.
- **Section 8** uses an additional finite computation. Independent linear isometries of the reduced ternary blocks give a single orbit of 122,472,000,000 such components, including the preceding lists. Other orbits remain open.

### Build and verification

Use Python with assertions enabled and python-flint 0.9.0. Each command below can run independently. The second additionally requires Singular 4.4.1 on the path. The third requires a C++17 compiler named `c++` or specified by `CXX`. It builds a temporary executable and regenerates the data without downloading anything.

```sh
python3 check.py
python3 check.py --smooth
python3 blocks.py
```

[check.py](check.py) reconstructs the table, checks the sextic identity modulo five and its discrepancy modulo 25, and computes the two stabilizer coefficients and the differential ranks. The ranks are 57 and six copies of 59. The product of 189 projected determinants is $w^{145}$. The optional smoothness check computes the Hilbert function of the singular cone through degree 15.

[blocks.py](blocks.py) checks the cyclotomic identity, generates the cosets and sends the two linear functionals and transformed polynomials to [mixed.cpp](mixed.cpp). Of 367,416,000 pairs, 23,910 vanish under the first functional and 32 under both. Python expands all 32 again by direct substitution. Of those, 30 have dependent columns modulo the space enlarged by the pure sextics. All 32 give independent columns modulo the actual differential image.

These are exact finite computations outside Lean. They do not require the original orbit search. No conclusion is drawn for individual components of reducible curves or arbitrary other specializations.
