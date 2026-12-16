# Klein residue orbits at five

Can a corrected quadratic Pfaffian produce a family of curves on the [Klein fourfold](../../data/klein-conjugate-invariant/why.md) whose correspondence detects $`Q^3`$? Three diagonal orbits give smooth curves in characteristic five. **None of their whole auxiliary hyperplane sections lifts as a flat embedded curve to the prescribed fourfold at $`t=5`$.** This obstruction applies even if the lift breaks the symmetry used to find the curves.

The [protected instance](../../data/klein-conjugate-invariant/instance.rec) has pole parameter one and numerator $`Q^3`$, where $`Q = X_0Y_0+X_1Y_1+X_2Y_2`$. The search adapts the [quadric contact construction](../../data/quadric-contact-residual/solution.md) of `kejace`. See also the [Klein discussion](https://github.com/hodge-computer/sextics/discussions/299#discussioncomment-20323364) for previous investigations. The Pfaffian search is work by `fqlx` with OpenAI Codex assistance. It supplies no characteristic-zero pairing.

**A separate proof of existence.** The [matrix proof](paper/dihedral/algebraic.tex) adapts the strategy of [cycle-q2](../../data/cycle-q2/solution.md) and avoids any search for the coefficients. The [Lean proof](paper/lean/README.md) establishes [Submission.certificate](paper/lean/KleinCertificate.lean) for the protected instance. The [three-page supplement](paper/dihedral/rational.tex) and its [Lean formalization](paper/lean/strict/KleinParity.lean) give a strict rational [certificate](../../formal/lean/HodgeComputer/Verify.lean) with an even denominator and zero quotient.

The [six-page geometric proof](paper/dihedral/direct.tex) gives an independent argument. The [longer paper](paper/dihedral/dihedral.tex) derives the coordinates and gives a finite prescription for the coefficients. See the [reading guide](paper/README.md) for exact checks and bounds. This research draft is separate from the solve submission process.

## Where the search is exhaustive

Consider an alternating six-by-six matrix $`M`$ of quadratic forms, a nonzero auxiliary quadric $`q`$ and a quartic $`R`$ satisfying

$$
\operatorname{Pf}(M)-F_t=qR,\qquad q=\sum_{i=0}^2 q_i X_iY_i.
$$

Some calculations absorb a minus sign into $`R`$. In the residue search the row weights are $`(1,4,2,6,3,5)`$ modulo seven and each entry has the sum of its row weights. The [signed expansion](reference/standard.md) and [coefficient reduction](reference/good.md) give thirteen units, linear conditions and a final cubic divisibility test.

The [diagonal group](reference/grading.md) of order 378 acts on these tuples. A point in the following table means a diagonal orbit. Its period is the least positive number of iterations of coordinatewise fifth power that returns the tuple to that orbit. In particular, the individual entries of a period-two tuple may lie outside the field with 25 elements.

| Domain | Outcome |
| --- | --- |
| [Every point of exact period two](join/join.md) | All 512 rank survivors, forming 256 two-cycles, fail the cubic. |
| [Frobenius acting by a nontrivial cyclic rotation, with or without block exchange](galois/README.md) | Four overlapping searches give three additional points satisfying the residue equations. They form a single three-cycle with 1,134 normalized tuples in total. |
| [Rank two on the six pure rows of the full table](exact/cubic.md) | Six Frobenius orbits with lengths 3, 3, 12, 41, 41, 41 account for all 141 candidates over the algebraic closure. Three points fail a rank condition and 138 fail divisibility. |

For period two the full space has $`24^{13}-4^{13}`$ points. A [seven-row test](sieve/sieve.md) leaves 7,319,181 records on nine characters. Two such projections give 6,990,358 compatible ordered pairs. An integral matrix identity reconstructs a unique quotient point per pair. The full rank test leaves 523 points, of which 11 are fixed by Frobenius. The [independent reconstruction](join/check.py) tests the other 512 in the original signed equations. It caught a sign error in an early version of the projection. The replay uses the corrected signs and checks every projected record.

## Why the three new orbits fail to lift

1. [Height and Jacobian calculations](wide/quadric.md) give a smooth curve of degree 80 and arithmetic genus 241 for each representative after replacing a coordinate hyperplane in the auxiliary row space by the span of $`e_i+(i+1)e_5`$ for $`0\le i\le4`$.
2. The [unrestricted differential](tangent/rigidity.md) has rank 411 on 462 coefficients. Exact changes of presentation account for all 51 kernel dimensions. For each representative and each of 15,876 diagonal coordinate choices, the two discrepancies for 5 and $`t`$ are independent modulo the image. Removing changes of presentation successively gives an obstruction even after finite ramification.
3. The [embedded tangent calculation](wide/curve.md) covers the tested sections. The [uniform argument](wide/universal.md) handles every auxiliary hyperplane. A [direct argument over a truncated valuation ring](wide/resolution.md) shows why even a flat lift of the whole section with no prescribed matrix would lift the original presentation, contradicting step 2.

Higher periods with other Frobenius actions, nonintegral presentations, different quadrics, individual components and cycles with different specializations remain open. The [general rank restrictions](exact/rank.md) and the [coordinate correction test](exact/mono.md) narrow some of these cases. They do not classify all residue points. No nonzero two-form from $`Q^3`$ has been obtained by this search.

## The Hilbert scheme of the Pfaffian curves

The [paper](paper/vertical.tex) and its [independent checks](paper/README.md) extend the reconstruction to local Artin rings. The 1,134 diagonal examples give distinct open and closed projective five-spaces in the relative Hilbert scheme, supported over the ideal generated by five and the pencil parameter. The paper also treats multiplicity-one specialization to a smooth member and, by a separate computation, the orbit under independent linear isometries of the two reduced blocks.

## Reproduce the checks

From the repository root, use Python 3.11 with assertions enabled, python-flint 0.9.0, Singular 4.4.1 and a C++17 compiler. The script checks the digest of the repository's instance record, compiles the helpers and regenerates the projection lists in temporary directories. Set `JOBS` to adjust parallelism and `CXX` to select the compiler.

```sh
python3 scripts/klein-orbits/replay.py
```

The four small candidate tables in `galois/` and the list in `join/fixed.txt` are expected outputs. The replay compares them against the regenerated results and independently checks the candidates. A successful run ends with `All arithmetic replays passed.`

For the separate Lean check, use the repository's pinned Lean environment with Mathlib built.

```sh
cd formal/lean
sh ../../scripts/klein-orbits/lean-replay.sh
```

The script compiles [`KleinOrbit.lean`](Proposal/KleinOrbit.lean), replays it with `leanchecker` and [prints the axioms](Audit.lean) for nine results. These prove the period identities and implications about matching projections, ranks and projected determinants. The finite computations, the numerical rank hypotheses and the geometric lifting arguments are external to Lean.
