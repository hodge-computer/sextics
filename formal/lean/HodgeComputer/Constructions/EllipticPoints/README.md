# Lean verification of the moving-point criterion

The Lean modules here formalize the moving-point and divisor-support arguments of Ben Diamond and Alexander “Ben” Burns in *A Moving-Point Criterion for Rational Exactness on a Skew Sextic* (22 December 2026). `fqlx` prepared the formalization with OpenAI Codex for [the skew sextic discussion](https://github.com/hodge-computer/sextics/discussions/127). The reference PDF has SHA-256 `a4d1639004211b637660fddfb19caa5f028afca71770d60afbd901158c2da6a3`.

For page 2 start with [the proof guide](DIVISOR_SUPPORT.md) and [PageTwo.lean](PageTwo.lean). Lean proves the algebraic de Rham statement outright. The singular cohomology statement takes the general comparison theorem cited in the paper as an explicit parameter.

## One correction to the geometric setting

On page 2 the term $abde\cdot bc$ in the displayed $H$ is $ab^2cde$. Setting $a=1$ gives $b^2cde$. Equation (1) on page 1 and the pencil (3) on page 3 use $b^3cde$. This is also the monomial $X_1^3 X_2 Y_0 Y_1$ in the [repository instance](../../../../../data/one-reflection-skew/instance.rec).

For the argument on page 2 to apply to equation (1), replace the display for $H$ with

$$
H=a^6+b^6+c^6+d^6+e^6+b^3cde
    +abde\left(a^2+\frac{d^2-e^2}{7}\right).
$$

[**Smooth.lean**](Smooth.lean) defines both polynomials, with a factor of 7 to clear denominators and with $v^6$ included. Theorem `mismatch` proves that the corrected and printed values differ by 4 at $(1,2,1,1,1,0)$ after removing this scale. Theorem `smooth` proves for both versions that all six partial derivatives can vanish simultaneously only at the origin. [**Residue.lean**](Residue.lean) checks the corrected affine chart, the rational double-pole reduction and the coefficient $-\Phi/6$.

The identification on page 2 uses the corrected fourfold throughout. The results about equation (1) use the polynomial as printed on page 1.

## What was proved

All theorem names in the table are in the namespace `EllipticPoints`.

| Paper | Lean statement | Content |
| --- | --- | --- |
| Divisor support, p. 2 | [PageTwo.algebraic and PageTwo.singular](PageTwo.lean) | Equations (1) and (2) are each equivalent to vanishing of the residue off some effective Cartier divisor. The second theorem is relative to [comparison](Grothendieck.lean). |
| Involution, p. 2 | [Reflection.fixed_residue](ReflectionClass.lean), [Reflection.betti_fixed](ReflectionBetti.lean) | Negating the last three coordinates fixes the class. The singular version uses comparison. |
| Theorem A, pp. 1 and 8 | [Skew.theoremA](Skew.lean) | For any valid reduction and marking, the original rational equation (1) is solvable if and only if (2) holds over a finite extension of the marking field. |
| Input and Lemma 2, pp. 3–5 | [Skew.skew_criterion](Skew.lean), [Change.Skew.marking_degree](MarkingDegree.lean) | The inputs exist, the marking field has degree 24, and the specified coefficient is nonzero. The closed statement includes the equivalence of Theorem A. |
| Theorem 5, pp. 7–8 | [moving_point_criterion](Criterion.lean) | The divergence on the elliptic function field in (16) is equivalent to the finite-extension moving-point identity (19), in coordinates for any finite family of base derivations. |
| Theorems B and C, pp. 9–11 | [Skew.theoremsBC](SkewBounds.lean), [BoundedOver](BoundedDescent.lean) | A pair with the prescribed degree bounds gives one family satisfying all the point and field bounds, including the refinement by distinct parameter values. Repeated factors are allowed. |
| Equation (24), p. 12 | [Skew.point_traces](SkewCorollary.lean) | An equivalent criterion uses ordinary traces and forms over the individual point fields. |
| Examples, p. 13 | [Pencil.specialization](Pencil.lean), [ExampleCurve.one_point and ExampleCurve.indispensable](Example.lean) | The polynomial specialization is correct. For (26) one point works and even a finite extension cannot make zero points suffice. |
| Corollary 6, p. 14 | [Skew.corollary6](SkewCorollary.lean) | Equation (1) is equivalent to the twisted equation (27) over the quartic field with the elliptic variable retained. |

For the bounds, write $q_0$ for the number of distinct nonzero roots of $S^*$, $q_1$ for the number of distinct values $\xi^{-2}$ from those roots with $P(\xi^{-2})\ne 0$, and $\delta=1$ if the fibre degree drops, zero otherwise. The proof gives

$$
N\le q_1+\delta\le q_0+\delta\le n,\qquad
[M:L]\le 6^{q_1+\delta}q_1!\le 6^{q_0+\delta}q_0!\le 6^n n!,
\qquad [L(X_i,Y_i):L]\le 6n.
$$

The hypotheses include a solution with $u=U/S^2$, $v=V/S^2$, $\deg S=n\ge 1$, $\deg U\le 2n+3$, and $\deg V\le 2n+2$. No such solution is assumed in Theorem A.

## How to read the formal statements

* [CyclicCover.lean](CyclicCover.lean) defines the original field as the fraction field of the four-variable polynomial ring over ℂ. The coordinates `z 0` through `z 3` are $b,c,d,e$. The base derivatives are actual partial derivatives. [Ambient.lean](Ambient.lean) proves their transformed values on $b,c,\lambda$ and on constants.
* [Statements.lean](Statements.lean) defines `Moving`. The components of $V,W_i$ encode the forms obtained by contraction against a coordinate volume. The equations express the divergence, closedness of each term, and $Y_i\ne 0$. An empty index set is allowed. [Parity.lean](Parity.lean) constructs the quadratic function field $K(x)[y]/(y^2-x^3-1)$ and the derivative sending $x$ to $2y$ and $y$ to $3x^2$.
* [Skew.lean](Skew.lean) defines `OverMarking` using a finite extension inside a fixed algebraic closure. Both stages of derivative extension appear explicitly. [Bounds.lean](Bounds.lean) and [BoundedDescent.lean](BoundedDescent.lean) give the bounded version.
* Some arguments take different routes from the paper. The proof uses a specialization at infinity in [Quartic.lean](Quartic.lean), even projection under $y\mapsto-y$ in [Parity.lean](Parity.lean), and cubic trace computations in [WeightedTrace.lean](WeightedTrace.lean). For the denominator bound, [BoundedLift.lean](BoundedLift.lean) averages the two lifts and removes the possible extra term at infinity by adding a vector field of zero divergence. [TraceSupport.lean](TraceSupport.lean) controls the poles and [Orbits.lean](Orbits.lean) groups the resulting points.

## Scope

The divisor-support proof uses exterior powers of Kähler differentials and a Čech model of algebraic de Rham cohomology. It includes the translation between exactness and divergence in the fourfold function field. The later moving-point argument uses the coordinate identities in (16) and (19). The parity argument verifies the part of Lemma 4 used by the criterion. The full residue-basis statement for arbitrary functions is outside this check.

The results establish equivalent tests for solvability. Whether the specified $f$ passes the test remains open in the preprint. This package supplies no witness for (1) or (2), no single-prime reduction from reference [1], and no certificate for the repository instance.

## Reproduce the check

Use the pinned Lean and Mathlib versions in [the Lean project](../../../README.md). From the repository root, prepare the dependency cache and build the main statement.

```sh
(cd formal/lean && lake exe cache get)
(cd formal/lean && lake build HodgeComputer.Constructions.EllipticPoints.PageTwo)
```

For a full check, run the [verification script](../../../../../scripts/check-elliptic-points.py) with Python 3.11. It builds the local modules from source in a temporary directory, using only the dependency cache. The second command includes the first check and additionally replays the full import closure from an empty kernel environment.

```sh
python3 scripts/check-elliptic-points.py
python3 scripts/check-elliptic-points.py --fresh
```

The script rejects compiler warnings, replays every local module with `leanchecker`, and runs `Lean.collectAxioms` on all local declarations, including generated and private ones. It permits only `propext`, `Classical.choice` and `Quot.sound`. It also prints the types and axiom reports of the main results, traces the comparison dependency and checks the example in the [proof guide](DIVISOR_SUPPORT.md#a-point-where-the-printed-chart-fails).

The four entry points covering all the modules are [PageTwo](PageTwo.lean), [SkewBounds](SkewBounds.lean), [SkewCorollary](SkewCorollary.lean) and [Example](Example.lean). The extra replay uses Lean’s own kernel. The singular theorem takes comparison as an explicit parameter in every check.
