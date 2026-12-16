# Polynomial curves, arithmetic lifting and certificates

These modules extract target-independent steps from the constructions of `fqlx` in [`reflection-coupled-fano`](../../../../../data/reflection-coupled-fano/solution.md) and `hodgepodgeconjecture` in [`holdout-ternary-deformation`](../../../../../data/holdout-ternary-deformation/solution.md). They build on the maintained [ResidueCalculus library](../ResidueCalculus/README.md), with its attribution to `fqlx`, `HeadOfNaps`, and the Lean/mathlib contributors. The original submissions disclose AI assistance; this extraction was prepared with Codex assistance for `benediamond`.

The original namespaces and attribution are retained. The reflection-coupled and deformed-conic applications import these helpers directly; their incidence data and target binding remain in the instance folders. `WeierstrassConic` and `WeierstrassJacobian` are extracted from `hodgepodgeconjecture`'s [cyclic cubic construction](../../../../../data/cycle-three/solution.md) and the transitive-cubic applications (`mixed-biweight`, `holdout-moving-branch`, `mixed-polar`), prepared with OpenAI Codex assistance; all four cubic applications import them.

| Module | Interface | Application obligation |
| --- | --- | --- |
| `ArithmeticLifting` | `ReflectionCoupledFano.square_system_generic_lift` | An actual special-fiber solution, invertible square Jacobian, and injective map from the integral coefficient ring to the desired generic field. |
| `ArithmeticLifting` | `ReflectionCoupledFano.anchored_polynomial_family_injective` | Independent constant terms, and a nonzero distinguished polynomial coordinate with zero constant term. The coordinate need not be linear. |
| `OpenIncidence` | `ReflectionCoupledFano.openSquare_exists_fieldFactor` | The same incidence data, with one chosen coordinate also a unit at the seed. The finite generic solution preserves both units. |
| `ComplexPoint` | `DeformedConic.complex_point_of_etale_nontrivial` | Nontriviality of the Jacobian-localized integral square incidence. A finite field factor embeds into the algebraically closed complex field. |
| `WeierstrassConic` | `WeierstrassConic.curve`, `coefficientDeriv`, `curve_coefficientDeriv`, `curveEval_eq_valueCurve` | The equation that the curve `(r, x, y)` of degrees `(2, 4, 6)` is to satisfy, its gradient, and a seed with invertible coefficient Jacobian. The module fixes the thirteen coefficient variables and their derivations only. |
| `WeierstrassJacobian` | `WeierstrassJacobian.Target`, `ConicLift.ofSeed`, `target_residue_solution`, `Target.embed_residue_solution` | An irreducible monic Weierstrass hypersurface `Y² = rhs(T, c₁, c₂, R, X)`, a nonsingular 13-parameter conic lift of its integral scaled model, and a dominant Weierstrass embedding into the target function field. |
| `NormalizedCertificate` | `ReflectionCoupledFano.normalized_data_from_polynomial_family` | A domain for the six-variable hypersurface, a finite extension of its function field, a polynomial normal, commuting derivations, and a nonzero normal/tangent determinant. |

The last theorem supplies unrestricted normalized polynomial data with a legal denominator. An application must still prove its coordinate transport, exact target identity, and homogeneous certificate statement. It does not search for a curve, assert that a finite-field point alone lifts, or supply a numerical denominator bound.

For worked applications, see the original [reflection quotient](../../../../../data/reflection-coupled-fano/solution.md) and [deformed conic](../../../../../data/holdout-ternary-deformation/solution.md).
