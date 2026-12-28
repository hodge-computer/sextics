# Polynomial curves, arithmetic lifting and certificates

These modules extract target-independent steps from the constructions of `fqlx` in [`reflection-coupled-fano`](../../../../../data/reflection-coupled-fano/solution.md) and `hodgepodgeconjecture` in [`holdout-ternary-deformation`](../../../../../data/holdout-ternary-deformation/solution.md). They build on the maintained [ResidueCalculus library](../ResidueCalculus/README.md), with its attribution to `fqlx`, `HeadOfNaps`, and the Lean/mathlib contributors. The original submissions disclose AI assistance; this extraction was prepared with Codex assistance for `benediamond`.

The original namespaces and attribution are retained. The incidence data and target bindings belong in the instance folders. `WeierstrassConic` and `WeierstrassJacobian` are extracted from `hodgepodgeconjecture`'s [cyclic cubic construction](../../../../../data/cycle-three/solution.md) and the transitive-cubic applications (`mixed-biweight`, `holdout-moving-branch`, `mixed-polar`), prepared with OpenAI Codex assistance; all four cubic applications import them.

## Weighted integration

[`WeightedIntegration.lean`](WeightedIntegration.lean) proves the [weighted integration theorem](../../../../../docs/04-explicit-constructions.md#412-integration-on-variable-levels). Over a characteristic-zero field, give the coordinates natural weights \(w_i\). If the sum of the weighted total degrees of finitely many polynomials is less than \(\sum_i w_i\), then every polynomial is the divergence of a rational field tangent to all their levels.

- Use `VariableLevels.weighted_integration` for simultaneous levels or `VariableLevels.weighted_tangent` for one equation. The [degree rules](WeightedDegree.lean) bound the degree without expanding the expression. [`AmbientCurve.pole`](AmbientCurve.lean) divides the field by any power of the equation.
- [WeightedCurves](WeightedCurves.lean) uses Krull's height theorem to produce a nonconstant curve. [CurveFamily](CurveFamily.lean) rescales the parameter so that a moving coordinate vanishes at one. [WeightedIntegration](WeightedIntegration.lean) integrates the Cramer current from that endpoint back to the generic point and descends by normalized trace. It uses the determinant variation and polynomial integration of [DoubleOctic.Homotopy](../DoubleOctic/Homotopy.lean) and the polynomial chain rule of [ResidueTransport.FirstJets](../ResidueTransport/FirstJets.lean).
- Given an explicit dominant polynomial family, one can also apply `AmbientCurve.of_injective` directly. [`AmbientPullback`](AmbientPullback.lean) provides substitution into a differential field and the change of coordinates for rational divergence. The field of constants and trace lemmas are in [`AmbientFields`](../ResidueCalculus/AmbientFields.lean).

The integration and change of coordinates generalize the [moving-cubic proof](https://github.com/hodge-computer/sextics/pull/368) for [`cycle-q2`](../../../../../data/cycle-q2/solution.md), whose original accepted proof is due to `fqlx`. The moving-cubic proof, the [weighted theorem](https://github.com/hodge-computer/sextics/pull/369) and the [Fermat-cover applications](../FermatCover/README.md) were developed with OpenAI Codex assistance for `benediamond`.

## Incidence and residue calculations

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

For worked applications, see the original [reflection quotient](../../../../../data/reflection-coupled-fano/solution.md) and [weighted ternary deformation](../../../../../data/holdout-ternary-deformation/solution.md).
