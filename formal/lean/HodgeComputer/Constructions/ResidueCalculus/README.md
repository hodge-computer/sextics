# Residue calculus and homogeneous certificate clearing

General-purpose algebraic machinery for residue-chart differential calculus, moving-family normals, Piola pullback, finite-extension normalized trace descent, legal denominator clearing, and homogeneous certificate extraction. None of these modules fix a particular sextic hypersurface, Fermat cover, or target monomial.

The modules were extracted from `fqlx`'s accepted [holdout proof](../../../../../data/holdout/solution.md) (with OpenAI ChatGPT assistance, retaining the original attribution and acknowledgments), with subsequent additions by `benediamond` (full-coefficient polynomial normal lemma, prepared with OpenAI Codex assistance), `fqlx` (`piola_contraction`, folded into `Piola.lean`), and `DiamondJM` (general power/difference deck-trace lemmas, folded into `FiniteTrace.lean`).

Import the individual modules under `HodgeComputer.Constructions.ResidueCalculus`. Most declarations lie in the `ResidueCalculus` namespace.

## Modules

[`AmbientFields.lean`](AmbientFields.lean) collects the common constants and normalized trace of a field of derivations from [`off-paired`](../../../../../data/off-paired/solution.md) and [`cycle-q2`](../../../../../data/cycle-q2/solution.md). Use `AmbientCurve.descend` to preserve a family of tangencies and `AmbientCurve.descend_divergence` for an unrestricted rational primitive.

- **Domains and fields:** `HypersurfaceDomain.lean` (Eisenstein irreducibility, `AdjoinRoot` domain lifting, sextic Eisenstein specialization), `AlgebraicFields.lean`, `PolynomialFieldMap.lean`.
- **Differential and residue calculus:** `PolynomialCalculus.lean` (`integerPartial`), `FiniteDifferentials.lean` (fraction-field and finite-extension derivation lifts), `ResidueClearing.lean`, `ResidueDerivatives.lean`, `FiniteResidueClearing.lean`.
- **Moving families and normals:** `EvaluationMatrix.lean`, `GenericIncidence.lean`, `PolynomialNormal.lean` (`polynomial_linear_combination_one`, `full_polynomial_combination_one`), `NormalDensity.lean`, `PolynomialFamily.lean`, `PolynomialFamilyBridge.lean`.
- **Transport and trace descent:** `Piola.lean` (`piola_divergence`, `piola_contraction`, `residue_piola`, `exists_polynomial_antiderivative`), `ResiduePiolaPullback.lean`, `FiniteTrace.lean` (normalized trace descent and deck-character vanishing).
- **Homogeneous extraction:** `HomogeneousField.lean` (homogeneous order, finite geometric inversion, and denominator replacement), `HomogeneousCertificate.lean` (`hasCertificate_of_normalized`).
